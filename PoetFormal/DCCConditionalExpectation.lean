import PoetFormal.DCCCopyLaw
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional expansion over the copy lag. Each possible jump contributes
one product of a past-measurable quantity and a function of a fresh seed. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory BigOperators

namespace PoetFormal.DCC

noncomputable section

abbrev seedPast (N : ℕ) (t : ℤ) : MeasurableSpace (SeedPath N) :=
  Mixing.pastSigma (fun s (ω : SeedPath N) => ω s) (t-1)

theorem seedPast_le (N : ℕ) (t : ℤ) :
    seedPast N t ≤ (inferInstance : MeasurableSpace (SeedPath N)) :=
  iSup_le fun s => iSup_le fun _ => (measurable_pi_apply s).comap_le

def jumpSlice {N : ℕ} (k : ℕ) (u : CopySeed N → ℝ) (s : CopySeed N) : ℝ :=
  if s.1 = k then u s else 0

private theorem jumpSlice_measurable {N : ℕ} (k : ℕ) (u : CopySeed N → ℝ) :
    Measurable (jumpSlice k u) := measurable_of_countable _

/-- The conditional mean of a function of the current seed is its seed-law
mean. The conditioning contains the entire past, not just a finite history. -/
theorem condExp_currentSeed {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν]
    (t : ℤ) (u : CopySeed N → ℝ) :
    (IIDSourceProcess.law ν)[(fun ω : SeedPath N => u (ω t)) | seedPast N t] =ᵐ[IIDSourceProcess.law ν]
      fun _ => ∫ s, u s ∂ν := by
  let e : SeedPath N → CopySeed N := fun ω => ω t
  have he : Measurable e := measurable_pi_apply t
  have hu : Measurable u := measurable_of_countable _
  have hcomp : Measurable[MeasurableSpace.comap e inferInstance] (fun ω => u (e ω)) :=
    hu.comp (Measurable.of_comap_le le_rfl)
  have hi := eval_indep_past ν t (t-1) (by omega)
  have hc := condExp_indep_eq he.comap_le (seedPast_le N t) hcomp.stronglyMeasurable hi
  have hint : (∫ ω, u (e ω) ∂IIDSourceProcess.law ν) = ∫ s, u s ∂ν := by
    calc
      _ = ∫ s, u s ∂(IIDSourceProcess.law ν).map e :=
        (integral_map he.aemeasurable hu.aestronglyMeasurable).symm
      _ = _ := by rw [show (IIDSourceProcess.law ν).map e = ν from IIDSourceProcess.eval_law ν t]
  simpa only [e, hint] using hc

/-- Countably many jump labels can be conditioned one at a time. The L1
bound comes from the disjoint jump events and unit bounds on the factors. -/
theorem condExp_selectedJump {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν]
    (t : ℤ) (h : ℕ → SeedPath N → ℝ) (u : ℕ → CopySeed N → ℝ)
    (hh : ∀ k, Measurable[seedPast N t] (h k))
    (hunit : ∀ k ω, |h k ω| ≤ 1) (uunit : ∀ k s, |u k s| ≤ 1) :
    (IIDSourceProcess.law ν)[(fun ω : SeedPath N => h (ω t).1 ω * u (ω t).1 (ω t)) | seedPast N t]
      =ᵐ[IIDSourceProcess.law ν] fun ω => ∑' k, h k ω * ∫ s, jumpSlice k (u k) s ∂ν := by
  let μ := IIDSourceProcess.law ν
  let Y (k : ℕ) (ω : SeedPath N) := jumpSlice k (u k) (ω t)
  let F (k : ℕ) (ω : SeedPath N) := h k ω * Y k ω
  let E (k : ℕ) (ω : SeedPath N) : ℝ≥0∞ := if (ω t).1 = k then 1 else 0
  have hY k : Measurable (Y k) :=
    (jumpSlice_measurable k (u k)).comp (measurable_pi_apply t)
  have hF k : Measurable (F k) := ((hh k).mono (seedPast_le N t) le_rfl).mul (hY k)
  have hE k : Measurable (E k) :=
    measurable_const.ite ((measurable_pi_apply t).fst (measurableSet_singleton k)) measurable_const
  have hYunit k ω : |Y k ω| ≤ 1 := by
    by_cases he : (ω t).1 = k <;> simp [Y, jumpSlice, he, uunit]
  have hFunit k ω : |F k ω| ≤ 1 := by
    simpa only [F, abs_mul, one_mul] using
      mul_le_mul (hunit k ω) (hYunit k ω) (abs_nonneg _) zero_le_one
  have hYi k : Integrable (Y k) μ := (integrable_const (1 : ℝ)).mono'
    (hY k).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by simpa using hYunit k ω)
  have hFi k : Integrable (F k) μ := (integrable_const (1 : ℝ)).mono'
    (hF k).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by simpa using hFunit k ω)
  have hLE k ω : ‖F k ω‖ₑ ≤ E k ω := by
    by_cases he : (ω t).1 = k
    · simpa [E, he, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hFunit k ω)
    · simp [F, Y, jumpSlice, E, he]
  have hsumE (ω : SeedPath N) : (∑' k, E k ω) = 1 := by
    rw [tsum_eq_single (ω t).1]
    · simp [E]
    · intro k hk
      simp [E, Ne.symm hk]
  have hsumF (ω : SeedPath N) :
      (∑' k, F k ω) = h (ω t).1 ω * u (ω t).1 (ω t) := by
    rw [tsum_eq_single (ω t).1]
    · simp [F, Y, jumpSlice]
    · intro k hk
      simp [F, Y, jumpSlice, Ne.symm hk]
  have hfin : (∑' k, ∫⁻ ω, ‖F k ω‖ₑ ∂μ) ≠ ∞ := by
    have h : (∑' k, ∫⁻ ω, ‖F k ω‖ₑ ∂μ) ≤ 1 := by
      calc
        _ ≤ ∑' k, ∫⁻ ω, E k ω ∂μ :=
          ENNReal.tsum_le_tsum fun k => lintegral_mono (hLE k)
        _ = 1 := by rw [← lintegral_tsum (fun k => (hE k).aemeasurable)]; simp [hsumE]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hc k : μ[F k | seedPast N t] =ᵐ[μ] fun ω => h k ω * ∫ s, jumpSlice k (u k) s ∂ν := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := seedPast N t) (hh k).stronglyMeasurable
      (hFi k) (hYi k)
    have h2 := condExp_currentSeed ν t (jumpSlice k (u k))
    filter_upwards [h1, h2] with ω h₁ h₂
    exact h₁.trans (congrArg (h k ω * ·) h₂)
  have hsum := condExp_tsum (m := seedPast N t) (fun k => (hF k).aestronglyMeasurable) hfin
  have hright : (fun ω => ∑' k, μ[F k | seedPast N t] ω) =ᵐ[μ]
      fun ω => ∑' k, h k ω * ∫ s, jumpSlice k (u k) s ∂ν := by
    filter_upwards [ae_all_iff.mpr hc] with ω hω
    exact tsum_congr hω
  have hrewrite : (fun ω => h (ω t).1 ω * u (ω t).1 (ω t)) =
      (fun ω => ∑' k, F k ω) := funext fun ω => (hsumF ω).symm
  rw [hrewrite]
  exact hsum.trans hright

theorem uniformOn_integral_real {E : Type*} [MeasurableSpace E]
    [Fintype E] [MeasurableSingletonClass E] (f : E → ℝ) :
    (∫ x, f x ∂uniformOn (Set.univ : Set E)) = (∑ x, f x) / Fintype.card E := by
  simp [uniformOn, ProbabilityTheory.cond, integral_smul_measure, integral_count, div_eq_inv_mul]

theorem copySeedMeasure_slice_integral {N : ℕ} (a : CopyParameter) (k : ℕ)
    (w : Bool → ℝ) (g : SignState N → ℝ) :
    (∫ s, jumpSlice k (fun s : CopySeed N => w s.2.1 * g s.2.2) s ∂copySeedMeasure N a) =
      jumpMass a k * (((w false + w true) / 2) * uniformReset g) := by
  have he : (fun s : CopySeed N => jumpSlice k (fun s : CopySeed N => w s.2.1*g s.2.2) s) =
      fun s : CopySeed N => (if s.1 = k then 1 else 0) * (w s.2.1*g s.2.2) := by
    funext s
    by_cases h : s.1 = k <;> simp [jumpSlice, h]
  rw [he, copySeedMeasure, integral_prod_mul (fun n : ℕ => if n = k then (1:ℝ) else 0)
    (fun v : Bool × SignState N => w v.1 * g v.2), integral_prod_mul w g, uniformOn_integral_real,
    uniformOn_integral_real]
  have hj : (∫ n : ℕ, (if n = k then (1:ℝ) else 0) ∂jumpMeasure a) = jumpMass a k := by
    have hfn : (fun n : ℕ => if n = k then (1:ℝ) else 0) =
        Set.indicator ({k} : Set ℕ) (fun _ : ℕ => (1:ℝ)) := by
      funext n
      simp [Set.indicator_apply]
    rw [hfn, integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, jumpMeasure_singleton, ENNReal.toReal_ofReal (jumpMass_nonneg a k)]
  rw [hj]
  simp [uniformReset, add_comm]

end

end PoetFormal.DCC
