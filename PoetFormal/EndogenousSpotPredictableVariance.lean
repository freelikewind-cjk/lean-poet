import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing predictable and realized sums of bounded observations

For observations in the unit interval, a secant bound on the exponential
gives a supermartingale on an arbitrary filtered probability space. Applying
Markov's inequality bounds the event that the realized sum is small while the
sum of one-step conditional means is large. The first observation is at time 1.
-/

open Filter MeasureTheory Set
open scoped BigOperators MeasureTheory

namespace PoetFormal.EndogenousSpotPredictableVariance

noncomputable section

def chordSlope : ℝ := 1 - Real.exp (-1)

theorem chordSlope_nonneg : 0 ≤ chordSlope := by
  unfold chordSlope
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))

theorem chordSlope_le_one : chordSlope ≤ 1 := by
  unfold chordSlope
  linarith [Real.exp_pos (-1)]

theorem exp_neg_le_chord {y : ℝ} (hy : y ∈ Icc 0 1) :
    Real.exp (-y) ≤ 1 - chordSlope * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at h
  exact h.trans_eq (by unfold chordSlope; ring)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem integrable_unitObs {Y : Ω → ℝ} (hY : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 1) : Integrable Y μ := by
  apply Integrable.of_bound hY.aestronglyMeasurable 1
  filter_upwards [hb] with ω h
  simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

private theorem integrable_exp_neg {Y : Ω → ℝ} (hY : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 1) :
    Integrable (fun ω => Real.exp (-Y ω)) μ := by
  apply Integrable.of_bound (Real.measurable_exp.comp hY.neg).aestronglyMeasurable 1
  filter_upwards [hb] with ω h
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)

/-- The conditional exponential bound follows from the chord inequality
and conditional-expectation linearity. -/
theorem condExp_exp_neg_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y) (hb : ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 1) :
    μ[fun ω => Real.exp (-Y ω) | m] ≤ᵐ[μ]
      fun ω => Real.exp (-(chordSlope * μ[Y | m] ω)) := by
  have hi := integrable_unitObs μ hY hb
  let one : Ω → ℝ := fun _ => 1
  have h1 : Integrable one μ := integrable_const 1
  have hle : (fun ω => Real.exp (-Y ω)) ≤ᵐ[μ] one - chordSlope • Y :=
    hb.mono (fun _ h => exp_neg_le_chord h)
  have hc := condExp_mono (m := m) (integrable_exp_neg μ hY hb) (h1.sub (hi.smul chordSlope)) hle
  have hs := condExp_sub (μ := μ) h1 (hi.smul chordSlope) m
  have hm' := condExp_smul (μ := μ) chordSlope Y m
  have hone : μ[one | m] = one := condExp_const hm 1
  filter_upwards [hc, hs, hm'] with ω hω hsub hmul
  calc
    _ ≤ μ[one - chordSlope • Y | m] ω := hω
    _ = 1 - chordSlope * μ[Y | m] ω := by
      rw [hsub]
      simp only [Pi.sub_apply, hone, one, hmul, Pi.smul_apply, smul_eq_mul]
    _ ≤ _ := by linarith [Real.add_one_le_exp (-(chordSlope * μ[Y | m] ω))]

variable (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ)

/-- Accumulated observations up to and including time n. -/
def realized (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, Y (j + 1) ω

/-- Conditional means use the information strictly before each observation. -/
def predictable (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, μ[Y (j + 1) | ℱ j] ω

def score (n : ℕ) (ω : Ω) : ℝ :=
  chordSlope * predictable μ ℱ Y n ω - realized Y n ω

def wealth (n : ℕ) (ω : Ω) : ℝ := Real.exp (score μ ℱ Y n ω)

omit [IsProbabilityMeasure μ] in
private theorem score_measurable (hY : Adapted ℱ Y) (n : ℕ) :
    Measurable[ℱ n] (score μ ℱ Y n) := by
  have hp : Measurable[ℱ n] (predictable μ ℱ Y n) := by
    apply Finset.measurable_fun_sum
    intro j hj
    exact stronglyMeasurable_condExp.measurable.mono
      (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hj))) le_rfl
  have hr : Measurable[ℱ n] (realized Y n) := by
    apply Finset.measurable_fun_sum
    intro j hj
    exact hY.measurable_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  exact (measurable_const.mul hp).sub hr

private theorem wealth_integrable (hY : Adapted ℱ Y)
    (hb : ∀ j, ∀ᵐ ω ∂μ, Y (j + 1) ω ∈ Icc 0 1) (n : ℕ) :
    Integrable (wealth μ ℱ Y n) μ := by
  have hmeas := (score_measurable μ ℱ Y hY n).mono (ℱ.le n) le_rfl
  apply Integrable.of_bound (Real.measurable_exp.comp hmeas).aestronglyMeasurable (Real.exp n)
  have hc (j : ℕ) : ∀ᵐ ω ∂μ, μ[Y (j + 1) | ℱ j] ω ≤ 1 :=
    condExp_le_nonneg_const zero_le_one ((hb j).mono (fun _ h => h.2))
  filter_upwards [ae_all_iff.mpr hc, ae_all_iff.mpr hb] with ω hcω hyω
  change ‖Real.exp (score μ ℱ Y n ω)‖ ≤ Real.exp (n : ℝ)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  unfold score realized predictable
  rw [Finset.mul_sum]
  have hm : (∑ j ∈ Finset.range n, chordSlope * μ[Y (j + 1) | ℱ j] ω) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hcω j) chordSlope_nonneg).trans
          (by simpa using chordSlope_le_one)
      _ = n := by simp
  exact (sub_le_self _ (Finset.sum_nonneg fun j _ => (hyω j).1)).trans hm

/-- Exponentiating the scaled predictable sum minus the realized sum
gives a supermartingale. -/
theorem wealth_supermartingale (hY : Adapted ℱ Y)
    (hb : ∀ j, ∀ᵐ ω ∂μ, Y (j + 1) ω ∈ Icc 0 1) :
    Supermartingale (wealth μ ℱ Y) ℱ μ := by
  apply supermartingale_nat
  · exact fun j => (Real.measurable_exp.comp (score_measurable μ ℱ Y hY j)).stronglyMeasurable
  · exact wealth_integrable μ ℱ Y hY hb
  intro n
  let B : Ω → ℝ := fun ω =>
    Real.exp (score μ ℱ Y n ω + chordSlope * μ[Y (n + 1) | ℱ n] ω)
  let V : Ω → ℝ := fun ω => Real.exp (-Y (n + 1) ω)
  have hB : Measurable[ℱ n] B := Real.measurable_exp.comp
    ((score_measurable μ ℱ Y hY n).add (measurable_const.mul stronglyMeasurable_condExp.measurable))
  have heq : wealth μ ℱ Y (n + 1) = B * V := by
    funext ω
    change Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    simp only [score, predictable, realized, Finset.sum_range_succ]
    ring
  have hI : Integrable (B * V) μ := heq ▸ wealth_integrable μ ℱ Y hY hb (n + 1)
  have hV : Integrable V μ := integrable_exp_neg μ hY.measurable (hb n)
  have hPull := condExp_mul_of_stronglyMeasurable_left hB.stronglyMeasurable hI hV
  have hStep := condExp_exp_neg_le μ (ℱ.le n) hY.measurable (hb n)
  rw [heq]
  filter_upwards [hPull, hStep] with ω hω hstep
  calc
    _ = B ω * μ[V | ℱ n] ω := hω
    _ ≤ B ω * Real.exp (-(chordSlope * μ[Y (n + 1) | ℱ n] ω)) :=
      mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
    _ = wealth μ ℱ Y n ω := by
      unfold B wealth
      rw [← Real.exp_add]
      congr 1
      ring

/-- The finite-sample exponential moment is at most one. -/
theorem integral_exp_predictable_sub_realized_le_one (hY : Adapted ℱ Y)
    (hb : ∀ j, ∀ᵐ ω ∂μ, Y (j + 1) ω ∈ Icc 0 1) (n : ℕ) :
    ∫ ω, Real.exp (chordSlope * predictable μ ℱ Y n ω - realized Y n ω) ∂μ ≤ 1 := by
  have hS := wealth_supermartingale μ ℱ Y hY hb
  calc
    _ = ∫ ω, μ[wealth μ ℱ Y n | ℱ 0] ω ∂μ := (integral_condExp (ℱ.le 0)).symm
    _ ≤ ∫ ω, wealth μ ℱ Y 0 ω ∂μ :=
      integral_mono_ae integrable_condExp (hS.integrable 0) (hS.2.1 0 n (Nat.zero_le n))
    _ = 1 := by simp [wealth, score, predictable, realized]

/-- A joint tail without an independence assumption. The observations may be
the squared marks divided by their common deterministic squared bound. -/
theorem small_realized_large_predictable (hY : Adapted ℱ Y)
    (hb : ∀ j, ∀ᵐ ω ∂μ, Y (j + 1) ω ∈ Icc 0 1)
    (n : ℕ) (a v : ℝ) :
    μ.real {ω | realized Y n ω ≤ a ∧ v ≤ predictable μ ℱ Y n ω} ≤
      Real.exp (a - chordSlope * v) := by
  let t := chordSlope * v - a
  have hsub : {ω | realized Y n ω ≤ a ∧ v ≤ predictable μ ℱ Y n ω} ⊆
      {ω | Real.exp t ≤ wealth μ ℱ Y n ω} := by
    intro ω h
    exact Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_left h.2 chordSlope_nonneg) h.1)
  have htail := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := wealth μ ℱ Y n)
    (ae_of_all _ fun ω => (Real.exp_nonneg _)) (wealth_integrable μ ℱ Y hY hb n) (Real.exp t)
  have h1 := integral_exp_predictable_sub_realized_le_one μ ℱ Y hY hb n
  have hle : μ.real {ω | Real.exp t ≤ wealth μ ℱ Y n ω} ≤ 1 / Real.exp t :=
    (le_div_iff₀ (Real.exp_pos t)).mpr (by simpa [mul_comm] using htail.trans h1)
  refine (measureReal_mono hsub).trans (hle.trans_eq ?_)
  rw [one_div, ← Real.exp_neg]
  congr 1
  unfold t
  ring

/-- Conditional-square tail on the original scale. The parameters a and v
are thresholds for the realized and the predictable sums of squared marks. -/
theorem small_realized_large_predictable_squares (Z : ℕ → Ω → ℝ)
    (hZ : Adapted ℱ Z) {K : ℝ} (hK : 0 < K)
    (hbound : ∀ j, ∀ᵐ ω ∂μ, |Z (j + 1) ω| ≤ K) (n : ℕ) (a v : ℝ) :
    μ.real {ω | (∑ j ∈ Finset.range n, Z (j + 1) ω ^ 2) ≤ a ∧
        v ≤ ∑ j ∈ Finset.range n, μ[(fun x => Z (j + 1) x ^ 2) | ℱ j] ω} ≤
      Real.exp ((a - chordSlope * v) / K^2) := by
  let S : ℕ → Ω → ℝ := fun j ω => Z j ω ^ 2
  let c : ℝ := (K^2)⁻¹
  let U : ℕ → Ω → ℝ := fun j => c • S j
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hK)
  have hU : Adapted ℱ U := fun j => ((hZ j).pow_const 2).const_smul c
  have hunit (j : ℕ) : ∀ᵐ ω ∂μ, U (j + 1) ω ∈ Icc 0 1 := by
    filter_upwards [hbound j] with ω hω
    change c * (Z (j + 1) ω)^2 ∈ Icc 0 1
    refine ⟨mul_nonneg hc.le (sq_nonneg _), ?_⟩
    have hs : (Z (j + 1) ω)^2 ≤ K^2 := sq_le_sq.mpr (by simpa [abs_of_pos hK] using hω)
    exact (mul_le_mul_of_nonneg_left hs hc.le).trans_eq (inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hK)))
  have hr (ω : Ω) : realized U n ω = c * realized S n ω := by
    simp [realized, U, Finset.mul_sum, smul_eq_mul]
  have hm (j : ℕ) : μ[U (j + 1) | ℱ j] =ᵐ[μ] c • μ[S (j + 1) | ℱ j] :=
    condExp_smul (μ := μ) c (S (j + 1)) (ℱ j)
  have hp : ∀ᵐ ω ∂μ, predictable μ ℱ U n ω = c * predictable μ ℱ S n ω := by
    filter_upwards [ae_all_iff.mpr hm] with ω hω
    simp [predictable, Finset.mul_sum, hω, smul_eq_mul]
  have hsub : {ω | realized S n ω ≤ a ∧ v ≤ predictable μ ℱ S n ω} ≤ᵐ[μ]
      {ω | realized U n ω ≤ c * a ∧ c * v ≤ predictable μ ℱ U n ω} := by
    filter_upwards [hp] with ω hω
    intro he
    exact ⟨(hr ω).le.trans (mul_le_mul_of_nonneg_left he.1 hc.le),
      (mul_le_mul_of_nonneg_left he.2 hc.le).trans hω.ge⟩
  calc
    _ ≤ μ.real {ω | realized U n ω ≤ c * a ∧ c * v ≤ predictable μ ℱ U n ω} :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    _ ≤ Real.exp (c * a - chordSlope * (c * v)) :=
      small_realized_large_predictable μ ℱ U hU hunit n (c * a) (c * v)
    _ = _ := by congr 1; unfold c; ring

end

end PoetFormal.EndogenousSpotPredictableVariance
