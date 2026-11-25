import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Uniform fourth moments from stretched-exponential marginal tails

This is the marginal-tail step in POET Assumption 3.2(iii) -> Lemma C.5.
No independence or Gaussian-distribution assumption is used. The imported
GaussianIntegral file supplies a general stretched-exponential integral.
-/

open MeasureTheory Set
open scoped ENNReal
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite real constant when both arguments are positive. -/
def tailFourthBudget (c r : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, 4 * s ^ 3 * Real.exp (-c * s ^ r)

theorem tailFourthBudget_integrable {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => 4 * s ^ 3 * Real.exp (-c * s ^ r)) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 3) (by norm_num) hr hc).const_mul 4
  simpa only [IntegrableOn, Real.rpow_ofNat, mul_assoc] using h

theorem tailFourthBudget_nonneg (c r : ℝ) : 0 ≤ tailFourthBudget c r := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs.le _)) (Real.exp_pos _).le

private theorem integral_four_cube (x : ℝ) :
    (∫ s : ℝ in 0..x, 4 * s ^ 3) = x ^ 4 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Layer cake gives a finite fourth moment directly from the marginal tail,
without presupposing integrability. -/
theorem fourth_moment_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    Integrable (fun ω => X ω ^ 4) μ ∧
      (∫ ω, X ω ^ 4 ∂μ) ≤ tailFourthBudget c r := by
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => X ω ^ 4) :=
    .of_forall fun _ => by positivity
  have hmeas : AEStronglyMeasurable (fun ω => X ω ^ 4) μ := (hX.pow_const 4).aestronglyMeasurable
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (f := fun ω => |X ω|) (g := fun s => 4 * s ^ 3)
    (.of_forall fun _ => abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hX.norm.aemeasurable)
    (fun t _ => (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; change 0 < s at hs; positivity)
  simp_rw [integral_four_cube, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by
    rw [← abs_pow, abs_of_nonneg (by positivity)]] at hlayer
  have hbudget := tailFourthBudget_integrable hc hr
  have hbudget_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun s : ℝ => 4 * s ^ 3 * Real.exp (-c * s ^ r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    positivity
  have hbound : (∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ) ≤
      ENNReal.ofReal (tailFourthBudget c r) := by
    rw [hlayer, tailFourthBudget, ofReal_integral_eq_lintegral_ofReal hbudget hbudget_nn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-c * s ^ r)) * ENNReal.ofReal (4 * s ^ 3) :=
        by gcongr; exact htail s hs
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
  have hint : Integrable (fun ω => X ω ^ 4) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (tailFourthBudget_nonneg c r)).mp hbound

/-- The L4 norm corresponding to the explicit fourth-moment budget. -/
def tailL4Budget (c r : ℝ) : ℝ := tailFourthBudget c r ^ (1 / 4 : ℝ)

theorem tailL4Budget_nonneg (c r : ℝ) : 0 ≤ tailL4Budget c r :=
  Real.rpow_nonneg (tailFourthBudget_nonneg c r) _

theorem memLp_four_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    MemLp X 4 μ ∧ (eLpNorm X 4 μ).toReal ≤ tailL4Budget c r := by
  obtain ⟨hint, hbound⟩ := fourth_moment_of_exp_tail hX hc hr htail
  have hpow : (fun ω => ‖X ω‖ ^ (4 : ℝ)) = (fun ω => X ω ^ 4) := by
    funext ω
    rw [Real.rpow_ofNat, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (show 0 ≤ X ω ^ 4 by positivity)]
  constructor
  · apply (integrable_norm_rpow_iff hX.aestronglyMeasurable (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mp
    simpa only [ENNReal.toReal_ofNat, hpow] using hint
  · rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hX.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    rw [hpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hbound (by norm_num)

/-- Convert the scale/exponent form used verbatim in POET Assumption 3.2(iii)
to the coefficient/exponent form used by the tail integrals. -/
theorem source_tail_to_exp_tail {X : Ω → ℝ} {b r : ℝ} (hb : 0 < b)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-(s / b) ^ r))) :
    ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-(b ^ r)⁻¹ * s ^ r)) := by
  intro s hs
  convert htail s hs using 1
  rw [Real.div_rpow hs.le hb.le]
  congr 2
  ring

theorem fourth_moment_of_source_tail {X : Ω → ℝ} (hX : Measurable X)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-(s / b) ^ r))) :
    Integrable (fun ω => X ω ^ 4) μ ∧
      (∫ ω, X ω ^ 4 ∂μ) ≤ tailFourthBudget (b ^ r)⁻¹ r :=
  fourth_moment_of_exp_tail hX (inv_pos.mpr (Real.rpow_pos_of_pos hb _)) hr
    (source_tail_to_exp_tail hb htail)

theorem memLp_four_of_source_tail {X : Ω → ℝ} (hX : Measurable X)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-(s / b) ^ r))) :
    MemLp X 4 μ ∧ (eLpNorm X 4 μ).toReal ≤ tailL4Budget (b ^ r)⁻¹ r :=
  memLp_four_of_exp_tail hX (inv_pos.mpr (Real.rpow_pos_of_pos hb _)) hr
    (source_tail_to_exp_tail hb htail)

end
end PoetFormal
