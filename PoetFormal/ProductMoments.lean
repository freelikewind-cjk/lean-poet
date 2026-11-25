import PoetFormal.TailMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Product moments for sample covariance under marginal tails

Applying the fourth-moment layer cake to X² gives eighth moments without
an additional tail assumption. Products of coordinates may be dependent.
-/

open MeasureTheory
open scoped ENNReal
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem square_exp_tail {X : Ω → ℝ} {c r : ℝ}
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    ∀ s : ℝ, 0 < s → μ {ω | s < |X ω ^ 2|} ≤
      ENNReal.ofReal (Real.exp (-c * s ^ (r / 2))) := by
  intro s hs
  have hset : {ω | s < |X ω ^ 2|} ⊆ {ω | Real.sqrt s < |X ω|} := by
    intro ω hω
    change s < |X ω ^ 2| at hω
    apply (Real.sqrt_lt hs.le (abs_nonneg _)).mpr
    simpa only [sq_abs, abs_of_nonneg (sq_nonneg (X ω))] using hω
  have he : (Real.sqrt s) ^ r = s ^ (r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 1
    ring
  have h := (measure_mono hset).trans (htail (Real.sqrt s) (Real.sqrt_pos.mpr hs))
  simpa only [he] using h

theorem eighth_moment_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    Integrable (fun ω => X ω ^ 8) μ ∧
      (∫ ω, X ω ^ 8 ∂μ) ≤ tailFourthBudget c (r / 2) := by
  simpa only [← pow_mul, show 2 * 4 = 8 from rfl] using
    fourth_moment_of_exp_tail (hX.pow_const 2) hc (half_pos hr) (square_exp_tail htail)

theorem eighth_moment_of_source_tail {X : Ω → ℝ} (hX : Measurable X)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-(s / b) ^ r))) :
    Integrable (fun ω => X ω ^ 8) μ ∧
      (∫ ω, X ω ^ 8 ∂μ) ≤ tailFourthBudget (b ^ r)⁻¹ (r / 2) :=
  eighth_moment_of_exp_tail hX (inv_pos.mpr (Real.rpow_pos_of_pos hb _)) hr
    (source_tail_to_exp_tail hb htail)

/-- A deliberately simple uniform product budget; no independence premise. -/
theorem product_fourth_moment {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {MX MY : ℝ} (hiX : Integrable (fun ω => X ω ^ 8) μ)
    (hiY : Integrable (fun ω => Y ω ^ 8) μ)
    (hmX : ∫ ω, X ω ^ 8 ∂μ ≤ MX) (hmY : ∫ ω, Y ω ^ 8 ∂μ ≤ MY) :
    Integrable (fun ω => (X ω * Y ω) ^ 4) μ ∧
      (∫ ω, (X ω * Y ω) ^ 4 ∂μ) ≤ MX + MY := by
  have hdom (ω : Ω) : (X ω * Y ω) ^ 4 ≤ X ω ^ 8 + Y ω ^ 8 := by
    nlinarith [sq_nonneg (X ω ^ 4 - Y ω ^ 4), sq_nonneg (X ω ^ 4), sq_nonneg (Y ω ^ 4)]
  have hi : Integrable (fun ω => (X ω * Y ω) ^ 4) μ := by
    apply (hiX.add hiY).mono' ((hX.mul hY).pow_const 4).aestronglyMeasurable
    exact .of_forall fun ω => by
      change ‖(X ω * Y ω) ^ 4‖ ≤ X ω ^ 8 + Y ω ^ 8
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (X ω * Y ω) ^ 4 by positivity)] using hdom ω
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, X ω ^ 8 + Y ω ^ 8 ∂μ := integral_mono hi (hiX.add hiY) hdom
    _ = (∫ ω, X ω ^ 8 ∂μ) + ∫ ω, Y ω ^ 8 ∂μ := integral_add hiX hiY
    _ ≤ _ := add_le_add hmX hmY

/-- Convert an explicit fourth-moment budget into the norm input of Davydov. -/
theorem memLp_four_of_moment {X : Ω → ℝ} (hX : Measurable X) {M : ℝ}
    (hi : Integrable (fun ω => X ω ^ 4) μ) (hm : ∫ ω, X ω ^ 4 ∂μ ≤ M) :
    MemLp X 4 μ ∧ (eLpNorm X 4 μ).toReal ≤ M ^ (1 / 4 : ℝ) := by
  have hpow : (fun ω => ‖X ω‖ ^ (4 : ℝ)) = (fun ω => X ω ^ 4) := by
    funext ω
    rw [Real.rpow_ofNat, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (show 0 ≤ X ω ^ 4 by positivity)]
  constructor
  · apply (integrable_norm_rpow_iff hX.aestronglyMeasurable (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mp
    simpa only [ENNReal.toReal_ofNat, hpow] using hi
  · rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hX.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    rw [hpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hm (by norm_num)

end
end PoetFormal
