import PoetFormal.ProductSampling
import PoetFormal.FactorRecoveryBounds

/-! # Linear combinations of centered sample averages

These lemmas assemble the factor-model observation error from the already
proved factor, residual and cross-product sampling errors.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}

theorem measurable_centeredAverage (μ : Measure Ω) (X : Fin T → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) : Measurable (centeredAverage μ X) :=
  (Finset.measurable_sum _ (fun t _ => (hX t).sub measurable_const)).div_const _

theorem centeredAverage_add (μ : Measure Ω) (X Y : Fin T → Ω → ℝ)
    (hX : ∀ t, Integrable (X t) μ) (hY : ∀ t, Integrable (Y t) μ) (ω : Ω) :
    centeredAverage μ (fun t ω => X t ω + Y t ω) ω =
      centeredAverage μ X ω + centeredAverage μ Y ω := by
  have hm t := integral_add (hX t) (hY t)
  simp only [centeredAverage, hm]
  have he (a b c d : ℝ) : a + b - (c + d) = (a - c) + (b - d) := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, add_div]

theorem centeredAverage_const_mul (μ : Measure Ω) (X : Fin T → Ω → ℝ) (c : ℝ) (ω : Ω) :
    centeredAverage μ (fun t ω => c * X t ω) ω = c * centeredAverage μ X ω := by
  simp only [centeredAverage, integral_const_mul, ← mul_sub, ← Finset.mul_sum]
  ring

theorem centeredAverage_sum {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (X : ι → Fin T → Ω → ℝ)
    (hi : ∀ i t, Integrable (X i t) μ) (ω : Ω) :
    centeredAverage μ (fun t ω => ∑ i, X i t ω) ω = ∑ i, centeredAverage μ (X i) ω := by
  have hm t := integral_finsetSum Finset.univ (fun i _ => hi i t)
  simp only [centeredAverage, hm, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_div _ _ _

/-- A finite coefficient bound with all dependence between summands allowed. -/
theorem finite_weighted_square_moment {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (w : ι → ℝ)
    (hX : ∀ i, Measurable (X i)) {C L : ℝ}
    (hw : ∀ i, |w i| ≤ C) (hi : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hm : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ L / (T : ℝ)) :
    Integrable (fun ω => (∑ i, w i * X i ω) ^ 2) μ ∧
      (∫ ω, (∑ i, w i * X i ω) ^ 2 ∂μ) ≤
        (Fintype.card ι : ℝ) ^ 2 * C ^ 2 * L / (T : ℝ) := by
  have hw2 : (∑ i, w i ^ 2) ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2
      _ = _ := by simp
  have hdom ω : (∑ i, w i * X i ω) ^ 2 ≤
      (Fintype.card ι : ℝ) * C ^ 2 * (∑ i, X i ω ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => X i ω)).trans
      (mul_le_mul_of_nonneg_right hw2 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hQ := (integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul
    ((Fintype.card ι : ℝ) * C ^ 2)
  have hint : Integrable (fun ω => (∑ i, w i * X i ω) ^ 2) μ := by
    apply hQ.mono' ((Finset.measurable_sum _ (fun i _ => (hX i).const_mul (w i))).pow_const 2).aestronglyMeasurable
    exact .of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (∑ i, w i * X i ω))] using hdom ω
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ ω, (Fintype.card ι : ℝ) * C ^ 2 * (∑ i, X i ω ^ 2) ∂μ := integral_mono hint hQ hdom
    _ = (Fintype.card ι : ℝ) * C ^ 2 * (∑ i, ∫ ω, X i ω ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ (Fintype.card ι : ℝ) * C ^ 2 * (∑ _i : ι, L / (T : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hm i) (by positivity)
    _ = _ := by simp; ring

theorem four_square_moment (μ : Measure Ω) (X₁ X₂ X₃ X₄ : Ω → ℝ)
    (hm₁ : Measurable X₁) (hm₂ : Measurable X₂) (hm₃ : Measurable X₃) (hm₄ : Measurable X₄)
    (hi₁ : Integrable (fun ω => X₁ ω ^ 2) μ) (hi₂ : Integrable (fun ω => X₂ ω ^ 2) μ)
    (hi₃ : Integrable (fun ω => X₃ ω ^ 2) μ) (hi₄ : Integrable (fun ω => X₄ ω ^ 2) μ)
    {L₁ L₂ L₃ L₄ : ℝ}
    (hb₁ : ∫ ω, X₁ ω ^ 2 ∂μ ≤ L₁) (hb₂ : ∫ ω, X₂ ω ^ 2 ∂μ ≤ L₂)
    (hb₃ : ∫ ω, X₃ ω ^ 2 ∂μ ≤ L₃) (hb₄ : ∫ ω, X₄ ω ^ 2 ∂μ ≤ L₄) :
    Integrable (fun ω => (X₁ ω + X₂ ω + X₃ ω + X₄ ω) ^ 2) μ ∧
      (∫ ω, (X₁ ω + X₂ ω + X₃ ω + X₄ ω) ^ 2 ∂μ) ≤ 4 * (L₁ + L₂ + L₃ + L₄) := by
  have hdom ω : (X₁ ω + X₂ ω + X₃ ω + X₄ ω) ^ 2 ≤
      4 * (X₁ ω ^ 2 + X₂ ω ^ 2 + X₃ ω ^ 2 + X₄ ω ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using norm_add_four_sq_le (X₁ ω) (X₂ ω) (X₃ ω) (X₄ ω)
  have hQ := (((hi₁.add hi₂).add hi₃).add hi₄).const_mul 4
  have hint : Integrable (fun ω => (X₁ ω + X₂ ω + X₃ ω + X₄ ω) ^ 2) μ := by
    apply hQ.mono' ((((hm₁.add hm₂).add hm₃).add hm₄).pow_const 2).aestronglyMeasurable
    exact .of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X₁ ω + X₂ ω + X₃ ω + X₄ ω)),
        Pi.add_apply] using hdom ω
  have h12 : Integrable (fun ω => X₁ ω ^ 2 + X₂ ω ^ 2) μ := hi₁.add hi₂
  have h123 : Integrable (fun ω => X₁ ω ^ 2 + X₂ ω ^ 2 + X₃ ω ^ 2) μ := h12.add hi₃
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ ω, 4 * (X₁ ω ^ 2 + X₂ ω ^ 2 + X₃ ω ^ 2 + X₄ ω ^ 2) ∂μ := integral_mono hint hQ hdom
    _ = 4 * ((∫ ω, X₁ ω ^ 2 ∂μ) + (∫ ω, X₂ ω ^ 2 ∂μ) +
        (∫ ω, X₃ ω ^ 2 ∂μ) + ∫ ω, X₄ ω ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_add h123 hi₄,
        integral_add h12 hi₃, integral_add hi₁ hi₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hb₁ hb₂) hb₃) hb₄) (by norm_num)

end
end PoetFormal
