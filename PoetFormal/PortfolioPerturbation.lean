import PoetFormal.MinimumVariance

/-! # Precision perturbations and minimum-variance portfolios -/

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

theorem matrixOperator_apply_le (A : Matrix ι ι ℝ) (b : V) :
    ‖matrixOperator A b‖ ≤ ‖A‖ * ‖b‖ := by
  rw [Matrix.cstar_norm_def]
  exact (matrixOperator A).le_opNorm b

theorem matrixOperator_sub_apply_le (A B : Matrix ι ι ℝ) (b : V) :
    ‖matrixOperator A b - matrixOperator B b‖ ≤ ‖A - B‖ * ‖b‖ := by
  simpa only [matrixOperator, map_sub, sub_apply] using
    matrixOperator_apply_le (A - B) b

theorem budgetPrecision_error_le (A B : Matrix ι ι ℝ) (b : V) (hb : ‖b‖ ≤ 1) :
    |budgetPrecision B b - budgetPrecision A b| ≤ ‖B⁻¹ - A⁻¹‖ := by
  unfold budgetPrecision
  rw [← inner_sub_right]
  calc
    _ ≤ ‖b‖ * ‖matrixOperator B⁻¹ b - matrixOperator A⁻¹ b‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖B⁻¹ - A⁻¹‖ * 1) := by
      apply mul_le_mul hb _ (norm_nonneg _) zero_le_one
      exact (matrixOperator_sub_apply_le B⁻¹ A⁻¹ b).trans
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ = _ := by ring

theorem minimumVariance_precision_stability (A B : Matrix ι ι ℝ) {b : V}
    (hb : ‖b‖ ≤ 1) {η P ε : ℝ} (hη : 0 < η) (hd : η ≤ budgetPrecision A b)
    (hp : ‖A⁻¹‖ ≤ P) (he : ‖B⁻¹ - A⁻¹‖ ≤ ε) (hsmall : ε ≤ η / 2) :
    η / 2 ≤ budgetPrecision B b ∧
    |minimumVariance B b - minimumVariance A b| ≤ (2 / η ^ 2) * ε ∧
    ‖minimumVarianceWeights B b - minimumVarianceWeights A b‖ ≤
      (2 / η + (2 / η ^ 2) * P) * ε := by
  let d := budgetPrecision A b
  let e := budgetPrecision B b
  have hε : 0 ≤ ε := (norm_nonneg _).trans he
  have hP : 0 ≤ P := (norm_nonneg _).trans hp
  have hdiff : |e - d| ≤ ε := (budgetPrecision_error_le A B b hb).trans he
  have hd0 : 0 < d := hη.trans_le hd
  have he_low : η / 2 ≤ e := by
    have hh := (abs_le.mp hdiff).1
    change η ≤ d at hd
    linarith
  have he0 : 0 < e := (half_pos hη).trans_le he_low
  have hscale : e⁻¹ ≤ 2 / η := by
    rw [show 2 / η = (η / 2)⁻¹ by ring]
    exact (inv_le_inv₀ he0 (half_pos hη)).mpr he_low
  have hv : |e⁻¹ - d⁻¹| ≤ (2 / η ^ 2) * ε := by
    have heprod : η ^ 2 / 2 ≤ e * d := by
      convert mul_le_mul he_low hd hη.le he0.le using 1
      ring
    have hrev : |d - e| ≤ ε := by rwa [abs_sub_comm]
    calc
      _ = |d - e| / (e * d) := by rw [inv_sub_inv he0.ne' hd0.ne', abs_div, abs_of_pos (mul_pos he0 hd0)]
      _ ≤ ε / (e * d) := div_le_div_of_nonneg_right hrev (mul_nonneg he0.le hd0.le)
      _ ≤ ε / (η ^ 2 / 2) := div_le_div_of_nonneg_left hε (by positivity) heprod
      _ = _ := by ring
  refine ⟨he_low, hv, ?_⟩
  have hx : ‖matrixOperator A⁻¹ b‖ ≤ P := by
    exact (matrixOperator_apply_le A⁻¹ b).trans
      ((mul_le_mul hp hb (norm_nonneg _) hP).trans_eq (mul_one P))
  have hdx : ‖matrixOperator B⁻¹ b - matrixOperator A⁻¹ b‖ ≤ ε := by
    exact (matrixOperator_sub_apply_le B⁻¹ A⁻¹ b).trans
      ((mul_le_mul he hb (norm_nonneg _) hε).trans_eq (mul_one ε))
  rw [minimumVarianceWeights, ite_eq_left he0, minimumVarianceWeights, ite_eq_left hd0]
  change ‖e⁻¹ • matrixOperator B⁻¹ b - d⁻¹ • matrixOperator A⁻¹ b‖ ≤ _
  rw [show e⁻¹ • matrixOperator B⁻¹ b - d⁻¹ • matrixOperator A⁻¹ b =
      e⁻¹ • (matrixOperator B⁻¹ b - matrixOperator A⁻¹ b) +
        (e⁻¹ - d⁻¹) • matrixOperator A⁻¹ b by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he0)]
  calc
    _ ≤ (2 / η) * ε + ((2 / η ^ 2) * ε) * P :=
      add_le_add (mul_le_mul hscale hdx (norm_nonneg _) (by positivity))
        (mul_le_mul hv hx (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem minimumVariance_true_regret_bound {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {κ : ℝ} (hκ : 0 < κ) (hc : Coercive A κ) {b : V} (hb : b ≠ 0)
    {R : ℝ} (hR : 0 ≤ R)
    (hw : ‖minimumVarianceWeights B b - minimumVarianceWeights A b‖ ≤ R) :
    0 ≤ quadraticRisk A (minimumVarianceWeights B b) - minimumVariance A b ∧
    quadraticRisk A (minimumVarianceWeights B b) - minimumVariance A b ≤ ‖A‖ * R ^ 2 := by
  rw [minimumVariance_exact_regret hA (posDef_of_coercive hA hκ hc).isUnit hb
    (budgetPrecision_pos hA hκ hc hb) (minimumVarianceWeights_feasible B hb)]
  let x := minimumVarianceWeights B b - minimumVarianceWeights A b
  change 0 ≤ quadraticRisk A x ∧ quadraticRisk A x ≤ _
  refine ⟨(mul_nonneg hκ.le (sq_nonneg _)).trans (hc x), ?_⟩
  unfold quadraticRisk
  calc
    _ ≤ ‖x‖ * ‖matrixOperator A x‖ := real_inner_le_norm _ _
    _ ≤ R * (‖A‖ * R) := by
      exact mul_le_mul hw
        ((matrixOperator_apply_le A x).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
        (norm_nonneg _) hR
    _ = _ := by ring

end
end PoetFormal
