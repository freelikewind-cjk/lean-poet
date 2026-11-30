import PoetFormal.DecisionRisk
import Mathlib.Analysis.Matrix.Hermitian

/-! # Minimum variance with one linear budget constraint

For a nonzero budget vector, the inverse formula solves the affine problem.
The fallback is feasible even if the sample inverse or its denominator fails.
-/

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

def budgetPrecision (A : Matrix ι ι ℝ) (b : V) : ℝ :=
  ⟪b, matrixOperator A⁻¹ b⟫

def minimumVariance (A : Matrix ι ι ℝ) (b : V) : ℝ :=
  (budgetPrecision A b)⁻¹

def minimumVarianceWeights (A : Matrix ι ι ℝ) (b : V) : V :=
  if 0 < budgetPrecision A b then minimumVariance A b • matrixOperator A⁻¹ b
  else (⟪b, b⟫ : ℝ)⁻¹ • b

theorem minimumVarianceWeights_feasible (A : Matrix ι ι ℝ) {b : V} (hb : b ≠ 0) :
    ⟪b, minimumVarianceWeights A b⟫ = 1 := by
  have hbb : (⟪b, b⟫ : ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
  unfold minimumVarianceWeights
  split_ifs with h
  · simp only [real_inner_smul_right, minimumVariance, budgetPrecision]
    exact inv_mul_cancel₀ h.ne'
  · simp only [real_inner_smul_right]
    exact inv_mul_cancel₀ hbb

theorem matrixOperator_apply_inverse (A : Matrix ι ι ℝ) (hA : IsUnit A) (b : V) :
    matrixOperator A (matrixOperator A⁻¹ b) = b := by
  change (matrixOperator A * matrixOperator A⁻¹) b = b
  rw [← map_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    map_one, one_apply_eq_self]

theorem budgetPrecision_pos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {κ : ℝ}
    (hκ : 0 < κ) (hc : Coercive A κ) {b : V} (hb : b ≠ 0) :
    0 < budgetPrecision A b := by
  let x := matrixOperator A⁻¹ b
  have hx : matrixOperator A x = b :=
    matrixOperator_apply_inverse A (posDef_of_coercive hA hκ hc).isUnit b
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact hb hx.symm
  rw [budgetPrecision, real_inner_comm]
  change 0 < ⟪x, b⟫
  rw [← hx]
  exact (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hx0))).trans_le (hc x)

theorem minimumVarianceWeights_normalEquation {A : Matrix ι ι ℝ} (hA : IsUnit A)
    {b : V} (hb : 0 < budgetPrecision A b) :
    matrixOperator A (minimumVarianceWeights A b) = minimumVariance A b • b := by
  rw [minimumVarianceWeights, ite_eq_left hb, map_smul, matrixOperator_apply_inverse A hA]

theorem minimumVarianceWeights_risk {A : Matrix ι ι ℝ} (hA : IsUnit A)
    {b : V} (hb : b ≠ 0) (hd : 0 < budgetPrecision A b) :
    quadraticRisk A (minimumVarianceWeights A b) = minimumVariance A b := by
  rw [quadraticRisk, minimumVarianceWeights_normalEquation hA hd, real_inner_smul_right,
    real_inner_comm b (minimumVarianceWeights A b), minimumVarianceWeights_feasible A hb,
    mul_one]

/-- The linear cross terms vanish because both portfolios satisfy the same budget. -/
theorem minimumVariance_exact_regret {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hu : IsUnit A) {b w : V} (hb : b ≠ 0) (hd : 0 < budgetPrecision A b)
    (hw : ⟪b, w⟫ = 1) :
    quadraticRisk A w - minimumVariance A b =
      quadraticRisk A (w - minimumVarianceWeights A b) := by
  let v := minimumVarianceWeights A b
  have hAv : matrixOperator A v = minimumVariance A b • b :=
    minimumVarianceWeights_normalEquation hu hd
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hswap : ⟪v, matrixOperator A w⟫ = ⟪w, matrixOperator A v⟫ := by
    change ⟪v, A.toEuclideanLin w⟫ = ⟪w, A.toEuclideanLin v⟫
    exact (hsym v w).symm.trans (real_inner_comm w (A.toEuclideanLin v))
  have hcross : ⟪w, matrixOperator A v⟫ = minimumVariance A b := by
    rw [hAv, real_inner_smul_right, real_inner_comm b w, hw, mul_one]
  have hself : quadraticRisk A v = minimumVariance A b := minimumVarianceWeights_risk hu hb hd
  change quadraticRisk A w - minimumVariance A b = quadraticRisk A (w - v)
  simp only [quadraticRisk, map_sub, inner_sub_left, inner_sub_right, hswap, hcross]
  change ⟪w, matrixOperator A w⟫ - minimumVariance A b =
    ⟪w, matrixOperator A w⟫ - minimumVariance A b -
      (minimumVariance A b - quadraticRisk A v)
  rw [hself]
  ring

theorem minimumVariance_unique {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {κ : ℝ} (hκ : 0 < κ) (hc : Coercive A κ) {b w : V}
    (hb : b ≠ 0) (hw : ⟪b, w⟫ = 1) :
    κ * ‖w - minimumVarianceWeights A b‖ ^ 2 ≤
      quadraticRisk A w - minimumVariance A b := by
  rw [minimumVariance_exact_regret hA (posDef_of_coercive hA hκ hc).isUnit hb
    (budgetPrecision_pos hA hκ hc hb) hw]
  exact hc _

theorem quadraticRisk_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {x : V} (hx : x ≠ 0) : 0 < quadraticRisk A x := by
  have hf : x.ofLp ≠ 0 := by
    intro he
    exact hx (WithLp.ofLp_injective 2 (by simpa using he))
  simpa only [quadraticRisk, matrixOperator, Matrix.inner_toEuclideanCLM, star_trivial] using
    hA.dotProduct_mulVec_pos hf

theorem minimumVariance_strict_optimum {A : Matrix ι ι ℝ} (hA : A.PosDef) {b w : V}
    (hb : b ≠ 0) (hw : ⟪b, w⟫ = 1) (hne : w ≠ minimumVarianceWeights A b) :
    quadraticRisk A (minimumVarianceWeights A b) < quadraticRisk A w := by
  let z := matrixOperator A⁻¹ b
  have hz : matrixOperator A z = b := matrixOperator_apply_inverse A hA.isUnit b
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, map_zero] at hz
    exact hb hz.symm
  have hd : 0 < budgetPrecision A b := by
    unfold budgetPrecision
    change 0 < ⟪b, z⟫
    rw [real_inner_comm z b, ← hz]
    exact quadraticRisk_pos_of_posDef hA hz0
  have hr := minimumVariance_exact_regret hA.isHermitian hA.isUnit hb hd hw
  rw [← minimumVarianceWeights_risk hA.isUnit hb hd] at hr
  exact sub_pos.mp (hr.trans_gt (quadraticRisk_pos_of_posDef hA (sub_ne_zero.mpr hne)))

end
end PoetFormal
