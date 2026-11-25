import PoetFormal.MatrixNorm
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal

noncomputable abbrev matrixOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A

/-- A positive lower bound for the quadratic form, in the Euclidean norm. -/
def Coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (κ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ι, κ * ‖x‖ ^ 2 ≤ ⟪x, matrixOperator A x⟫

theorem posDef_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {κ : ℝ} (hA : A.IsHermitian) (hκ : 0 < κ)
    (hc : Coercive A κ) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hA
  intro x hx
  have hx' : WithLp.toLp 2 x ≠ (0 : EuclideanSpace ℝ ι) := by
    intro h
    apply hx
    simpa using congrArg WithLp.ofLp h
  have hp := (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hx'))).trans_le
    (hc (WithLp.toLp 2 x))
  simpa only [matrixOperator, Matrix.inner_toEuclideanCLM, WithLp.ofLp_toLp, star_trivial]
    using hp

theorem coercive_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {κ ε : ℝ}
    (hc : Coercive A κ) (he : ‖B - A‖ ≤ ε) : Coercive B (κ - ε) := by
  intro x
  have hnorm : ‖matrixOperator (B - A) x‖ ≤ ε * ‖x‖ :=
    ((matrixOperator (B - A)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by simpa only [matrixOperator, ← Matrix.cstar_norm_def]
        using he) (norm_nonneg x))
  have habs : |⟪x, matrixOperator (B - A) x⟫| ≤ ε * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖x‖ * ‖matrixOperator (B - A) x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (ε * ‖x‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg x)
      _ = _ := by ring
  have hlo := (abs_le.mp habs).1
  have hlin : matrixOperator (B - A) x = matrixOperator B x - matrixOperator A x := by
    simp only [matrixOperator, map_sub, sub_apply]
  rw [hlin, inner_sub_right] at hlo
  nlinarith [hc x]

theorem inverse_opNorm_le_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {κ : ℝ} (hA : A.IsHermitian) (hκ : 0 < κ)
    (hc : Coercive A κ) : ‖A⁻¹‖ ≤ 1 / κ := by
  have hu := (posDef_of_coercive hA hκ hc).isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  rw [Matrix.cstar_norm_def]
  apply (matrixOperator A⁻¹).opNorm_le_bound (by positivity)
  intro y
  let x := matrixOperator A⁻¹ y
  have hAx : matrixOperator A x = y := by
    change (matrixOperator A * matrixOperator A⁻¹) y = y
    rw [← map_mul, hmul, map_one, one_apply_eq_self]
  have hquad := hc x
  rw [hAx] at hquad
  have hcs := real_inner_le_norm x y
  have hbound : κ * ‖x‖ ≤ ‖y‖ := by
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      nlinarith
  change ‖x‖ ≤ 1 / κ * ‖y‖
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ]
  nlinarith

/-- Both actual matrix inverses exist; the bound is a consequence, not a hypothesis. -/
theorem inverse_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {κ ε : ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hκ : 0 < κ)
    (hε : 0 ≤ ε) (hsmall : ε < κ) (hc : Coercive A κ) (he : ‖B - A‖ ≤ ε) :
    A.PosDef ∧ B.PosDef ∧ IsUnit A ∧ IsUnit B ∧
      ‖B⁻¹ - A⁻¹‖ ≤ ε / (κ * (κ - ε)) := by
  have hcB := coercive_perturbation hc he
  have hkB : 0 < κ - ε := sub_pos.mpr hsmall
  have hpA := posDef_of_coercive hA hκ hc
  have hpB := posDef_of_coercive hB hkB hcB
  refine ⟨hpA, hpB, hpA.isUnit, hpB.isUnit, ?_⟩
  have hAi := inverse_opNorm_le_of_coercive hA hκ hc
  have hBi := inverse_opNorm_le_of_coercive hB hkB hcB
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hpA.isUnit
  have hBd := (Matrix.isUnit_iff_isUnit_det B).mp hpB.isUnit
  have hid : B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAd,
      Matrix.nonsing_inv_mul B hBd, mul_one, one_mul]
  have he' : ‖A - B‖ ≤ ε := by simpa only [norm_sub_rev] using he
  calc
    ‖B⁻¹ - A⁻¹‖ = ‖B⁻¹ * (A - B) * A⁻¹‖ := congrArg norm hid
    _ ≤ (‖B⁻¹‖ * ‖A - B‖) * ‖A⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 / (κ - ε) * ε) * (1 / κ) := by
      exact mul_le_mul (mul_le_mul hBi he' (norm_nonneg _) (by positivity)) hAi
        (norm_nonneg _) (by positivity)
    _ = ε / (κ * (κ - ε)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end PoetFormal
