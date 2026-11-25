import PoetFormal.FrobeniusOperator
import Mathlib.Analysis.Matrix.Order

/-! # Population covariance whitening without dimension-dependent losses -/
open scoped Matrix BigOperators Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace PoetFormal
noncomputable section
variable {p K : ℕ}

def covarianceWhitener (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt A⁻¹

theorem covarianceWhitener_symmetric (A : Matrix (Fin p) (Fin p) ℝ) :
    (covarianceWhitener A)ᵀ = covarianceWhitener A := by
  have h : (CFC.sqrt A⁻¹).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  simpa only [covarianceWhitener,Matrix.conjTranspose_eq_transpose_of_trivial] using
    h.isHermitian.eq

theorem covarianceWhitener_square (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosSemidef) :
    covarianceWhitener A * covarianceWhitener A = A⁻¹ :=
  CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.nonneg

theorem covarianceWhitener_isUnit (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosDef) :
    IsUnit (covarianceWhitener A) := by
  apply isUnit_mul_self_iff.mp
  rw [covarianceWhitener_square A hA.posSemidef]
  exact hA.inv.isUnit

theorem covarianceWhitener_identity (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosDef) :
    covarianceWhitener A * A * (covarianceWhitener A)ᵀ = 1 := by
  let W := covarianceWhitener A
  have hW := covarianceWhitener_isUnit A hA
  have h := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  rw [← covarianceWhitener_square A hA.posSemidef] at h
  rw [covarianceWhitener_symmetric]
  apply hW.mul_left_cancel
  simp only [← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_one]

theorem covarianceWhitener_norm_sq (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosSemidef) :
    ‖covarianceWhitener A‖ ^ 2 = ‖A⁻¹‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (covarianceWhitener A)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,covarianceWhitener_symmetric,
    covarianceWhitener_square A hA,pow_two] using h.symm

theorem covarianceWhitener_norm_sq_le (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ) (hc : Coercive A κ) :
    ‖covarianceWhitener A‖ ^ 2 ≤ 1 / κ := by
  rw [covarianceWhitener_norm_sq A (posDef_of_coercive hA hκ hc).posSemidef]
  exact inverse_opNorm_le_of_coercive hA hκ hc

theorem coercive_signal_add (B : Matrix (Fin p) (Fin K) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ) {κ : ℝ} (hc : Coercive N κ) :
    Coercive (B * Bᵀ + N) κ := by
  have hP : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  intro x
  have hn := hP.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  have hh := hc x
  simp only [matrixOperator,Matrix.inner_toEuclideanCLM] at hh ⊢
  simp only [Matrix.add_mulVec,dotProduct_add]
  simpa only [star_trivial] using le_add_of_nonneg_left hn |>.trans' hh

theorem whitened_loading_opNorm_le_one (B : Matrix (Fin p) (Fin K) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ) (hN : N.PosSemidef)
    (hA : (B * Bᵀ + N).PosDef) :
    ‖covarianceWhitener (B * Bᵀ + N) * B‖ ≤ 1 := by
  let W := covarianceWhitener (B * Bᵀ + N)
  let X := W * B
  have hnoise : (W * N * Wᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hN.mul_mul_conjTranspose_same W
  have hwh : W * (B * Bᵀ + N) * Wᵀ = 1 := covarianceWhitener_identity _ hA
  have hid : 1 - X * Xᵀ = W * N * Wᵀ := by
    rw [← hwh]
    dsimp [X]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.transpose_mul,Matrix.mul_assoc]
    abel
  have hle : X * Xᵀ ≤ 1 := by rw [Matrix.le_iff,hid]; exact hnoise
  change ‖X‖ ≤ 1
  rw [← real_opNorm_transpose X,Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖WithLp.toLp 2 (Xᵀ *ᵥ WithLp.ofLp x)‖ ≤ 1 * ‖x‖
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (WithLp.ofLp x)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at hn
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose] at hn
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simpa only [WithLp.ofLp_toLp,dotProduct,← pow_two] using sub_nonneg.mp hn

end
end PoetFormal
