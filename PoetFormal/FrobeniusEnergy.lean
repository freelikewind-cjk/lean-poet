import PoetFormal.MatrixMeanSquare
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Explicit Frobenius energy for the alignment argument

Public statements use an explicit norm name, so importing this module cannot
silently change a covariance operator norm into a Frobenius norm.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace PoetFormal
noncomputable section
variable {m n k : ℕ}

def matrixFrobenius (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := Real.sqrt (matrixEntrySquareSum A)

theorem matrixFrobenius_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixFrobenius A :=
  Real.sqrt_nonneg _

theorem matrixFrobenius_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius A ^ 2 = matrixEntrySquareSum A := Real.sq_sqrt (matrixEntrySquareSum_nonneg A)

theorem matrixFrobenius_eq_norm (A : Matrix (Fin m) (Fin n) ℝ) : matrixFrobenius A = ‖A‖ := by
  simp only [matrixFrobenius, matrixEntrySquareSum, Matrix.frobenius_norm_def,
    Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem matrixFrobenius_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius Aᵀ = matrixFrobenius A := by
  simp only [matrixFrobenius_eq_norm, Matrix.frobenius_norm_transpose]

theorem matrixFrobenius_smul (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius (c • A) = |c| * matrixFrobenius A := by
  simp only [matrixFrobenius_eq_norm, norm_smul, Real.norm_eq_abs]

theorem matrixFrobenius_sub_rev (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius (A - B) = matrixFrobenius (B - A) := by
  simp only [matrixFrobenius_eq_norm, norm_sub_rev]

theorem matrixFrobenius_add_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius (A + B) ≤ matrixFrobenius A + matrixFrobenius B := by
  simpa only [matrixFrobenius_eq_norm] using norm_add_le A B

theorem matrixFrobenius_sub_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius (A - B) ≤ matrixFrobenius A + matrixFrobenius B := by
  simpa only [matrixFrobenius_eq_norm] using norm_sub_le A B

theorem matrixFrobenius_mul_le (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    matrixFrobenius (A * B) ≤ matrixFrobenius A * matrixFrobenius B := by
  simpa only [matrixFrobenius_eq_norm] using Matrix.frobenius_norm_mul A B

theorem trace_transpose_mul_eq_energy (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = matrixFrobenius A ^ 2 := by
  rw [matrixFrobenius_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    matrixEntrySquareSum, pow_two]
  exact Finset.sum_comm

theorem frobenius_inner_bound (A B : Matrix (Fin m) (Fin n) ℝ) :
    |(Aᵀ * B).trace| ≤ matrixFrobenius A * matrixFrobenius B := by
  have he : (Aᵀ * B).trace = ∑ ij : Fin m × Fin n, A ij.1 ij.2 * B ij.1 ij.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [he]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (matrixFrobenius_nonneg A) (matrixFrobenius_nonneg B))).mp
  rw [sq_abs, mul_pow, matrixFrobenius_sq, matrixFrobenius_sq]
  simpa only [Fintype.sum_prod_type, matrixEntrySquareSum] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
      (fun ij => A ij.1 ij.2) (fun ij => B ij.1 ij.2)

theorem gram_difference_frobenius_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius (Aᵀ * A - Bᵀ * B) ≤
      (matrixFrobenius A + matrixFrobenius B) * matrixFrobenius (A - B) := by
  have he : Aᵀ * A - Bᵀ * B = (A - B)ᵀ * A + Bᵀ * (A - B) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  have h := (matrixFrobenius_add_le ((A - B)ᵀ * A) (Bᵀ * (A - B))).trans
    (add_le_add (matrixFrobenius_mul_le (A - B)ᵀ A) (matrixFrobenius_mul_le Bᵀ (A - B)))
  simp only [matrixFrobenius_transpose] at h
  convert h using 1
  ring

theorem normalized_columns_energy (Q : Matrix (Fin m) (Fin n) ℝ)
    (hQ : Qᵀ * Q = (m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    matrixFrobenius Q ^ 2 = (m : ℝ) * n := by
  rw [← trace_transpose_mul_eq_energy, hQ]
  simp [Matrix.trace_smul, Matrix.trace_one]

end
end PoetFormal
