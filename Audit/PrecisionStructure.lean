import PoetFormal.PrecisionRowBounds
import PoetFormal.PrecisionSpectrum
import Mathlib.Tactic.FinCases

open PoetFormal
open scoped Matrix Matrix.Norms.L2Operator

#print axioms inverse_loading_identity
#print axioms inverse_loading_opNorm_bound
#print axioms inverse_loading_coercive_bound
#print axioms matrix_opNorm_mul_three
#print axioms matrix_opNorm_mul_four
#print axioms full_covariance_linear_error_decomposition
#print axioms full_precision_factor_error_bound
#print axioms coercive_mono
#print axioms coercive_diagonal
#print axioms coercive_of_ordered_eigenvalues
#print axioms inverse_loading_sqrt_dimension_bound
#print axioms full_precision_row_bound

namespace PrecisionStructureExample
noncomputable section

theorem dense_inverse :
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2/3, -1/3; -1/3, 2/3] := by
  norm_num [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]

theorem dense_inverse_loading :
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
      !![1/3; 1/3] := by
  rw [dense_inverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- A large signal covariance perturbation can still have a bounded inverse difference. -/
theorem large_signal_inverse_difference :
    (!![101, 100; 100, 101] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ - (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![-11/67, -11/67; -11/67, -11/67] := by
  rw [dense_inverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]

theorem diagonal_lower_bound :
    Coercive (Matrix.diagonal (![2, 5] : Fin 2 → ℝ)) 2 := by
  apply coercive_diagonal
  intro k
  fin_cases k <;> norm_num

/-- The empty Gram matrix is invertible in its zero-dimensional matrix ring. -/
theorem empty_loading_gram_isUnit (B : Matrix (Fin 2) (Fin 0) ℝ) : IsUnit (Bᵀ * B) := by
  have he : Bᵀ * B = (1 : Matrix (Fin 0) (Fin 0) ℝ) := Subsingleton.elim _ _
  rw [he]
  exact isUnit_one

end
end PrecisionStructureExample

#print axioms PrecisionStructureExample.dense_inverse
#print axioms PrecisionStructureExample.dense_inverse_loading
#print axioms PrecisionStructureExample.large_signal_inverse_difference
#print axioms PrecisionStructureExample.diagonal_lower_bound
#print axioms PrecisionStructureExample.empty_loading_gram_isUnit
