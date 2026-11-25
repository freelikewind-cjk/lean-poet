import PoetFormal.POETRelative
import Mathlib.Tactic.FinCases

open MeasureTheory PoetFormal
open scoped Matrix BigOperators Matrix.Norms.L2Operator

#print axioms real_opNorm_transpose
#print axioms matrixFrobenius_mul_opNorm_left
#print axioms matrixFrobenius_mul_opNorm_right
#print axioms matrixFrobenius_le_sqrt_columns_opNorm
#print axioms matrix_opNorm_le_frobenius
#print axioms matrixFrobenius_sandwich_opNorm
#print axioms covarianceWhitener_symmetric
#print axioms covarianceWhitener_square
#print axioms covarianceWhitener_isUnit
#print axioms covarianceWhitener_identity
#print axioms covarianceWhitener_norm_sq
#print axioms covarianceWhitener_norm_sq_le
#print axioms coercive_signal_add
#print axioms whitened_loading_opNorm_le_one
#print axioms relativeFrobenius_nonneg
#print axioms relativeFrobenius_transpose
#print axioms relativeFrobenius_add_le
#print axioms relativeFrobenius_le_opNorm
#print axioms whitened_error_gram_frobenius
#print axioms whitened_loading_cross_frobenius
#print axioms whitened_alignment_frobenius
#print axioms full_covariance_error_decomposition
#print axioms full_covariance_relative_bound
#print axioms matrixFrobenius_le_sqrt_rows
#print axioms alignment_opNorm_le_two
#print axioms covarianceWhitener_norm_le_coercive_constant
#print axioms full_covariance_relative_row_bound
#print axioms FixedFactorSource.selectedRelativeCovarianceError_nonneg
#print axioms FixedFactorSource.selectedRelativeCovarianceError_measurable
#print axioms FixedFactorSource.selectedPOETCovariance_eq_fixed_loading_on_count
#print axioms FixedFactorSource.selected_relative_covariance_on_events
#print axioms FixedFactorSource.selected_relative_covariance_tail
#print axioms relativeSignalRate_nonneg
#print axioms sqrt_dimension_loading_sq
#print axioms alignment_div_sqrt_le_loading
#print axioms loading_le_sparse_rate
#print axioms sparse_row_budget_lower
#print axioms relativeRateConstant_pos
#print axioms relative_covariance_radius_rate
#print axioms FixedFactorSource.selected_relative_covariance_transfer
#print axioms exact_row_budget_pos
#print axioms FixedFactorSource.selected_POET_relative_covariance_approximate_sparse
#print axioms FixedFactorSource.selected_POET_relative_covariance_exact_sparse

namespace RelativeCovarianceExample
noncomputable section

theorem rectangular_energy :
    matrixFrobenius (!![1, 0, 0; 0, 2, 0] : Matrix (Fin 2) (Fin 3) ℝ) = Real.sqrt 5 := by
  norm_num [matrixFrobenius, matrixEntrySquareSum, Fin.sum_univ_two, Fin.sum_univ_three]

theorem identity_energy (p : ℕ) : matrixFrobenius (1 : Matrix (Fin p) (Fin p) ℝ) = Real.sqrt p := by
  simp [matrixFrobenius, matrixEntrySquareSum, Matrix.one_apply]

/-- The population-relative normalization has no leftover sqrt(p) factor. -/
theorem normalized_population (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosDef) : relativeFrobenius A A = 1 := by
  rw [relativeFrobenius, covarianceWhitener_identity A hA, identity_energy]
  exact div_self (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hp)))

/-- Multiplicative population error has the same relative size in every dimension. -/
theorem multiplicative_error (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosDef) (t : ℝ) :
    relativeFrobenius A (t • A) = |t| := by
  unfold relativeFrobenius
  rw [Matrix.mul_smul, Matrix.smul_mul, matrixFrobenius_smul, covarianceWhitener_identity A hA, identity_energy]
  have hs : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hp))
  field_simp

def B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
def Sigma : Matrix (Fin 2) (Fin 2) ℝ := B * Bᵀ + 1

theorem dense_population : Sigma = (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Sigma, B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_one]

theorem dense_positive : Sigma.PosDef := by
  apply Matrix.PosDef.posSemidef_add _ Matrix.PosDef.one
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B

theorem dense_whitening : covarianceWhitener Sigma * Sigma * (covarianceWhitener Sigma)ᵀ = 1 :=
  covarianceWhitener_identity Sigma dense_positive

theorem dense_loading_contraction : ‖covarianceWhitener Sigma * B‖ ≤ 1 :=
  whitened_loading_opNorm_le_one B 1 Matrix.PosSemidef.one dense_positive

/-- The full covariance has a linear loading-error term, unlike projected residual leakage. -/
theorem full_signal_linear_error (t : ℝ) :
    ((1 + t) • B) * ((1 + t) • B)ᵀ - B * Bᵀ =
      (!![2 * t + t ^ 2, 2 * t + t ^ 2; 2 * t + t ^ 2, 2 * t + t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Fin.sum_univ_one] <;> ring

/-- Empty factor spaces remain allowed by the deterministic alignment bound. -/
theorem empty_alignment : ‖(0 : Matrix (Fin 0) (Fin 0) ℝ)‖ ≤ 2 := by simp

/-- A positive diagonal forbids a zero exact-sparsity budget. -/
theorem identity_support_budget (k : ℕ)
    (hk : ∀ i : Fin 2, (Finset.univ.filter fun j => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≠ 0).card ≤ k) :
    0 < k := exact_row_budget_pos 1 (by decide) (by intro i; simp) hk

end
end RelativeCovarianceExample

#print axioms RelativeCovarianceExample.rectangular_energy
#print axioms RelativeCovarianceExample.identity_energy
#print axioms RelativeCovarianceExample.normalized_population
#print axioms RelativeCovarianceExample.multiplicative_error
#print axioms RelativeCovarianceExample.dense_population
#print axioms RelativeCovarianceExample.dense_positive
#print axioms RelativeCovarianceExample.dense_whitening
#print axioms RelativeCovarianceExample.dense_loading_contraction
#print axioms RelativeCovarianceExample.full_signal_linear_error
#print axioms RelativeCovarianceExample.empty_alignment
#print axioms RelativeCovarianceExample.identity_support_budget
