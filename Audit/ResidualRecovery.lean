import PoetFormal.SelectionConsistencyReduction
import Mathlib.Tactic.FinCases

open PoetFormal
open scoped Matrix BigOperators
namespace ResidualRecoveryExample
noncomputable section

/-- Nonzero noise, exact one-dimensional fit, and actual residual error 4. -/
theorem scalar_actual_error :
    rowMeanEnergy ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) -
      pcaResidual (!![3] : Matrix (Fin 1) (Fin 1) ℝ) (by decide : 1 ≤ 1)) 0 = 4 := by
  let Y : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (by decide : 1 ≤ 1))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul, Nat.cast_one, Matrix.one_apply_eq, mul_one] at hq
  change rowMeanEnergy ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) - pcaResidual Y (by decide : 1 ≤ 1)) 0 = 4
  simp only [rowMeanEnergy, Fin.sum_univ_one, Nat.cast_one, div_one,
    pcaResidual, pcaLoadings, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, inv_one, one_mul]
  change (2 - (3 - 3 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 *
    pcaFactors Y (by decide : 1 ≤ 1) 0 0)) ^ 2 = 4
  have he : 3 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 = 3 := by
    nlinarith
  rw [he]
  norm_num

theorem rectangular_energy :
    matrixFrobenius (!![1, 3; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / (2 * 2) = 15 / 2 := by
  norm_num [matrixFrobenius_sq, matrixEntrySquareSum, Fin.sum_univ_two]

/-- Loss lower bound is nonvacuous for a genuinely perturbed residual matrix. -/
theorem nonzero_recovery_floor :
    (1 : ℝ) ≤ matrixFrobenius (!![2] : Matrix (Fin 1) (Fin 1) ℝ) ^ 2 / (1 * 1) := by
  have h := residual_energy_lower_of_recovery
    (!![3] : Matrix (Fin 1) (Fin 1) ℝ)
    (!![2] : Matrix (Fin 1) (Fin 1) ℝ) (by decide)
    (c := 9) (e := 1)
    (by norm_num [matrixFrobenius_sq, matrixEntrySquareSum, Fin.sum_univ_one])
    (by intro i; norm_num [rowMeanEnergy, Matrix.sub_apply, Fin.sum_univ_one])
  norm_num only [Nat.cast_one] at h
  linarith

/-- Empty factor dimension produces a zero residual-error radius. -/
theorem no_factor_radius (C l e a : ℝ) : residualRowRadius 0 C l e a = 0 := by
  simp [residualRowRadius]

end
end ResidualRecoveryExample

#print axioms PoetFormal.rowMeanEnergy_product_le
#print axioms PoetFormal.rowMeanEnergy_three_le
#print axioms PoetFormal.pca_residual_error_decomposition
#print axioms PoetFormal.sum_row_sq_le_entry_bound
#print axioms PoetFormal.pca_residual_row_error_bound
#print axioms PoetFormal.FixedFactorSource.residualRowError_nonneg
#print axioms PoetFormal.FixedFactorSource.factor_total_energy_of_gram
#print axioms PoetFormal.FixedFactorSource.residual_row_error_of_source
#print axioms PoetFormal.FixedFactorSource.residual_row_error_tail
#print axioms PoetFormal.residual_row_radius_rate_bound
#print axioms PoetFormal.FixedFactorSource.residual_rows_mean_square_isBigO
#print axioms PoetFormal.FixedFactorSource.residual_rows_mean_square_tendsto
#print axioms PoetFormal.matrix_average_energy_le_of_rows
#print axioms PoetFormal.matrix_average_energy_ge_of_rows
#print axioms PoetFormal.residual_energy_lower_of_recovery
#print axioms PoetFormal.pcaResidualLoss_lower_of_recovery
#print axioms PoetFormal.FixedFactorSource.residual_total_energy_lower
#print axioms PoetFormal.FixedFactorSource.selection_loss_lower_of_source
#print axioms PoetFormal.FixedFactorSource.selected_count_le_of_source_events
#print axioms PoetFormal.FixedFactorSource.selected_count_overfit_source_tail
#print axioms PoetFormal.FixedFactorSource.residual_sample_diagonal_tail_tendsto
#print axioms PoetFormal.FixedFactorSource.selection_overfit_tendsto_of_noise_tail
#print axioms PoetFormal.FixedFactorSource.selection_original_IC_consistency_of_noise_tail
#print axioms ResidualRecoveryExample.scalar_actual_error
#print axioms ResidualRecoveryExample.rectangular_energy
#print axioms ResidualRecoveryExample.nonzero_recovery_floor
#print axioms ResidualRecoveryExample.no_factor_radius
