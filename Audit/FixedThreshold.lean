import PoetFormal.POETFullEntry
import Mathlib.Tactic.FinCases

open MeasureTheory PoetFormal
open scoped Matrix BigOperators

#print axioms loadingProjection_symmetric
#print axioms loadingProjection_entry
#print axioms loadingProjection_fix
#print axioms loadingProjection_mul_sample
#print axioms loadingProjection_residual_sandwich
#print axioms pca_residual_covariance_spatial_projection
#print axioms loadingProjection_entry_bound
#print axioms matrix_product_entry_bound_by_row
#print axioms matrix_product_entry_bound_by_column
#print axioms left_complement_entry_bound
#print axioms right_complement_entry_bound
#print axioms complement_sandwich_entry_bound
#print axioms complement_noise_error_bound
#print axioms projected_factor_identity
#print axioms projected_factor_entry_bound
#print axioms projected_covariance_error_bound
#print axioms spatialProjectionMass_nonneg
#print axioms pca_spatial_projection_bounds
#print axioms pca_residual_covariance_cancellation_bound
#print axioms FixedFactorSource.residual_covariance_cancellation_bound
#print axioms uniformEntryFixedConfidence_of_log_confidence
#print axioms FixedFactorSource.residual_products_fixed_confidence
#print axioms FixedFactorSource.cross_products_fixed_confidence
#print axioms FixedFactorSource.factor_products_fixed_confidence
#print axioms observation_covariance_factor_decomposition
#print axioms FixedFactorSource.observed_covariance_entry_bound
#print axioms FixedFactorSource.observed_covariance_entry_tail
#print axioms FixedFactorSource.observed_covariance_fixed_confidence
#print axioms projected_residual_radius_rate_bound
#print axioms FixedFactorSource.residual_covariance_cancellation_tail
#print axioms FixedFactorSource.residual_covariance_fixed_confidence
#print axioms uniformEntryFixedConfidence_transfer
#print axioms FixedFactorSource.selected_residual_covariance_fixed_confidence
#print axioms FixedFactorSource.selected_residual_threshold_events_probability
#print axioms FixedFactorSource.selectedResidualOperatorError_measurable
#print axioms FixedFactorSource.selected_residual_operator_fixed_confidence
#print axioms FixedFactorSource.selected_residual_covariance_isBigO_approximate_sparse
#print axioms offDiagonalThreshold_exact_row_bound
#print axioms offDiagonalThreshold_exact_opNorm_bound
#print axioms FixedFactorSource.selected_thresholded_covariance_exact_on_events
#print axioms FixedFactorSource.selected_residual_operator_exact_fixed_confidence
#print axioms FixedFactorSource.selected_residual_covariance_isBigO_exact_sparse
#print axioms real_matrix_inverse_measurable
#print axioms FixedFactorSource.selectedResidualInverseError_measurable
#print axioms FixedFactorSource.selected_residual_singular_event_measurable
#print axioms FixedFactorSource.selected_residual_inverse_good_of_error
#print axioms FixedFactorSource.selected_residual_inverse_transfer
#print axioms FixedFactorSource.selected_residual_precision_approximate_sparse
#print axioms FixedFactorSource.selected_residual_precision_exact_sparse

#print axioms uniformEntryBigO_of_fixedConfidence
#print axioms offDiagonalThreshold_deviation
#print axioms FixedFactorSource.observed_population_second_moment
#print axioms FixedFactorSource.observed_mean_zero
#print axioms FixedFactorSource.observed_population_covariance
#print axioms FixedFactorSource.selectedPOETCovariance_eq_loading_gram
#print axioms FixedFactorSource.selectedPOETCovariance_diagonal
#print axioms FixedFactorSource.selectedPOETCovarianceError_measurable
#print axioms FixedFactorSource.selectedPOETCovariance_entry_bound
#print axioms FixedFactorSource.selected_POET_covariance_entry_fixed_confidence
#print axioms FixedFactorSource.selected_POET_covariance_entries_isBigO_and_consistent

namespace FixedThresholdExample
noncomputable section

def L : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
def P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem normalized_loading_projection : loadingProjection L (fun _ => 2) = P := by
  ext i j
  rw [loadingProjection_entry]
  fin_cases i <;> fin_cases j <;> norm_num [L,P,Fin.sum_univ_one]

theorem nonzero_residual_sandwich :
    (1 - loadingProjection L (fun _ => 2)) *
      (!![3 / 2, 1 / 2; 1 / 2, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (1 - loadingProjection L (fun _ => 2))ᵀ =
      (!![1 / 2, -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [normalized_loading_projection]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_two]

/-- First-order loading leakage yields exactly quadratic common covariance. -/
theorem quadratic_common_leakage (t : ℝ) :
    ((1 - P) * (!![1 + t; 1 - t] : Matrix (Fin 2) (Fin 1) ℝ)) *
      ((1 - P) * (!![1 + t; 1 - t] : Matrix (Fin 2) (Fin 1) ℝ))ᵀ =
      (!![t ^ 2, -(t ^ 2); -(t ^ 2), t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.one_apply,
      Fin.sum_univ_two,Fin.sum_univ_one] <;> ring

theorem noise_projection_distortion :
    (1 - P) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - P)ᵀ - 1 = -P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.one_apply,
      Fin.sum_univ_two]

theorem empty_loading_projection {p : ℕ} (A : Matrix (Fin p) (Fin 0) ℝ) (lam : Fin 0 → ℝ) :
    loadingProjection A lam = 0 := by
  ext i j
  simp [loadingProjection_entry]

/-- The population target is dense even though the noise covariance is diagonal. -/
theorem dense_factor_covariance :
    L * Lᵀ + (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_one]

-- One nonzero per row; retained diagonals contribute to the support count.
open scoped Matrix.Norms.L2Operator in
theorem exact_sparse_operator_example :
    ‖offDiagonalThreshold hardThreshold (Matrix.of fun _ _ => (1 / 4 : ℝ))
      (!![9 / 8, 1 / 8; 1 / 8, 7 / 8] : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ ≤ 1 / 2 := by
  have h := offDiagonalThreshold_exact_opNorm_bound hardThreshold_rule
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (!![9 / 8, 1 / 8; 1 / 8, 7 / 8])
    (Matrix.of fun _ _ => (1 / 4 : ℝ))
    (by intro i j; simp [Matrix.one_apply,eq_comm])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; rfl) (k := 1) (Λ := 1 / 4) (by norm_num)
    (by intro i j; norm_num) (by intro i j; norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply])
    (by intro i; simp)
    (by intro i; fin_cases i <;> norm_num [Finset.univ_fin2,Matrix.one_apply] <;> decide)
  norm_num at h
  exact h

theorem zero_diagonal_requires_support_condition :
    offDiagonalThreshold hardThreshold (Matrix.of fun _ _ => (1 : ℝ))
      (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0) h
  norm_num [offDiagonalThreshold] at he

theorem actual_inverse_at_and_away_from_singularity (t : ℝ) :
    ((!![t] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) 0 0 = t⁻¹ := by
  simp [Ring.inverse_eq_inv]

theorem inverse_map_including_singular_matrices :
    Measurable fun t : ℝ => ((!![t] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) 0 0 := by
  simp only [actual_inverse_at_and_away_from_singularity]
  exact measurable_id.inv

-- Raw moments require the source zero-mean premise before being called covariance.
theorem nonzero_mean_changes_covariance :
    (∫ _ω : ℝ, (1 : ℝ) * 1 ∂(Measure.dirac 0)) = 1 ∧
    ProbabilityTheory.covariance (fun _ω : ℝ => (1 : ℝ)) (fun _ω : ℝ => (1 : ℝ)) (Measure.dirac 0) = 0 := by
  norm_num [ProbabilityTheory.covariance]

-- Threshold corrections vanish on the diagonal, even for a very large threshold.
theorem full_reconstruction_keeps_sample_diagonal :
    ((!![3, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ) - !![1, 1 / 4; 1 / 4, 2] +
      offDiagonalThreshold hardThreshold (Matrix.of fun _ _ => (10 : ℝ)) !![1, 1 / 4; 1 / 4, 2]) =
      (!![3, 7 / 4; 7 / 4, 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [offDiagonalThreshold,hardThreshold]

end
end FixedThresholdExample

#print axioms FixedThresholdExample.normalized_loading_projection
#print axioms FixedThresholdExample.nonzero_residual_sandwich
#print axioms FixedThresholdExample.quadratic_common_leakage
#print axioms FixedThresholdExample.noise_projection_distortion
#print axioms FixedThresholdExample.empty_loading_projection
#print axioms FixedThresholdExample.dense_factor_covariance
#print axioms FixedThresholdExample.exact_sparse_operator_example
#print axioms FixedThresholdExample.zero_diagonal_requires_support_condition
#print axioms FixedThresholdExample.actual_inverse_at_and_away_from_singularity
#print axioms FixedThresholdExample.inverse_map_including_singular_matrices

#print axioms FixedThresholdExample.nonzero_mean_changes_covariance
#print axioms FixedThresholdExample.full_reconstruction_keeps_sample_diagonal
