import PoetFormal.DenseBaselineSeparation

-- Transitive axiom checks for the complete source construction and its actual selected endpoints.

#print axioms PoetFormal.IIDSourceProcess.shift_law
#print axioms PoetFormal.IIDSourceProcess.stationary
#print axioms PoetFormal.IIDSourceProcess.independent
#print axioms PoetFormal.IIDSourceProcess.past_future_independent
#print axioms PoetFormal.IIDSourceProcess.mixing_zero
#print axioms PoetFormal.IIDSourceProcess.eval_law

#print axioms PoetFormal.TernarySourceLaw.value_measurable
#print axioms PoetFormal.TernarySourceLaw.value_bound
#print axioms PoetFormal.TernarySourceLaw.integral_formula
#print axioms PoetFormal.TernarySourceLaw.mean_zero
#print axioms PoetFormal.TernarySourceLaw.second_moment
#print axioms PoetFormal.TernarySourceLaw.fourth_moment
#print axioms PoetFormal.TernarySourceLaw.centered_square_second
#print axioms PoetFormal.TernarySourceLaw.centered_square_fourth
#print axioms PoetFormal.TernarySourceLaw.tail_bound

#print axioms PoetFormal.finite_independent_power_product
#print axioms PoetFormal.finite_independent_add_second
#print axioms PoetFormal.finite_independent_add_fourth
#print axioms PoetFormal.finite_independent_sum_moments

#print axioms PoetFormal.TernaryVectorLaw.integral_eval
#print axioms PoetFormal.TernaryVectorLaw.independent
#print axioms PoetFormal.TernaryVectorLaw.mean_zero
#print axioms PoetFormal.TernaryVectorLaw.coordinate_second
#print axioms PoetFormal.TernaryVectorLaw.covariance
#print axioms PoetFormal.TernaryVectorLaw.sum_fourth
#print axioms PoetFormal.TernaryVectorLaw.square_fluctuation_fourth
#print axioms PoetFormal.TernaryVectorLaw.coordinate_tail
#print axioms PoetFormal.TernaryVectorLaw.product_variance

#print axioms PoetFormal.TernaryPairLaw.moment
#print axioms PoetFormal.TernaryPairLaw.mean_zero
#print axioms PoetFormal.TernaryPairLaw.second_moment
#print axioms PoetFormal.TernaryPairLaw.fourth_moment
#print axioms PoetFormal.TernaryPairLaw.integral_eval
#print axioms PoetFormal.TernaryPairLaw.vector_sum_fourth
#print axioms PoetFormal.TernaryPairLaw.cross_sum_fourth

#print axioms PoetFormal.TernaryFactorProcess.stationary
#print axioms PoetFormal.TernaryFactorProcess.mixing_zero
#print axioms PoetFormal.TernaryFactorProcess.row_preserving
#print axioms PoetFormal.TernaryFactorProcess.residual_row_preserving
#print axioms PoetFormal.TernaryFactorProcess.factor_preserving
#print axioms PoetFormal.TernaryFactorProcess.integral_marginal
#print axioms PoetFormal.TernaryFactorProcess.factor_mean
#print axioms PoetFormal.TernaryFactorProcess.residual_mean
#print axioms PoetFormal.TernaryFactorProcess.factor_second
#print axioms PoetFormal.TernaryFactorProcess.residual_second
#print axioms PoetFormal.TernaryFactorProcess.factor_residual_second
#print axioms PoetFormal.TernaryFactorProcess.factor_tail
#print axioms PoetFormal.TernaryFactorProcess.residual_tail
#print axioms PoetFormal.TernaryFactorProcess.residual_product_variance
#print axioms PoetFormal.TernaryFactorProcess.residual_pair_preserving
#print axioms PoetFormal.TernaryFactorProcess.residual_cross_time_second

#print axioms PoetFormal.TernaryFactorProcess.residuals_apply
#print axioms PoetFormal.TernaryFactorProcess.residual_pair_integrable
#print axioms PoetFormal.TernaryFactorProcess.residual_inner_mean
#print axioms PoetFormal.TernaryFactorProcess.fluctuation_diagonal
#print axioms PoetFormal.TernaryFactorProcess.fluctuation_off_diagonal
#print axioms PoetFormal.TernaryFactorProcess.normalized_fluctuation_integrable
#print axioms PoetFormal.TernaryFactorProcess.sqrt_fourth
#print axioms PoetFormal.TernaryFactorProcess.normalized_fluctuation_moment
#print axioms PoetFormal.TernaryFactorProcess.loading_noise_fourth
#print axioms PoetFormal.TernaryFactorProcess.normalized_loading_integrable
#print axioms PoetFormal.TernaryFactorProcess.normalized_loading_moment

#print axioms PoetFormal.TernaryFactorProcess.loading_gram
#print axioms PoetFormal.TernaryFactorProcess.loading_eigenvalue
#print axioms PoetFormal.TernaryFactorProcess.noise_covariance
#print axioms PoetFormal.TernaryFactorProcess.noise_row_bound
#print axioms PoetFormal.TernaryFactorProcess.source_factor_mean
#print axioms PoetFormal.TernaryFactorProcess.noise_coercive
#print axioms PoetFormal.TernaryFactorProcess.product_variance_lower
#print axioms PoetFormal.TernaryFactorProcess.dense_population_entry
#print axioms PoetFormal.TernaryFactorProcess.source

#print axioms PoetFormal.TernaryPOETInstance.dimension_pos
#print axioms PoetFormal.TernaryPOETInstance.candidate_bound
#print axioms PoetFormal.TernaryPOETInstance.penalty_valid
#print axioms PoetFormal.TernaryPOETInstance.dimension_tendsto
#print axioms PoetFormal.TernaryPOETInstance.real_dimension_tendsto
#print axioms PoetFormal.TernaryPOETInstance.dimension_growth
#print axioms PoetFormal.TernaryPOETInstance.time_dimension_growth
#print axioms PoetFormal.TernaryPOETInstance.population_diagonal
#print axioms PoetFormal.TernaryPOETInstance.product_variance
#print axioms PoetFormal.TernaryPOETInstance.residual_coercive
#print axioms PoetFormal.TernaryPOETInstance.residual_support
#print axioms PoetFormal.TernaryPOETInstance.rate_tendsto_zero
#print axioms PoetFormal.TernaryPOETInstance.selected_count_consistent
#print axioms PoetFormal.TernaryPOETInstance.selected_recovery
#print axioms PoetFormal.TernaryPOETInstance.selected_common_component
#print axioms PoetFormal.TernaryPOETInstance.full_theorem_3_2
#print axioms PoetFormal.TernaryPOETInstance.full_precision
#print axioms PoetFormal.TernaryPOETInstance.actual_covariance
#print axioms PoetFormal.TernaryPOETInstance.populationCovariance_apply
#print axioms PoetFormal.TernaryPOETInstance.dense_row_budget_lower
#print axioms PoetFormal.TernaryPOETInstance.directSparseRate_ge_log
#print axioms PoetFormal.TernaryPOETInstance.directSparseRate_diverges

namespace TernarySourceAudit
open PoetFormal
open MeasureTheory
local instance : NeZero (TernaryPOETInstance.dimension 0) := ⟨by decide⟩

theorem actual_dense_off_diagonal : ProbabilityTheory.covariance
    (fun ω => factorObservation (TernaryPOETInstance.G 0).B (TernaryPOETInstance.G 0).f
      (TernaryPOETInstance.G 0).u 0 ((TernaryPOETInstance.G 0).Z 0 ω))
    (fun ω => factorObservation (TernaryPOETInstance.G 0).B (TernaryPOETInstance.G 0).f
      (TernaryPOETInstance.G 0).u 1 ((TernaryPOETInstance.G 0).Z 0 ω)) (TernaryPOETInstance.μ 0) = 1 := by
  have hne : (0 : Fin (TernaryPOETInstance.dimension 0)) ≠ 1 := by decide
  simpa only [ite_eq_right hne] using TernaryPOETInstance.actual_covariance 0 0 1

theorem actual_diagonal : ProbabilityTheory.covariance
    (fun ω => factorObservation (TernaryPOETInstance.G 0).B (TernaryPOETInstance.G 0).f
      (TernaryPOETInstance.G 0).u 0 ((TernaryPOETInstance.G 0).Z 0 ω))
    (fun ω => factorObservation (TernaryPOETInstance.G 0).B (TernaryPOETInstance.G 0).f
      (TernaryPOETInstance.G 0).u 0 ((TernaryPOETInstance.G 0).Z 0 ω)) (TernaryPOETInstance.μ 0) = 2 := by
  simpa using TernaryPOETInstance.actual_covariance 0 0 0

end TernarySourceAudit

#print axioms TernarySourceAudit.actual_dense_off_diagonal
#print axioms TernarySourceAudit.actual_diagonal
