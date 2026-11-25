import PoetFormal.SelectedResidualCovariance
import Mathlib.Tactic.FinCases

open PoetFormal
open scoped Matrix BigOperators

#print axioms residualSampleCovariance_entry
#print axioms residualSampleCovariance_perturbation
#print axioms FixedFactorSource.residual_sample_covariance_error_eq
#print axioms FixedFactorSource.residual_energy_of_sample_error
#print axioms FixedFactorSource.selected_residual_covariance_entry_bound
#print axioms FixedFactorSource.selected_residual_covariance_tail
#print axioms FixedFactorSource.selectedResidualCovarianceError_measurable
#print axioms FixedFactorSource.selected_residual_covariance_event_measurable
#print axioms residual_covariance_radius_rate_bound
#print axioms FixedFactorSource.selected_residual_covariance_isBigO
#print axioms FixedFactorSource.selected_residual_covariance_entries_tendsto_zero

namespace SelectedResidualCovarianceExample
noncomputable section

def U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
def V : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 3, 5]

theorem actual_covariance_difference : residualSampleCovariance V - residualSampleCovariance U =
    (!![3 / 2, 5 / 2; 5 / 2, 9 / 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.sub_apply,residualSampleCovariance_entry,empiricalMoment,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [U,V]

theorem covariance_perturbation_from_actual_rows :
    |(residualSampleCovariance V - residualSampleCovariance U) 1 1| ≤
      2 * Real.sqrt (13 * (1 / 2 : ℝ)) + 1 / 2 := by
  apply residualSampleCovariance_perturbation U V (by decide) (by norm_num) (by norm_num)
  · intro i
    fin_cases i <;> norm_num [rowMeanEnergy,U,Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [rowMeanEnergy,U,V,Matrix.sub_apply,Fin.sum_univ_two]

theorem empty_window_covariance {p : ℕ} (A : Matrix (Fin p) (Fin 0) ℝ) :
    residualSampleCovariance A = 0 := by simp [residualSampleCovariance]

end
end SelectedResidualCovarianceExample

#print axioms SelectedResidualCovarianceExample.actual_covariance_difference
#print axioms SelectedResidualCovarianceExample.covariance_perturbation_from_actual_rows
#print axioms SelectedResidualCovarianceExample.empty_window_covariance
