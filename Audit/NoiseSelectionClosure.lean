import PoetFormal.NoiseSelectionAsymptotic

open MeasureTheory Filter Asymptotics PoetFormal
open scoped BigOperators Matrix Topology MatrixOrder Matrix.Norms.L2Operator

#print axioms terminalNoiseTimes_injective
#print axioms paired_matrix_blocks_sum
#print axioms noiseSelectionScale_eq_spatial
#print axioms FixedFactorSource.spatial_noise_block_eq_sum
#print axioms FixedFactorSource.separated_noise_block_range
#print axioms FixedFactorSource.terminal_noise_block_range
#print axioms FixedFactorSource.noise_spatial_gram_range
#print axioms FixedFactorSource.noise_spatial_gram_decomposition
#print axioms three_matrix_sum_tail
#print axioms FixedFactorSource.terminal_noise_cutoff_tail
#print axioms FixedFactorSource.noise_prefix_terminal_tail
#print axioms FixedFactorSource.noise_window_source_tail
#print axioms FixedFactorSource.noise_scale_window_tail
#print axioms noiseMomentRadius_pos
#print axioms factorial_moment_ratio_bound
#print axioms noise_block_mean_ratio_le
#print axioms noise_moment_budget_split
#print axioms matrix_word_penalty_bound
#print axioms noise_moment_budget_exponential
#print axioms noiseLogHeight_one_le
#print axioms noiseLogOrder_bounds
#print axioms noiseLogOrder_two_le
#print axioms noiseLogLaplace_pos
#print axioms noiseLogLaplace_exp
#print axioms noise_log_radius_one_le
#print axioms noise_log_mean_gate
#print axioms noiseGapMultiplier_one_le
#print axioms noiseGapMultiplier_square
#print axioms noiseLogBlock_pos
#print axioms noiseLogBlock_gap
#print axioms square_dimension_le_exp_height
#print axioms FixedFactorSource.noise_scale_logarithmic_tail
#print axioms noiseLogHeight_tendsto
#print axioms noiseLogOrder_tendsto
#print axioms noiseLogLaplace_tendsto
#print axioms noiseLogRadius_height_tendsto
#print axioms noiseLogFailure_tendsto
#print axioms noiseLogHeight_le_four_log_half
#print axioms noiseLogRadius_log_half_tendsto
#print axioms noiseLogThreshold_original_IC_eventually
#print axioms FixedFactorSource.noise_original_IC_comparable_tendsto
#print axioms FixedFactorSource.noise_original_IC_tendsto
#print axioms FixedFactorSource.selection_original_IC_consistency

namespace NoiseSelectionExample
noncomputable section

def U : Matrix (Fin 1) (Fin 7) ℝ := fun _ j => (j.val + 1 : ℕ)
def evenTimes : Fin 2 → Fin 7 := separatedNoiseTimes 0 (by decide : 2 * 1 * 2 + 0 ≤ 7 + 2) 0
def oddTimes : Fin 2 → Fin 7 := separatedNoiseTimes 2 (by decide : 2 * 1 * 2 + 2 ≤ 7 + 2) 0
def tailTimes : Fin 3 → Fin 7 := terminalNoiseTimes (by decide : 4 ≤ 7)

/-- A nondivisible window: the terminal observations contain most of the energy. -/
theorem nondivisible_energies :
    spatialNoiseBlock U evenTimes 0 0 = 5 ∧
    spatialNoiseBlock U oddTimes 0 0 = 25 ∧
    spatialNoiseBlock U tailTimes 0 0 = 110 := by
  norm_num [spatialNoiseBlock,noiseBlock,Matrix.mul_apply,Matrix.transpose_apply,
    evenTimes,oddTimes,tailTimes,separatedNoiseTimes,terminalNoiseTimes,U,
    Fin.sum_univ_succ]

theorem full_energy_retains_tail : (U * Uᵀ) 0 0 = 140 ∧
    (spatialNoiseBlock U evenTimes + spatialNoiseBlock U oddTimes + spatialNoiseBlock U tailTimes) 0 0 = 140 := by
  constructor
  · norm_num [U,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  · simp only [Matrix.add_apply,nondivisible_energies.1,
      nondivisible_energies.2.1,nondivisible_energies.2.2]
    norm_num

/-- If b > T there are no full paired blocks; all three observations remain. -/
theorem block_longer_than_window : 3 / (2 * 5) = (0 : ℕ) ∧
    terminalNoiseTimes (by decide : 2 * 0 * 5 ≤ 3) (2 : Fin 3) = 2 := by
  norm_num [terminalNoiseTimes]

theorem noninteger_height_ceil : noiseLogOrder (9 / 8) = 9 ∧ noiseLogOrder (17 / 16) = 9 := by
  norm_num [noiseLogOrder]
  exact (Nat.ceil_eq_iff (by decide : (9 : ℕ) ≠ 0)).mpr (by norm_num)

theorem positive_mean_gate : (Real.exp (noiseLogLaplace 8) - 1) * 2 ≤ 8 :=
  noise_log_mean_gate (by norm_num) (by norm_num) (by norm_num)

theorem minimum_laplace_radius : 0 < noiseLogLaplace 2 ∧
    1 ≤ noiseMomentRadius 2 (noiseLogLaplace 2) :=
  ⟨noiseLogLaplace_pos le_rfl,noise_log_radius_one_le le_rfl⟩

theorem unbounded_dimensions : Tendsto (fun n : ℕ => n + 2) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

/-- This checks the chosen schedules, not a complete stochastic model instance. -/
theorem scheduled_failure_vanishes (S : FactorSourceParameters) :
    Tendsto (fun n : ℕ => noiseLogFailure S (n + 2)) atTop (𝓝 0) :=
  noiseLogFailure_tendsto S unbounded_dimensions

theorem scheduled_radius_negligible :
    Tendsto (fun n : ℕ => noiseLogRadius (n + 2) / noiseLogHeight (n + 2)) atTop (𝓝 0) :=
  noiseLogRadius_height_tendsto unbounded_dimensions

end
end NoiseSelectionExample

#print axioms NoiseSelectionExample.nondivisible_energies
#print axioms NoiseSelectionExample.full_energy_retains_tail
#print axioms NoiseSelectionExample.block_longer_than_window
#print axioms NoiseSelectionExample.noninteger_height_ceil
#print axioms NoiseSelectionExample.positive_mean_gate
#print axioms NoiseSelectionExample.minimum_laplace_radius
#print axioms NoiseSelectionExample.unbounded_dimensions
#print axioms NoiseSelectionExample.scheduled_failure_vanishes
#print axioms NoiseSelectionExample.scheduled_radius_negligible
