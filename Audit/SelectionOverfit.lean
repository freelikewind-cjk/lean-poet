import PoetFormal.SelectionOverfitReduction

open PoetFormal
open scoped Matrix
namespace SelectionOverfitExample
noncomputable section

theorem zero_noise_scale {p T : ℕ} :
    noiseSelectionScale (0 : Matrix (Fin p) (Fin T) ℝ) = 0 := by
  simp [noiseSelectionScale, timeGram]

/-- A nonzero rank-one signal has no second eigenvalue in the absence of noise. -/
theorem noiseless_rank_one :
    timeEigenvalues ((!![2; 3] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![1; 4] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ) 1 = 0 := by
  have h := first_overfit_eigenvalue_le_noise
    (!![2; 3] : Matrix (Fin 2) (Fin 1) ℝ)
    (!![1; 4] : Matrix (Fin 2) (Fin 1) ℝ)
    (0 : Matrix (Fin 2) (Fin 2) ℝ) (by decide)
  simp only [add_zero, timeGram, Matrix.transpose_zero, Matrix.zero_mul, smul_zero,
    map_zero, norm_zero] at h
  apply le_antisymm h
  exact pcaEigenvalues_nonneg _ (by decide : 2 ≤ 2) (by decide) 1

/-- With no signal, every PCA loss improvement is bounded by the same noise scale. -/
theorem no_signal_gain (U : Matrix (Fin 3) (Fin 4) ℝ) :
    pcaResidualLoss U (by decide : 0 ≤ 4) - pcaResidualLoss U (by decide : 2 ≤ 4) ≤
      2 * noiseSelectionScale U := by
  simpa [noiseSelectionScale] using pcaResidualLoss_overfit_gain_le_noise
    (0 : Matrix (Fin 3) (Fin 0) ℝ) (0 : Matrix (Fin 4) (Fin 0) ℝ) U
    (by decide) (by decide : 0 ≤ 2) (by decide)

/-- The positive floor is a real condition: zero data cannot satisfy it. -/
theorem zero_data_excludes_floor {p T M : ℕ} (hM : M ≤ T) {v : ℝ} (hv : 0 < v) :
    ¬ v ≤ pcaResidualLoss (0 : Matrix (Fin p) (Fin T) ℝ) hM := by
  have hz : pcaResidual (0 : Matrix (Fin p) (Fin T) ℝ) hM = 0 := by
    simp [pcaResidual, pcaLoadings]
  simpa [pcaResidualLoss, hz, matrixFrobenius_sq, matrixEntrySquareSum] using not_le.mpr hv

end
end SelectionOverfitExample

#print axioms PoetFormal.euclidean_matrix_mul
#print axioms PoetFormal.normalizedObservationMap_gram
#print axioms PoetFormal.normalizedObservationMap_norm_sq
#print axioms PoetFormal.first_overfit_eigenvalue_le_noise
#print axioms PoetFormal.trailing_eigenvalue_le_noise
#print axioms PoetFormal.pcaResidualLoss_gap_le_of_trailing_bound
#print axioms PoetFormal.pcaResidualLoss_overfit_gain_le_noise
#print axioms PoetFormal.noiseSelectionScale_nonneg
#print axioms PoetFormal.pcaSelectedCount_le_of_noise
#print axioms PoetFormal.pcaSelectedCount_overfit_tail
#print axioms SelectionOverfitExample.zero_noise_scale
#print axioms SelectionOverfitExample.noiseless_rank_one
#print axioms SelectionOverfitExample.no_signal_gain
#print axioms SelectionOverfitExample.zero_data_excludes_floor
