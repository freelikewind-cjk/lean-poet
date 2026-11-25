import PoetFormal.Consistency

open PoetFormal

#print axioms inclusive_threshold_opNorm_bound
#print axioms inclusive_threshold_exact_opNorm_bound
#print axioms deviation_radius_le_sqrt
#print axioms sampleCovariance_log_event
#print axioms source_covariance_log_tail
#print axioms gaussian_source_covariance_log_tail
#print axioms gaussian_source_covariance_isBigO
#print axioms gaussian_source_covariance_consistent
#print axioms gaussian_source_inverse_eventually
#print axioms gaussian_source_inverse_isBigO_and_consistent

-- Source equality convention: both signs are retained, as is exact zero.
example : inclusiveHardThreshold 2 2 = 2 := by norm_num [inclusiveHardThreshold]
example : inclusiveHardThreshold 2 (-2) = -2 := by norm_num [inclusiveHardThreshold]
example : inclusiveHardThreshold 0 0 = 0 := by norm_num [inclusiveHardThreshold]

-- A single observation really is demeaned before thresholding.
example {Ω : Type*} {p : ℕ} (X : Fin 1 → Ω → Fin p → ℝ) (ω : Ω) (l : ℝ) :
    sourceThresholdCovariance X l ω = 0 := by
  ext i j
  simp [sourceThresholdCovariance, thresholdMatrix, inclusiveHardThreshold,
    sampleCovariance, sampleMean]
