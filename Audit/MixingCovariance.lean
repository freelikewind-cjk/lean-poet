import PoetFormal.MixingCovariance
import PoetFormal.FactorTemporal

#print axioms PoetFormal.Mixing.abs_covariance_le_of_bounded
#print axioms PoetFormal.Mixing.norm_covariance_le_of_bounded_complex
#print axioms PoetFormal.Mixing.abs_covariance_le_davydov
#print axioms PoetFormal.residual_gram_split
#print axioms PoetFormal.pca_temporal_column_bound

-- The temporal contribution vanishes exactly when all population temporal
-- inner products in this column vanish; no asymptotic statement is assumed.
example {p T K : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    PoetFormal.pcaWeightedColumn Y hK (fun _ => 0) = 0 := by
  ext k
  simp [PoetFormal.pcaWeightedColumn]
