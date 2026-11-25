import PoetFormal.FactorMeanSquare

/-! # Source-assumption interfaces for the PCA mean-square contributions

The time term uses the original joint mixing/marginal tails. The cross terms
use factor marginal tails and the primitive loading-noise fourth moment.
The actual residual fluctuation bound is in FactorMeanSquare. No estimator
recovery rate is assumed in these C.7 components.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

/-- C.7(i), with the source conditions and a constant uniform in p and T. -/
theorem pca_temporal_mean_square_of_source {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (hu : ∀ i, Measurable (u i)) (hp : 0 < p)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hzero : ∀ i s, ∫ ω, u i (Z s ω) ∂μ = 0)
    {b r c q : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q)
    (htail : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / b) ^ r)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤
      Real.exp (-c * (n : ℝ) ^ q))
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (hT : 0 < T) :
    pcaMeanSquare Y hK (fun s t => meanResidualGram μ
      (processWindow (fun i s ω => u i (Z s ω)) T) s t) ≤
      (K : ℝ) * sourceTemporalConstant b r c q ^ 2 / (T : ℝ) := by
  apply pca_mean_square_le_of_columns Y hK hT
  intro t
  have h := pca_temporal_bound_of_source μ Z u hu hp hstat hZ hzero
    hb hr hc hq htail hmix Y hK hT t
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [Real.sq_sqrt (show 0 ≤ (K : ℝ) * sourceTemporalConstant b r c q ^ 2 / (T : ℝ)
    by positivity)] using hs

/-- C.7(iii),(iv): source factor tails, actual Bᵀu/sqrt(p), and no
independence between the data, factor, residual or estimated PCA vectors. -/
theorem pca_factor_cross_mean_square_tails_of_source
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T) (hF : ∀ t, Measurable (F t))
    {scale r MW a b : ℝ} (hs : 0 < scale) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ t i (x : ℝ), 0 < x → μ {ω | x < |F t ω i|} ≤
      ENNReal.ofReal (Real.exp (-(x / scale) ^ r)))
    (hiW : ∀ t, Integrable (fun ω => ‖normalizedLoadingNoise B U t ω‖ ^ 4) μ)
    (hmW : ∀ t, ∫ ω, ‖normalizedLoadingNoise B U t ω‖ ^ 4 ∂μ ≤ MW) :
    (μ.real {ω | (K : ℝ) * (a * b) / (p : ℝ) <
      pcaMeanSquare (Y ω) hK (fun s t => factorEta B F U s t ω)} ≤
        ((K : ℝ) ^ 2 * tailFourthBudget (scale ^ r)⁻¹ r) / a ^ 2 + MW / b ^ 2) ∧
    (μ.real {ω | (K : ℝ) * (a * b) / (p : ℝ) <
      pcaMeanSquare (Y ω) hK (fun s t => factorXi B F U s t ω)} ≤
        ((K : ℝ) ^ 2 * tailFourthBudget (scale ^ r)⁻¹ r) / a ^ 2 + MW / b ^ 2) := by
  have hmoment t := factor_fourth_moment_of_source μ (F t) (hF t) hs hr (htail t)
  constructor
  · simpa only [loading_noise_inner hp, factorEta] using
      pca_cross_eta_mean_square_tail μ Y F (normalizedLoadingNoise B U) hT hp hK ha hb
        (fun t => (hmoment t).1) hiW (fun t => (hmoment t).2) hmW
  · simpa only [loading_noise_inner hp, factorXi] using
      pca_cross_xi_mean_square_tail μ Y F (normalizedLoadingNoise B U) hT hp hK ha hb
        (fun t => (hmoment t).1) hiW (fun t => (hmoment t).2) hmW

end
end PoetFormal
