import PoetFormal.FactorRecoveryRates

/-! # Primitive source data for a fixed-K triangular array

This record contains the source conditions used by factor recovery, not an
assumed recovery rate or a sample spectral event. Constants are shared by all
array rows. It does not yet encode random factor-number selection or every
assumption needed for residual thresholding and the full POET theorem.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

structure FactorSourceParameters where
  C : ℝ
  N : ℝ
  bf : ℝ
  rf : ℝ
  bu : ℝ
  ru : ℝ
  c : ℝ
  r : ℝ
  d : ℝ
  M : ℝ
  MW : ℝ
  hC : 0 ≤ C
  hN : 0 ≤ N
  hbf : 0 < bf
  hrf : 0 < rf
  hbu : 0 < bu
  hru : 0 < ru
  hc : 0 < c
  hr : 0 < r
  hd : 0 < d

namespace FactorSourceParameters
def temporal (S : FactorSourceParameters) : ℝ := sourceTemporalConstant S.bu S.ru S.c S.r
def factorFourth (S : FactorSourceParameters) (K : ℕ) : ℝ :=
  (K : ℝ) ^ 2 * tailFourthBudget (S.bf ^ S.rf)⁻¹ S.rf
def observation (S : FactorSourceParameters) (K : ℕ) : ℝ := observationSamplingBudget K S.C
  (productSamplingConstant S.bf S.rf S.bf S.rf S.c S.r)
  (productSamplingConstant S.bf S.rf S.bu S.ru S.c S.r)
  (productSamplingConstant S.bu S.ru S.bf S.rf S.c S.r)
  (productSamplingConstant S.bu S.ru S.bu S.ru S.c S.r)
def momentFailure (S : FactorSourceParameters) (K : ℕ) : ℝ := S.M + 2 * S.factorFourth K + 2 * S.MW
def spectralFailure (S : FactorSourceParameters) (K T : ℕ) : ℝ := S.observation K / ((T : ℝ) * S.d ^ 2)
def meanRadius (S : FactorSourceParameters) (p T K : ℕ) (s : ℝ) : ℝ :=
  4 / S.d ^ 2 * ((K : ℝ) * S.temporal ^ 2 / T + (K : ℝ) * s / p + 2 * ((K : ℝ) * (s * s) / p))
def uniformRadius (S : FactorSourceParameters) (p T K : ℕ) (s : ℝ) : ℝ :=
  (1 / S.d) * (Real.sqrt ((K : ℝ) * S.temporal ^ 2 / T) +
    Real.sqrt ((K : ℝ) * (s * Real.sqrt T / (p : ℝ))) +
    Real.sqrt ((K : ℝ) * (s * s * Real.sqrt T) / (p : ℝ)) +
    Real.sqrt ((K : ℝ) * (s * s * Real.sqrt T) / (p : ℝ)))
end FactorSourceParameters

structure FixedFactorSource (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (p T K : ℕ) (S : FactorSourceParameters) where
  Z : ℤ → Ω → E
  B : Matrix (Fin p) (Fin K) ℝ
  f : Fin K → E → ℝ
  u : Fin p → E → ℝ
  hp : 0 < p
  hT : 0 < T
  hKp : K ≤ p
  hKT : K ≤ T
  stationary : Mixing.IsStrictlyStationary Z μ
  measurable_Z : ∀ t, Measurable (Z t)
  measurable_f : ∀ k, Measurable (f k)
  measurable_u : ∀ i, Measurable (u i)
  mean_u : ∀ i t, ∫ ω, u i (Z t ω) ∂μ = 0
  loading_bound : ∀ i k, |B i k| ≤ S.C
  factor_tail : ∀ k t (x : ℝ), 0 < x → μ {ω | x < |f k (Z t ω)|} ≤
    ENNReal.ofReal (Real.exp (-(x / S.bf) ^ S.rf))
  residual_tail : ∀ i t (x : ℝ), 0 < x → μ {ω | x < |u i (Z t ω)|} ≤
    ENNReal.ofReal (Real.exp (-(x / S.bu) ^ S.ru))
  mixing : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
    (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-S.c * (n : ℝ) ^ S.r)
  factor_moment : ∀ k l, (∫ ω, f k (Z 0 ω) * f l (Z 0 ω) ∂μ) = if k = l then 1 else 0
  cross_moment : ∀ k j, (∫ ω, f k (Z 0 ω) * u j (Z 0 ω) ∂μ) = 0
  strong_factor : ∀ k : Fin K, (4 * S.d) * (p : ℝ) ≤
    orderedMatrixEigenvalues (Bᵀ * B) (loadingGram_isHermitian B) k
  noise_row_bound : ∀ i, ∑ j, |processPopulationSecondMoment μ Z u i j| ≤ S.N
  integrable_fluctuation : ∀ s t, Integrable (fun ω =>
    (residualGramFluctuation μ (processWindow (fun i t ω => u i (Z t ω)) T) s t ω / Real.sqrt p) ^ 4) μ
  fluctuation_moment : ∀ s t, (∫ ω,
    (residualGramFluctuation μ (processWindow (fun i t ω => u i (Z t ω)) T) s t ω / Real.sqrt p) ^ 4 ∂μ) ≤ S.M
  integrable_loading_noise : ∀ t, Integrable (fun ω =>
    ‖normalizedLoadingNoise B (processWindow (fun i t ω => u i (Z t ω)) T) t ω‖ ^ 4) μ
  loading_noise_moment : ∀ t, (∫ ω,
    ‖normalizedLoadingNoise B (processWindow (fun i t ω => u i (Z t ω)) T) t ω‖ ^ 4 ∂μ) ≤ S.MW

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K : ℕ} {S : FactorSourceParameters}

def factors (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin T) (Fin K) ℝ :=
  Matrix.of fun t k => G.f k (G.Z (t : ℤ) ω)
def residuals (G : FixedFactorSource Ω E μ p T K S) : Ω → Matrix (Fin p) (Fin T) ℝ :=
  processWindow (fun i t ω => G.u i (G.Z t ω)) T
def meanError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : ℝ :=
  pcaFactorMeanError G.B (G.factors ω) (G.residuals ω) G.hKT
def maxError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : ℝ :=
  pcaFactorMaxError G.B (G.factors ω) (G.residuals ω) G.hKT G.hT
def maxCoordinateMeanError (G : FixedFactorSource Ω E μ p T K S) (hK0 : 0 < K) (ω : Ω) : ℝ :=
  pcaFactorMaxCoordinateMeanError G.B (G.factors ω) (G.residuals ω) G.hKT hK0

theorem meanError_nonneg (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : 0 ≤ G.meanError ω := by
  unfold meanError pcaFactorMeanError
  positivity

theorem maxError_nonneg (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : 0 ≤ G.maxError ω :=
  pcaFactorMaxError_nonneg _ _ _ _ _

theorem mean_error_tail [IsProbabilityMeasure μ] (G : FixedFactorSource Ω E μ p T K S)
    (hlarge : S.N ≤ 2 * S.d * (p : ℝ)) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | S.meanRadius p T K s < |G.meanError ω|} ≤ S.spectralFailure K T + S.momentFailure K / s ^ 2 := by
  have h := pca_factor_mean_error_closed_source μ G.Z G.B G.f G.u G.hp G.hT G.hKp G.hKT
    G.stationary G.measurable_Z G.measurable_f G.measurable_u G.mean_u S.hC G.loading_bound
    S.hbf S.hrf S.hbu S.hru S.hc S.hr S.hd hs hs hs G.factor_tail G.residual_tail G.mixing
    G.factor_moment G.cross_moment G.strong_factor S.hN G.noise_row_bound hlarge
    G.integrable_fluctuation G.fluctuation_moment G.integrable_loading_noise G.loading_noise_moment
  have he : {ω | S.meanRadius p T K s < |G.meanError ω|} =
      {ω | S.meanRadius p T K s < G.meanError ω} := by
    ext ω
    change S.meanRadius p T K s < |G.meanError ω| ↔ S.meanRadius p T K s < G.meanError ω
    rw [abs_of_nonneg (G.meanError_nonneg ω)]
  rw [he]
  convert h using 1
  · rfl
  · dsimp [FactorSourceParameters.spectralFailure, FactorSourceParameters.momentFailure,
      FactorSourceParameters.observation, FactorSourceParameters.factorFourth]
    ring

theorem uniform_error_tail [IsProbabilityMeasure μ] (G : FixedFactorSource Ω E μ p T K S)
    (hlarge : S.N ≤ 2 * S.d * (p : ℝ)) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | S.uniformRadius p T K s < |G.maxError ω|} ≤ S.spectralFailure K T + S.momentFailure K / s ^ 2 := by
  have h := pca_factor_uniform_error_closed_source μ G.Z G.B G.f G.u G.hp G.hT G.hKp G.hKT
    G.stationary G.measurable_Z G.measurable_f G.measurable_u G.mean_u S.hC G.loading_bound
    S.hbf S.hrf S.hbu S.hru S.hc S.hr S.hd hs hs hs G.factor_tail G.residual_tail G.mixing
    G.factor_moment G.cross_moment G.strong_factor S.hN G.noise_row_bound hlarge
    G.integrable_fluctuation G.fluctuation_moment G.integrable_loading_noise G.loading_noise_moment
  have he : {ω | S.uniformRadius p T K s < |G.maxError ω|} =
      {ω | ∃ t, S.uniformRadius p T K s < ‖pcaFactorErrorRow G.B (G.factors ω) (G.residuals ω) G.hKT t‖} := by
    ext ω
    change S.uniformRadius p T K s < |G.maxError ω| ↔
      ∃ t, S.uniformRadius p T K s < ‖pcaFactorErrorRow G.B (G.factors ω) (G.residuals ω) G.hKT t‖
    rw [abs_of_nonneg (G.maxError_nonneg ω)]
    exact lt_pcaFactorMaxError_iff G.B (G.factors ω) (G.residuals ω) G.hKT G.hT _
  rw [he]
  convert h using 1
  · rfl
  · dsimp [FactorSourceParameters.spectralFailure, FactorSourceParameters.momentFailure,
      FactorSourceParameters.observation, FactorSourceParameters.factorFourth]
    ring

end FixedFactorSource
end
end PoetFormal
