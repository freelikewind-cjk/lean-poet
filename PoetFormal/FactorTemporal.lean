import PoetFormal.FactorFluctuation
import PoetFormal.MixingProcess

/-! # Temporal covariance contribution in the PCA factor recovery identity

The deterministic endpoint is followed by a derivation from strict
stationarity, anchored alpha mixing and uniform L4 bounds. The remaining
source-model step is to derive those L4 bounds from the exponential tails.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

def meanResidualGram (μ : Measure Ω) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (s t : Fin T) : ℝ := (∫ ω, ∑ i, U ω i s * U ω i t ∂μ) / (p : ℝ)

theorem residual_gram_split (μ : Measure Ω) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (s t : Fin T) (ω : Ω) :
    (∑ i, U ω i s * U ω i t) / (p : ℝ) =
      meanResidualGram μ U s t + residualZeta μ U s t ω := by
  unfold meanResidualGram residualZeta residualGramFluctuation
  ring

/-- The column l1 bound is the population covariance summability conclusion
to be supplied by mixing theory. It is not an estimator-error assumption. -/
theorem pca_temporal_column_bound (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (g : Fin T → ℝ) {L : ℝ} (_hL : 0 ≤ L)
    (hg : ∑ s, |g s| ≤ L) :
    ‖pcaWeightedColumn Y hK g‖ ≤ Real.sqrt ((K : ℝ) * L ^ 2 / (T : ℝ)) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hsq : ∑ s, g s ^ 2 ≤ L ^ 2 := by
    calc
      _ = ∑ s, |g s| ^ 2 := by simp only [sq_abs]
      _ ≤ (∑ s, |g s|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun s _ => abs_nonneg _)
      _ ≤ L ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => abs_nonneg _) hg 2
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (K : ℝ) * ((∑ s, g s ^ 2) / (T : ℝ)) := pcaWeightedColumn_norm_sq_le Y hK hT g
    _ ≤ (K : ℝ) * (L ^ 2 / (T : ℝ)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsq ht.le) (Nat.cast_nonneg K)
    _ = _ := by ring

/-- A finite observation window of a two-sided coordinate process. -/
def processWindow (X : Fin p → ℤ → Ω → ℝ) (T : ℕ) : Ω → Matrix (Fin p) (Fin T) ℝ :=
  fun ω i t => X i (t : ℤ) ω

/-- Coordinatewise covariance decay passes through the population Gram
average without a factor depending on the number of coordinates. -/
theorem meanResidualGram_le_envelope (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin p → ℤ → Ω → ℝ) (hp : 0 < p)
    (hstat : ∀ i, Mixing.IsStrictlyStationary (X i) μ)
    (hmeas : ∀ i s, Measurable (X i s))
    (hzero : ∀ i s, ∫ ω, X i s ω ∂μ = 0)
    (h4 : ∀ i s, MemLp (X i s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ i s, (eLpNorm (X i s) 4 μ).toReal ≤ D)
    (hmix : ∀ i (n : ℕ), Mixing.alphaMixCoeff μ
      (Mixing.pastSigma (X i) 0) (Mixing.futureSigma (X i) n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) (s t : Fin T) :
    |meanResidualGram μ (processWindow X T) s t| ≤
      Mixing.covarianceEnvelope D c r ((s : ℤ) - (t : ℤ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hint : ∀ i, Integrable (fun ω => X i (s : ℤ) ω * X i (t : ℤ) ω) μ := by
    intro i
    have hs : MemLp (X i (s : ℤ)) 2 μ := (h4 i s).mono_exponent (by norm_num)
    have ht : MemLp (X i (t : ℤ)) 2 μ := (h4 i t).mono_exponent (by norm_num)
    exact hs.integrable_mul ht
  unfold meanResidualGram processWindow
  rw [integral_finsetSum _ (fun i _ => hint i), abs_div, abs_of_pos hp']
  apply (div_le_iff₀ hp').mpr
  calc
    _ ≤ ∑ i : Fin p, |∫ ω, X i (s : ℤ) ω * X i (t : ℤ) ω ∂μ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin p, Mixing.covarianceEnvelope D c r ((s : ℤ) - (t : ℤ)) := by
      apply Finset.sum_le_sum
      intro i _
      exact Mixing.stationary_integral_mul_le (hstat i) (hmeas i) (hzero i)
        (h4 i) hD (hbound i) (hmix i) s t
    _ = _ := by simp [mul_comm]

/-- POET C.5 with an explicit, finite, dimension-free constant, under the
uniform L4 version of the source marginal-tail condition. -/
theorem temporal_covariance_sum_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin p → ℤ → Ω → ℝ) (hp : 0 < p)
    (hstat : ∀ i, Mixing.IsStrictlyStationary (X i) μ)
    (hmeas : ∀ i s, Measurable (X i s))
    (hzero : ∀ i s, ∫ ω, X i s ω ∂μ = 0)
    (h4 : ∀ i s, MemLp (X i s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ i s, (eLpNorm (X i s) 4 μ).toReal ≤ D)
    (hc : 0 < c) (hr : 0 < r)
    (hmix : ∀ i (n : ℕ), Mixing.alphaMixCoeff μ
      (Mixing.pastSigma (X i) 0) (Mixing.futureSigma (X i) n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) (t : Fin T) :
    ∑ s : Fin T, |meanResidualGram μ (processWindow X T) s t| ≤
      ∑' k : ℤ, Mixing.covarianceEnvelope D c r k := by
  calc
    _ ≤ ∑ s : Fin T, Mixing.covarianceEnvelope D c r ((s : ℤ) - (t : ℤ)) := by
      exact Finset.sum_le_sum fun s _ =>
        meanResidualGram_le_envelope μ X hp hstat hmeas hzero h4 hD hbound hmix s t
    _ ≤ _ := Mixing.sum_covarianceEnvelope_le_tsum D hc hr t

/-- C.8(i): the actual PCA temporal contribution is O(T^(-1/2)) with an
explicit constant, derived from primitive process conditions. -/
theorem pca_temporal_bound_of_mixing (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin p → ℤ → Ω → ℝ) (hp : 0 < p)
    (hstat : ∀ i, Mixing.IsStrictlyStationary (X i) μ)
    (hmeas : ∀ i s, Measurable (X i s))
    (hzero : ∀ i s, ∫ ω, X i s ω ∂μ = 0)
    (h4 : ∀ i s, MemLp (X i s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ i s, (eLpNorm (X i s) 4 μ).toReal ≤ D)
    (hc : 0 < c) (hr : 0 < r)
    (hmix : ∀ i (n : ℕ), Mixing.alphaMixCoeff μ
      (Mixing.pastSigma (X i) 0) (Mixing.futureSigma (X i) n) ≤
      Real.exp (-c * (n : ℝ) ^ r))
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (hT : 0 < T) (t : Fin T) :
    ‖pcaWeightedColumn Y hK (fun s => meanResidualGram μ (processWindow X T) s t)‖ ≤
      Real.sqrt ((K : ℝ) * (∑' k : ℤ, Mixing.covarianceEnvelope D c r k) ^ 2 / (T : ℝ)) := by
  exact pca_temporal_column_bound Y hK hT _
    (tsum_nonneg fun k => Mixing.covarianceEnvelope_nonneg D c r k)
    (temporal_covariance_sum_bound μ X hp hstat hmeas hzero h4 hD hbound hc hr hmix t)

/-- Source-level stationarity and mixing are imposed on one joint process,
which may contain both factors and residuals. Coordinate inheritance and the
zero-lag case are proved rather than imposed as additional assumptions. -/
theorem pca_temporal_bound_of_joint_mixing {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (hu : ∀ i, Measurable (u i)) (hp : 0 < p)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hzero : ∀ i s, ∫ ω, u i (Z s ω) ∂μ = 0)
    (h4 : ∀ i s, MemLp (fun ω => u i (Z s ω)) 4 μ)
    {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ i s, (eLpNorm (fun ω => u i (Z s ω)) 4 μ).toReal ≤ D)
    (hc : 0 < c) (hr : 0 < r)
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤
      Real.exp (-c * (n : ℝ) ^ r))
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (hT : 0 < T) (t : Fin T) :
    ‖pcaWeightedColumn Y hK (fun s =>
      meanResidualGram μ (processWindow (fun i s ω => u i (Z s ω)) T) s t)‖ ≤
      Real.sqrt ((K : ℝ) * (∑' k : ℤ, Mixing.covarianceEnvelope D c r k) ^ 2 / (T : ℝ)) := by
  apply pca_temporal_bound_of_mixing μ _ hp
    (fun i => hstat.comp hZ (hu i)) (fun i s => (hu i).comp (hZ s))
    hzero h4 hD hbound hc hr _ Y hK hT t
  intro i
  apply Mixing.mixing_bound_of_positive_lags _ hr
  intro n hn
  exact (Mixing.alpha_process_comp_le Z (hu i) n).trans (hmix n hn)

end
end PoetFormal
