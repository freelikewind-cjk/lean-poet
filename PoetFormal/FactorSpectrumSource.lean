import PoetFormal.PopulationSpectrum
import PoetFormal.MatrixNorm

/-! # Actual PCA spectral failure under the POET source model

This finite bound discharges the previously explicit population gap and
transfers the spatial bound to the time Gram matrix used by PCA. The factor
number K remains fixed; factor-number selection and its consistency are separate.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {p T K : ℕ}

theorem observed_pca_bad_spectrum_tail_of_source
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (B : Matrix (Fin p) (Fin K) ℝ) (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hp : 0 < p) (hT : 0 < T) (hKp : K ≤ p) (hKT : K ≤ T)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hf : ∀ k, Measurable (f k)) (hu : ∀ i, Measurable (u i))
    {C N bf rf bu ru c r d : ℝ} (hC : 0 ≤ C) (hB : ∀ i k, |B i k| ≤ C)
    (hbf : 0 < bf) (hrf : 0 < rf) (hbu : 0 < bu) (hru : 0 < ru)
    (hc : 0 < c) (hr : 0 < r) (hd : 0 < d)
    (htf : ∀ k s (x : ℝ), 0 < x → μ {ω | x < |f k (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bf) ^ rf)))
    (htu : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bu) ^ ru)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-c * (n : ℝ) ^ r))
    (hfactor : ∀ k l, (∫ ω, f k (Z 0 ω) * f l (Z 0 ω) ∂μ) = if k = l then 1 else 0)
    (hcross : ∀ k j, (∫ ω, f k (Z 0 ω) * u j (Z 0 ω) ∂μ) = 0)
    (hstrong : ∀ k : Fin K, (4 * d) * (p : ℝ) ≤
      orderedMatrixEigenvalues (Bᵀ * B) (loadingGram_isHermitian B) k)
    (hN : 0 ≤ N) (hnoise : ∀ i, ∑ j, |processPopulationSecondMoment μ Z u i j| ≤ N)
    (hlarge : N ≤ 2 * d * (p : ℝ)) :
    let Y := processWindow (fun i s ω => factorObservation B f u i (Z s ω)) T
    μ.real {ω | ∃ k : Fin K, pcaEigenvalues (Y ω) hKT k < d * (p : ℝ)} ≤
      observationSamplingBudget K C
        (productSamplingConstant bf rf bf rf c r) (productSamplingConstant bf rf bu ru c r)
        (productSamplingConstant bu ru bf rf c r) (productSamplingConstant bu ru bu ru c r) /
        ((T : ℝ) * d ^ 2) := by
  have hf2 k : MemLp (fun ω => f k (Z 0 ω)) 2 μ :=
    (memLp_four_of_source_tail ((hf k).comp (hZ 0)) hbf hrf (htf k 0)).1.mono_exponent (by norm_num)
  have hu2 i : MemLp (fun ω => u i (Z 0 ω)) 2 μ :=
    (memLp_four_of_source_tail ((hu i).comp (hZ 0)) hbu hru (htu i 0)).1.mono_exponent (by norm_num)
  have hdec := factor_population_decomposition μ Z B f u
    (fun k l => (hf2 k).integrable_mul (hf2 l))
    (fun k i => (hf2 k).integrable_mul (hu2 i))
    (fun i j => (hu2 i).integrable_mul (hu2 j)) hfactor hcross
  have hR := processPopulationSecondMoment_isHermitian μ Z u
  have hsym i j : processPopulationSecondMoment μ Z u i j = processPopulationSecondMoment μ Z u j i := by
    simp only [processPopulationSecondMoment, Matrix.of_apply, mul_comm]
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (processPopulationSecondMoment μ Z u)‖ ≤ N := by
    simpa only [Matrix.cstar_norm_def] using
      symmetric_opNorm_le_of_row_bound (processPopulationSecondMoment μ Z u) hN hsym hnoise
  have hgap k : 2 * d * (p : ℝ) ≤
      orderedMatrixEigenvalues (processPopulationSecondMoment μ Z (factorObservation B f u))
        (processPopulationSecondMoment_isHermitian μ Z (factorObservation B f u)) (Fin.castLE hKp k) := by
    have h := strong_factor_population_eigenvalue_lower B _ hR hKp hstrong hnorm k
    have hlo : 2 * d * (p : ℝ) ≤ (4 * d) * (p : ℝ) - N := by linarith
    have he : orderedMatrixEigenvalues (processPopulationSecondMoment μ Z (factorObservation B f u))
        (processPopulationSecondMoment_isHermitian μ Z (factorObservation B f u)) =
        orderedMatrixEigenvalues (B * Bᵀ + processPopulationSecondMoment μ Z u)
          ((signalGram_isHermitian B).add hR) := by congr 1
    rw [he]
    exact hlo.trans h
  have htail := observed_spatial_bad_spectrum_tail μ Z B f u hp hT hKp hstat hZ hf hu hC hB
    hbf hrf hbu hru hc hr hd htf htu hmix hgap
  simpa only [spatial_eigenvalue_eq_pcaEigenvalue _ hKp hKT] using htail

end
end PoetFormal
