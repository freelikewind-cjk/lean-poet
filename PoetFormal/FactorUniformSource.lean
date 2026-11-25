import PoetFormal.FactorUniformRecovery


/-! # Fixed-K uniform factor error with the spectral failure discharged

Both the sampling spectrum and the factor recovery use the same joint process
and actual PCA estimator. The result is a finite outer-probability bound;
measurable PCA selection, random K and asymptotic packaging
remain obligations for the full paper theorem.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {p T K : ℕ}

theorem pca_factor_uniform_error_closed_source
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (B : Matrix (Fin p) (Fin K) ℝ) (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hp : 0 < p) (hT : 0 < T) (hKp : K ≤ p) (hKT : K ≤ T)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hf : ∀ k, Measurable (f k)) (hu : ∀ i, Measurable (u i))
    (hzero : ∀ i s, ∫ ω, u i (Z s ω) ∂μ = 0)
    {C N bf rf bu ru c r d Q a b M MW : ℝ}
    (hC : 0 ≤ C) (hB : ∀ i k, |B i k| ≤ C)
    (hbf : 0 < bf) (hrf : 0 < rf) (hbu : 0 < bu) (hru : 0 < ru)
    (hc : 0 < c) (hr : 0 < r) (hd : 0 < d) (hQ : 0 < Q) (ha : 0 < a) (hb : 0 < b)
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
    (hlarge : N ≤ 2 * d * (p : ℝ))
    (hiz : ∀ s t, Integrable (fun ω =>
      (residualGramFluctuation μ (processWindow (fun i s ω => u i (Z s ω)) T) s t ω /
        Real.sqrt p) ^ 4) μ)
    (hmz : ∀ s t, ∫ ω,
      (residualGramFluctuation μ (processWindow (fun i s ω => u i (Z s ω)) T) s t ω /
        Real.sqrt p) ^ 4 ∂μ ≤ M)
    (hiW : ∀ t, Integrable (fun ω =>
      ‖normalizedLoadingNoise B (processWindow (fun i s ω => u i (Z s ω)) T) t ω‖ ^ 4) μ)
    (hmW : ∀ t, ∫ ω,
      ‖normalizedLoadingNoise B (processWindow (fun i s ω => u i (Z s ω)) T) t ω‖ ^ 4 ∂μ ≤ MW) :
    let F : Ω → Matrix (Fin T) (Fin K) ℝ := fun ω => Matrix.of fun t k => f k (Z (t : ℤ) ω)
    let U := processWindow (fun i s ω => u i (Z s ω)) T
    let L := sourceTemporalConstant bu ru c r
    let MF := (K : ℝ) ^ 2 * tailFourthBudget (bf ^ rf)⁻¹ rf
    let Lobs := observationSamplingBudget K C
      (productSamplingConstant bf rf bf rf c r) (productSamplingConstant bf rf bu ru c r)
      (productSamplingConstant bu ru bf rf c r) (productSamplingConstant bu ru bu ru c r)
    let G := Real.sqrt ((K : ℝ) * L ^ 2 / (T : ℝ))
    let Rz := Real.sqrt ((K : ℝ) * (Q * Real.sqrt T / (p : ℝ)))
    let Rx := Real.sqrt ((K : ℝ) * (a * b * Real.sqrt T) / (p : ℝ))
    μ.real {ω | ∃ t, (1 / d) * (G + Rz + Rx + Rx) <
      ‖pcaFactorErrorRow B (F ω) (U ω) hKT t‖} ≤
      Lobs / ((T : ℝ) * d ^ 2) + M / Q ^ 2 + 2 * (MF / a ^ 2 + MW / b ^ 2) := by
  let F : Ω → Matrix (Fin T) (Fin K) ℝ := fun ω => Matrix.of fun t k => f k (Z (t : ℤ) ω)
  let U := processWindow (fun i s ω => u i (Z s ω)) T
  let Y : Ω → Matrix (Fin p) (Fin T) ℝ := fun ω => B * (F ω)ᵀ + U ω
  have hF t : Measurable (factorRows F t) :=
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp
      (Measurable.of_eval fun k => (hf k).comp (hZ (t : ℤ)))
  have htF t k (x : ℝ) (hx : 0 < x) :
      μ {ω | x < |factorRows F t ω k|} ≤ ENNReal.ofReal (Real.exp (-(x / bf) ^ rf)) :=
    htf k (t : ℤ) x hx
  have hg t ω := pca_temporal_bound_of_source μ Z u hu hp hstat hZ hzero
    hbu hru hc hr htu hmix (Y ω) hKT hT t
  have hz := pca_residual_fluctuation_tail μ Y U hp hT hKT hQ hiz hmz
  have hx := pca_factor_cross_tails_of_source μ Y U B (factorRows F) hT hp hKT hF
    hbf hrf ha hb htF hiW hmW
  have hrec := pca_factor_uniform_error_outer_tail μ B F U hp hT hKT hd hg hz hx.1 hx.2
  have hspec := observed_pca_bad_spectrum_tail_of_source μ Z B f u hp hT hKp hKT
    hstat hZ hf hu hC hB hbf hrf hbu hru hc hr hd htf htu hmix hfactor hcross hstrong hN hnoise hlarge
  dsimp only at hspec hrec ⊢
  have he ω := factorObservation_window (T := T) Z B f u ω
  simp only [he] at hspec
  have h := hrec.trans (add_le_add (add_le_add (add_le_add hspec le_rfl) le_rfl) le_rfl)
  convert h using 1 <;> ring

end
end PoetFormal