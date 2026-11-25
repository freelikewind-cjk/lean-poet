import PoetFormal.FactorRecoveryProbability

/-! # Source tails and mixing to actual factor mean error

The temporal constant and factor-vector moments are derived from the source
conditions. The only unclosed stochastic event displayed on the right is
the selected sample spectrum. K is still fixed and PCA measurability and
factor-count selection remain separate obligations.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

theorem pca_factor_mean_error_of_source {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (hu : ∀ i, Measurable (u i))
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Ω → Matrix (Fin T) (Fin K) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hzero : ∀ i s, ∫ ω, u i (Z s ω) ∂μ = 0)
    {bu ru cm rm bf rf d C a b M MW : ℝ}
    (hbu : 0 < bu) (hru : 0 < ru) (hcm : 0 < cm) (hrm : 0 < rm)
    (hbf : 0 < bf) (hrf : 0 < rf)
    (hd : 0 < d) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (htailU : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bu) ^ ru)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤
      Real.exp (-cm * (n : ℝ) ^ rm))
    (hF : ∀ t, Measurable (factorRows F t))
    (htailF : ∀ t k (x : ℝ), 0 < x → μ {ω | x < |factorRows F t ω k|} ≤
      ENNReal.ofReal (Real.exp (-(x / bf) ^ rf)))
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
    let U := processWindow (fun i s ω => u i (Z s ω)) T
    let L := sourceTemporalConstant bu ru cm rm
    let MF := (K : ℝ) ^ 2 * tailFourthBudget (bf ^ rf)⁻¹ rf
    μ.real {ω | 4 / d ^ 2 * ((K : ℝ) * L ^ 2 / T + (K : ℝ) * C / p +
      2 * ((K : ℝ) * (a * b) / p)) < pcaFactorMeanError B (F ω) (U ω) hK} ≤
      μ.real {ω | ∃ k, pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k < d * (p : ℝ)} +
      M / C ^ 2 + 2 * (MF / a ^ 2 + MW / b ^ 2) := by
  dsimp only
  apply pca_factor_mean_error_moment_tail μ B F _ hp hT hK hd hC ha hb
  · intro ω
    exact pca_temporal_mean_square_of_source μ Z u hu hp hstat hZ hzero
      hbu hru hcm hrm htailU hmix _ hK hT
  · exact hiz
  · exact hmz
  · intro t
    exact (factor_fourth_moment_of_source μ (factorRows F t) (hF t) hbf hrf (htailF t)).1
  · intro t
    exact (factor_fourth_moment_of_source μ (factorRows F t) (hF t) hbf hrf (htailF t)).2
  · exact hiW
  · exact hmW

end
end PoetFormal
