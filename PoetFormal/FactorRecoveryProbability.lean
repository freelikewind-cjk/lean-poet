import PoetFormal.FactorRecoveryBounds

/-! # Outer probability of actual PCA factor error

This assembles the four source contributions, retaining the probability of
the bad sample spectrum explicitly. It does not assume that spectrum is
good almost surely, or claim the full unknown-factor theorem.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

/-- Subadditivity needs no measurability of a classically selected PCA basis. -/
theorem four_contribution_outer_tail (μ : Measure Ω) [IsFiniteMeasure μ]
    (bad : Set Ω) (error g z e x : Ω → ℝ) {scale a b c d qz qe qx : ℝ}
    (hscale : 0 ≤ scale) (hg : ∀ ω, g ω ≤ a)
    (herror : ∀ ω, ω ∉ bad → error ω ≤ scale * (g ω + z ω + e ω + x ω))
    (hz : μ.real {ω | b < z ω} ≤ qz)
    (he : μ.real {ω | c < e ω} ≤ qe)
    (hx : μ.real {ω | d < x ω} ≤ qx) :
    μ.real {ω | scale * (a + b + c + d) < error ω} ≤ μ.real bad + qz + qe + qx := by
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    ((bad ∪ {ω | b < z ω}) ∪ {ω | c < e ω}) ∪ {ω | d < x ω}) ?_) ?_
  · intro ω hω
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hbad
    have hz' := le_of_not_gt hbad.1.1.2
    have he' := le_of_not_gt hbad.1.2
    have hx' := le_of_not_gt hbad.2
    have hsum := add_le_add (add_le_add (add_le_add (hg ω) hz') he') hx'
    exact (not_lt_of_ge ((herror ω hbad.1.1.1).trans
      (mul_le_mul_of_nonneg_left hsum hscale))) hω
  · calc
      _ ≤ μ.real ((bad ∪ {ω | b < z ω}) ∪ {ω | c < e ω}) +
          μ.real {ω | d < x ω} := measureReal_union_le _ _
      _ ≤ (μ.real (bad ∪ {ω | b < z ω}) + μ.real {ω | c < e ω}) +
          μ.real {ω | d < x ω} := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ ((μ.real bad + μ.real {ω | b < z ω}) + μ.real {ω | c < e ω}) +
          μ.real {ω | d < x ω} := add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hz) he) hx

/-- Actual mean factor error, with every unproved spectral failure retained. -/
theorem pca_factor_mean_error_outer_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Ω → Matrix (Fin T) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T)
    {d G Z E X qz qe qx : ℝ} (hd : 0 < d)
    (hg : ∀ ω, pcaMeanSquare (B * (F ω)ᵀ + U ω) hK
      (fun s t => meanResidualGram μ U s t) ≤ G)
    (hz : μ.real {ω | Z < pcaMeanSquare (B * (F ω)ᵀ + U ω) hK
      (fun s t => residualZeta μ U s t ω)} ≤ qz)
    (he : μ.real {ω | E < pcaMeanSquare (B * (F ω)ᵀ + U ω) hK
      (fun s t => factorEta B (factorRows F) U s t ω)} ≤ qe)
    (hx : μ.real {ω | X < pcaMeanSquare (B * (F ω)ᵀ + U ω) hK
      (fun s t => factorXi B (factorRows F) U s t ω)} ≤ qx) :
    μ.real {ω | 4 / d ^ 2 * (G + Z + E + X) < pcaFactorMeanError B (F ω) (U ω) hK} ≤
      μ.real {ω | ∃ k, pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k < d * (p : ℝ)} +
      qz + qe + qx := by
  apply four_contribution_outer_tail μ _ _ _ _ _ _ (by positivity) hg ?_ hz he hx
  intro ω hgood
  apply pca_factor_mean_error_components μ B F U hp hT hK ω hd
  intro k
  exact le_of_not_gt (fun hk => hgood ⟨k, hk⟩)

/-- C.7's primitive moment bounds now control the actual factor mean error.
The deterministic time-term input is discharged by
`pca_temporal_mean_square_of_source`; sample spectral failure remains open. -/
theorem pca_factor_mean_error_moment_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Ω → Matrix (Fin T) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T)
    {d G M MF MW C a b : ℝ} (hd : 0 < d) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hg : ∀ ω, pcaMeanSquare (B * (F ω)ᵀ + U ω) hK
      (fun s t => meanResidualGram μ U s t) ≤ G)
    (hiz : ∀ s t, Integrable
      (fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4) μ)
    (hmz : ∀ s t, ∫ ω, (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 ∂μ ≤ M)
    (hiF : ∀ t, Integrable (fun ω => ‖factorRows F t ω‖ ^ 4) μ)
    (hmF : ∀ t, ∫ ω, ‖factorRows F t ω‖ ^ 4 ∂μ ≤ MF)
    (hiW : ∀ t, Integrable (fun ω => ‖normalizedLoadingNoise B U t ω‖ ^ 4) μ)
    (hmW : ∀ t, ∫ ω, ‖normalizedLoadingNoise B U t ω‖ ^ 4 ∂μ ≤ MW) :
    μ.real {ω | 4 / d ^ 2 * (G + (K : ℝ) * C / p + 2 * ((K : ℝ) * (a * b) / p)) <
      pcaFactorMeanError B (F ω) (U ω) hK} ≤
      μ.real {ω | ∃ k, pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k < d * (p : ℝ)} +
      M / C ^ 2 + 2 * (MF / a ^ 2 + MW / b ^ 2) := by
  let Y : Ω → Matrix (Fin p) (Fin T) ℝ := fun ω => B * (F ω)ᵀ + U ω
  have hz := pca_residual_mean_square_tail μ Y U hp hT hK hC hiz hmz
  have he : μ.real {ω | (K : ℝ) * (a * b) / p <
      pcaMeanSquare (Y ω) hK (fun s t => factorEta B (factorRows F) U s t ω)} ≤
      MF / a ^ 2 + MW / b ^ 2 := by
    simpa only [loading_noise_inner hp, factorEta] using
      pca_cross_eta_mean_square_tail μ Y (factorRows F) (normalizedLoadingNoise B U)
        hT hp hK ha hb hiF hiW hmF hmW
  have hx : μ.real {ω | (K : ℝ) * (a * b) / p <
      pcaMeanSquare (Y ω) hK (fun s t => factorXi B (factorRows F) U s t ω)} ≤
      MF / a ^ 2 + MW / b ^ 2 := by
    simpa only [loading_noise_inner hp, factorXi] using
      pca_cross_xi_mean_square_tail μ Y (factorRows F) (normalizedLoadingNoise B U)
        hT hp hK ha hb hiF hiW hmF hmW
  have h := pca_factor_mean_error_outer_tail μ B F U hp hT hK hd hg hz he hx
  have hs : G + (K : ℝ) * C / p + (K : ℝ) * (a * b) / p + (K : ℝ) * (a * b) / p =
      G + (K : ℝ) * C / p + 2 * ((K : ℝ) * (a * b) / p) := by ring
  rw [hs] at h
  convert h using 1
  ring

end
end PoetFormal
