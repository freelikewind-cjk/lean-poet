import PoetFormal.FactorRecoveryClosed

/-! # Uniform-in-time factor recovery from the four C.8 contributions

The union is over the three already-uniform contribution events, so combining
them introduces no extra factor T into their probability bounds.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

theorem norm_add_four_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

theorem pca_factor_error_norm_components (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T) (ω : Ω) {d : ℝ} (hd : 0 < d)
    (heig : ∀ k, d * (p : ℝ) ≤ pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k)
    (t : Fin T) :
    let Y := B * (F ω)ᵀ + U ω
    ‖pcaFactorErrorRow B (F ω) (U ω) hK t‖ ≤ (1 / d) *
      (‖pcaWeightedColumn Y hK (fun s => meanResidualGram μ U s t)‖ +
       ‖pcaWeightedColumn Y hK (fun s => residualZeta μ U s t ω)‖ +
       ‖pcaWeightedColumn Y hK (fun s => factorEta B (factorRows F) U s t ω)‖ +
       ‖pcaWeightedColumn Y hK (fun s => factorXi B (factorRows F) U s t ω)‖) := by
  have hs := pca_factor_error_norm_sq_le μ B F U hp hT hK ω hd heig t
  have hn : ‖pcaFactorErrorRow B (F ω) (U ω) hK t‖ ≤
      (1 / d) * ‖pcaSourceSum μ B F U hK t ω‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow] using hs
  apply hn.trans (mul_le_mul_of_nonneg_left _ (by positivity))
  exact norm_add_four_le _ _ _ _

/-- Uniform error assembly, with outer measures and no measurability
assumption on the selected PCA eigenbasis. -/
theorem four_uniform_contribution_outer_tail {ι : Type*}
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : Set Ω)
    (error g z e x : ι → Ω → ℝ) {scale a b c d qz qe qx : ℝ}
    (hscale : 0 ≤ scale) (hg : ∀ t ω, g t ω ≤ a)
    (herror : ∀ t ω, ω ∉ bad → error t ω ≤ scale * (g t ω + z t ω + e t ω + x t ω))
    (hz : μ.real {ω | ∃ t, b < z t ω} ≤ qz)
    (he : μ.real {ω | ∃ t, c < e t ω} ≤ qe)
    (hx : μ.real {ω | ∃ t, d < x t ω} ≤ qx) :
    μ.real {ω | ∃ t, scale * (a + b + c + d) < error t ω} ≤
      μ.real bad + qz + qe + qx := by
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    ((bad ∪ {ω | ∃ t, b < z t ω}) ∪ {ω | ∃ t, c < e t ω}) ∪ {ω | ∃ t, d < x t ω}) ?_) ?_
  · rintro ω ⟨t, ht⟩
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hbad
    have hz' : z t ω ≤ b := le_of_not_gt (fun h => hbad.1.1.2 ⟨t, h⟩)
    have he' : e t ω ≤ c := le_of_not_gt (fun h => hbad.1.2 ⟨t, h⟩)
    have hx' : x t ω ≤ d := le_of_not_gt (fun h => hbad.2 ⟨t, h⟩)
    have hsum := add_le_add (add_le_add (add_le_add (hg t ω) hz') he') hx'
    exact (not_lt_of_ge ((herror t ω hbad.1.1.1).trans
      (mul_le_mul_of_nonneg_left hsum hscale))) ht
  · calc
      _ ≤ μ.real ((bad ∪ {ω | ∃ t, b < z t ω}) ∪ {ω | ∃ t, c < e t ω}) +
          μ.real {ω | ∃ t, d < x t ω} := measureReal_union_le _ _
      _ ≤ (μ.real (bad ∪ {ω | ∃ t, b < z t ω}) + μ.real {ω | ∃ t, c < e t ω}) +
          μ.real {ω | ∃ t, d < x t ω} := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ ((μ.real bad + μ.real {ω | ∃ t, b < z t ω}) + μ.real {ω | ∃ t, c < e t ω}) +
          μ.real {ω | ∃ t, d < x t ω} := add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hz) he) hx

theorem pca_factor_uniform_error_outer_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Ω → Matrix (Fin T) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T)
    {d G Z E X qz qe qx : ℝ} (hd : 0 < d)
    (hg : ∀ t ω, ‖pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK
      (fun s => meanResidualGram μ U s t)‖ ≤ G)
    (hz : μ.real {ω | ∃ t, Z < ‖pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK
      (fun s => residualZeta μ U s t ω)‖} ≤ qz)
    (he : μ.real {ω | ∃ t, E < ‖pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK
      (fun s => factorEta B (factorRows F) U s t ω)‖} ≤ qe)
    (hx : μ.real {ω | ∃ t, X < ‖pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK
      (fun s => factorXi B (factorRows F) U s t ω)‖} ≤ qx) :
    μ.real {ω | ∃ t, (1 / d) * (G + Z + E + X) < ‖pcaFactorErrorRow B (F ω) (U ω) hK t‖} ≤
      μ.real {ω | ∃ k, pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k < d * (p : ℝ)} +
      qz + qe + qx := by
  apply four_uniform_contribution_outer_tail μ _ _ _ _ _ _ (by positivity) hg ?_ hz he hx
  intro t ω hgood
  apply pca_factor_error_norm_components μ B F U hp hT hK ω hd ?_ t
  intro k
  exact le_of_not_gt (fun hk => hgood ⟨k, hk⟩)

end
end PoetFormal
