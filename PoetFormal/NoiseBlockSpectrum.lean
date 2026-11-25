import PoetFormal.NoiseBlockMoments

open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

theorem sum_embedded_nonneg_le {b T : ℕ} (t : Fin b → Fin T) (ht : Function.Injective t)
    (f : Fin T → ℝ) (hf : ∀ i, 0 ≤ f i) : (∑ i, f (t i)) ≤ ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.image t, f i := (Finset.sum_image (fun i _ j _ h => ht h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

theorem noiseBlockMeanGram_symmetric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p T b : ℕ} (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin b → Fin T) (i j : Fin b) :
    noiseBlockMeanGram μ U t i j = noiseBlockMeanGram μ U t j i := by
  simp only [noiseBlockMeanGram, Matrix.of_apply, mul_comm]

theorem noise_block_mean_norm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p T b : ℕ} (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p)
    (t : Fin b → Fin T) (ht : Function.Injective t) {L : ℝ} (hL : 0 ≤ L)
    (hmean : ∀ j, ∑ i, |meanResidualGram μ U i j| ≤ L) :
    ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (noiseBlockMeanGram μ U t)‖ ≤ (p : ℝ) * L := by
  have he (i j : Fin b) : |noiseBlockMeanGram μ U t i j| =
      (p : ℝ) * |meanResidualGram μ U (t i) (t j)| := by
    simp only [noiseBlockMeanGram, Matrix.of_apply, meanResidualGram, abs_div,
      abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    field_simp
  have hr (j : Fin b) : (∑ i, |noiseBlockMeanGram μ U t i j|) ≤ (p : ℝ) * L := by
    simp only [he, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    exact (sum_embedded_nonneg_le t ht _ (fun _ => abs_nonneg _)).trans (hmean (t j))
  have h := symmetric_opNorm_le_of_row_bound (noiseBlockMeanGram μ U t)
    (mul_nonneg (Nat.cast_nonneg p) hL) (noiseBlockMeanGram_symmetric μ U t)
    (fun i => by simpa only [noiseBlockMeanGram_symmetric μ U t i] using hr i)
  simpa only [Matrix.cstar_norm_def] using h

theorem noise_block_norm_le_mean_add_fluctuation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p T b : ℕ} (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p)
    (t : Fin b → Fin T) (ht : Function.Injective t) {L : ℝ} (hL : 0 ≤ L)
    (hmean : ∀ j, ∑ i, |meanResidualGram μ U i j| ≤ L) (ω : Ω) :
    ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ)
      ((noiseBlock (U ω) t)ᵀ * noiseBlock (U ω) t)‖ ≤ (p : ℝ) * L +
        matrixFrobenius ((noiseBlock (U ω) t)ᵀ * noiseBlock (U ω) t - noiseBlockMeanGram μ U t) := by
  let A := (noiseBlock (U ω) t)ᵀ * noiseBlock (U ω) t
  let P := noiseBlockMeanGram μ U t
  have he : A = P + (A - P) := by abel
  calc
    _ = ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) P + Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (A - P)‖ := by
      rw [← map_add, ← he]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) P‖ +
        ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (A - P)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (noise_block_mean_norm_le μ U hp t ht hL hmean)
      (matrix_euclidean_norm_le_sqrt_entries (A - P))

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem noise_blocks_norm_source_tail (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (times : Fin N → Fin b → Fin T) (htimes : ∀ k, Function.Injective (times k))
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k, (p : ℝ) * S.temporal + a <
      ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ)
        ((noiseBlock (G.residuals ω) (times k))ᵀ * noiseBlock (G.residuals ω) (times k))‖} ≤
      (N : ℝ) * b ^ 4 * p ^ 2 * S.M / a ^ 4 := by
  have hmean (j : Fin T) : ∑ i, |meanResidualGram μ G.residuals i j| ≤ S.temporal :=
    temporal_covariance_sum_of_source μ G.Z G.u G.measurable_u G.hp G.stationary G.measurable_Z
      G.mean_u S.hbu S.hru S.hc S.hr G.residual_tail G.mixing j
  have hL : 0 ≤ S.temporal := tsum_nonneg fun k => Mixing.covarianceEnvelope_nonneg _ _ _ k
  apply (measureReal_mono (μ := μ) (s₂ := {ω | ∃ k, a < matrixFrobenius
    ((noiseBlock (G.residuals ω) (times k))ᵀ * noiseBlock (G.residuals ω) (times k) -
      noiseBlockMeanGram μ G.residuals (times k))}) ?_).trans
    (noise_blocks_fluctuation_tail μ G.residuals G.hp times G.integrable_fluctuation ha G.fluctuation_moment)
  rintro ω ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h := noise_block_norm_le_mean_add_fluctuation μ G.residuals G.hp (times k) (htimes k) hL hmean ω
  linarith

end FixedFactorSource
end
end PoetFormal
