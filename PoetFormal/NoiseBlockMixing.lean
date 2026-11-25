import PoetFormal.NoiseSpatialBlocks
import PoetFormal.StationaryMixingShift

/-! # Source-model spectral bound for separated spatial noise blocks

All blocks are from the same source. The only block hypotheses below describe
their time indices; no independence, spectral rate or estimator error is assumed.
-/
open MeasureTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem spatial_noise_blocks_source_tail (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (hb : 0 < b) (times : Fin N → Fin b → Fin T)
    (htimes : ∀ k, Function.Injective (times k)) (hN : N ≤ T) (cuts : ℕ → ℤ)
    (hPast : ∀ i (j : Fin N), j.val < i → ∀ s, (times j s : ℤ) ≤ cuts i)
    (hFuture : ∀ (j : Fin N) s, cuts j.val + b ≤ (times j s : ℤ))
    {l x : ℝ} (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | ((S.temporal + 1) * max (p : ℝ) T) * x ≤
      ‖∑ j, spatialNoiseBlock (G.residuals ω) (times j)‖} ≤
      (b : ℝ) ^ 4 * S.M / min (p : ℝ) T +
      (((k.factorial : ℝ) / l ^ k) * p *
        Real.exp ((Real.exp l - 1) * (((N : ℝ) * b * S.N) / ((S.temporal + 1) * max (p : ℝ) T))) +
        4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * Real.exp (-S.c * (b : ℝ) ^ S.r)) / x ^ k := by
  let X := fun j ω => spatialNoiseBlock (G.residuals ω) (times j)
  let m₁ := fun i => Mixing.pastSigma G.Z (cuts i)
  let m₂ := fun i => Mixing.futureSigma G.Z (cuts i + b)
  have h₁ i : m₁ i ≤ ‹MeasurableSpace Ω› := iSup_le fun s => iSup_le fun _ => (G.measurable_Z s).comap_le
  have h₂ i : m₂ i ≤ ‹MeasurableSpace Ω› := iSup_le fun s => iSup_le fun _ => (G.measurable_Z s).comap_le
  have hP i j (hj : j.val < i) : Measurable[m₁ i] (X j) := by
    refine @spatialNoiseBlock_measurable Ω (m₁ i) p T b G.residuals (times j) ?_
    intro a s
    change Measurable[m₁ i] (fun ω => G.u a (G.Z (times j s : ℤ) ω))
    apply (G.measurable_u a).comp
    apply measurable_iff_comap_le.mpr
    exact le_iSup₂_of_le (times j s : ℤ) (hPast i j hj s) le_rfl
  have hF j : Measurable[m₂ j.val] (X j) := by
    refine @spatialNoiseBlock_measurable Ω (m₂ j.val) p T b G.residuals (times j) ?_
    intro a s
    change Measurable[m₂ j.val] (fun ω => G.u a (G.Z (times j s : ℤ) ω))
    apply (G.measurable_u a).comp
    apply measurable_iff_comap_le.mpr
    exact le_iSup₂_of_le (times j s : ℤ) (hFuture j s) le_rfl
  have hpos j : ∀ᵐ ω ∂μ, (X j ω).PosSemidef :=
    Filter.Eventually.of_forall fun ω => spatialNoiseBlock_posSemidef _ _
  have hmix i : Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ Real.exp (-S.c * (b : ℝ) ^ S.r) := by
    dsimp only [m₁,m₂]
    rw [G.stationary.alphaMixCoeff_shift G.measurable_Z (cuts i) b]
    exact G.mixing b hb
  have hR : 0 < (S.temporal + 1) * max (p : ℝ) T := by
    have hL : 0 ≤ S.temporal := tsum_nonneg fun z => Mixing.covarianceEnvelope_nonneg _ _ _ z
    exact mul_pos (by linarith) (lt_max_of_lt_left (by exact_mod_cast G.hp))
  have h := positive_matrix_mixing_tail_with_cutoff X m₁ m₂ h₁ h₂ hP hF
    (fun j => G.spatial_noise_block_integrable (times j)) hpos hR (G.spatial_noise_blocks_mean_norm times)
    (Real.exp_pos _).le hmix hl hx hk
  exact h.trans (add_le_add (G.spatial_noise_blocks_cutoff_tail times htimes hN) le_rfl)

end FixedFactorSource
end
end PoetFormal
