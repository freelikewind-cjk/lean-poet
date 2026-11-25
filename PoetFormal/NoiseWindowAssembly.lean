import PoetFormal.SeparatedNoiseBlocks
import PoetFormal.OuterBlockAssembly
import PoetFormal.NoiseLargeDimension

/-! # Exact assembly of the whole observed noise window

Both separated families and every terminal observation are retained.
-/
open MeasureTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

def terminalNoiseTimes {T start : ℕ} (hstart : start ≤ T) (s : Fin (T - start)) : Fin T :=
  ⟨start + s.val, by have hs := s.isLt; omega⟩

theorem terminalNoiseTimes_injective {T start : ℕ} (hstart : start ≤ T) :
    Function.Injective (terminalNoiseTimes hstart) := by
  intro s t h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp only [terminalNoiseTimes] at hh
  omega

theorem paired_matrix_blocks_sum {p : ℕ} (f : ℕ → Matrix (Fin p) (Fin p) ℝ) (b N : ℕ) :
    (∑ t ∈ Finset.range (2 * N * b), f t) =
      (∑ j ∈ Finset.range N, ∑ s ∈ Finset.range b, f (2 * j * b + s)) +
      ∑ j ∈ Finset.range N, ∑ s ∈ Finset.range b, f (2 * j * b + b + s) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.add_apply]
  exact paired_blocks_sum (fun t => f t i j) b N

theorem noiseSelectionScale_eq_spatial {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) :
    noiseSelectionScale U = ‖U * Uᵀ‖ / ((p : ℝ) * T) := by
  rw [noiseSelectionScale_eq_raw]
  have h := spatialNoiseBlock_norm_eq U id
  simp only [spatialNoiseBlock,noiseBlock_id] at h
  rw [h]

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K : ℕ} {S : FactorSourceParameters}

def noiseOuter (G : FixedFactorSource Ω E μ p T K S) (t : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => G.u i (G.Z t ω) * G.u j (G.Z t ω)

theorem spatial_noise_block_eq_sum (G : FixedFactorSource Ω E μ p T K S)
    {b : ℕ} (times : Fin b → Fin T) (ω : Ω) :
    spatialNoiseBlock (G.residuals ω) times = ∑ s, G.noiseOuter (times s).val ω := by
  ext i j
  simp only [spatialNoiseBlock,noiseBlock,residuals,processWindow,noiseOuter,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.sum_apply]

theorem separated_noise_block_range (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (offset : ℕ) (hw : 2 * N * b + offset ≤ T + b) (j : Fin N) (ω : Ω) :
    spatialNoiseBlock (G.residuals ω) (separatedNoiseTimes offset hw j) =
      ∑ s ∈ Finset.range b, G.noiseOuter (2 * j.val * b + offset + s) ω := by
  rw [G.spatial_noise_block_eq_sum]
  exact Fin.sum_univ_eq_sum_range (fun s => G.noiseOuter (2 * j.val * b + offset + s) ω) b

theorem terminal_noise_block_range (G : FixedFactorSource Ω E μ p T K S)
    {start : ℕ} (hw : start ≤ T) (ω : Ω) :
    spatialNoiseBlock (G.residuals ω) (terminalNoiseTimes hw) =
      ∑ s ∈ Finset.range (T - start), G.noiseOuter (start + s) ω := by
  rw [G.spatial_noise_block_eq_sum]
  exact Fin.sum_univ_eq_sum_range (fun s => G.noiseOuter (start + s) ω) (T - start)

theorem noise_spatial_gram_range (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) :
    G.residuals ω * (G.residuals ω)ᵀ = ∑ t ∈ Finset.range T, G.noiseOuter t ω := by
  have h := G.spatial_noise_block_eq_sum id ω
  simp only [spatialNoiseBlock,noiseBlock_id,id_eq] at h
  exact h.trans (Fin.sum_univ_eq_sum_range (fun t => G.noiseOuter t ω) T)

theorem noise_spatial_gram_decomposition (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (hw : 2 * N * b ≤ T) (ω : Ω) :
    G.residuals ω * (G.residuals ω)ᵀ =
      (∑ j, spatialNoiseBlock (G.residuals ω)
        (separatedNoiseTimes (b := b) (N := N) 0 (by omega) j)) +
      (∑ j, spatialNoiseBlock (G.residuals ω)
        (separatedNoiseTimes (b := b) (N := N) b (by omega) j)) +
      spatialNoiseBlock (G.residuals ω) (terminalNoiseTimes hw) := by
  rw [G.noise_spatial_gram_range, G.terminal_noise_block_range]
  simp only [G.separated_noise_block_range,add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ s ∈ Finset.range b, G.noiseOuter (2 * j * b + s) ω) N,
    Fin.sum_univ_eq_sum_range (fun j => ∑ s ∈ Finset.range b, G.noiseOuter (2 * j * b + b + s) ω) N,
    ← paired_matrix_blocks_sum (fun t => G.noiseOuter t ω) b N]
  have ht : T = 2 * N * b + (T - 2 * N * b) := (Nat.add_sub_of_le hw).symm
  calc
    _ = ∑ t ∈ Finset.range (2 * N * b + (T - 2 * N * b)), G.noiseOuter t ω :=
      congrArg (fun n => ∑ t ∈ Finset.range n, G.noiseOuter t ω) ht
    _ = _ := Finset.sum_range_add _ _ _

end FixedFactorSource
end
end PoetFormal
