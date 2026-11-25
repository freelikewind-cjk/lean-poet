import PoetFormal.NoiseBlockAsymptotic
import PoetFormal.MatrixBlockTruncation

/-! # Actual spatial noise blocks

Spatial blocks share the p-dimensional range needed for summation. Their norms
equal those of the time Gram blocks already controlled by the source moments.
-/
open MeasureTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

def spatialNoiseBlock {p T b : ℕ} (U : Matrix (Fin p) (Fin T) ℝ)
    (t : Fin b → Fin T) : Matrix (Fin p) (Fin p) ℝ :=
  noiseBlock U t * (noiseBlock U t)ᵀ

theorem spatialNoiseBlock_posSemidef {p T b : ℕ} (U : Matrix (Fin p) (Fin T) ℝ)
    (t : Fin b → Fin T) : (spatialNoiseBlock U t).PosSemidef := by
  simpa only [spatialNoiseBlock, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using Matrix.posSemidef_conjTranspose_mul_self (noiseBlock U t)ᵀ

theorem spatialNoiseBlock_norm_eq {p T b : ℕ} (U : Matrix (Fin p) (Fin T) ℝ)
    (t : Fin b → Fin T) : ‖spatialNoiseBlock U t‖ =
      ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) ((noiseBlock U t)ᵀ * noiseBlock U t)‖ := by
  let V := noiseBlock U t
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self V
  have h₂ := Matrix.l2_opNorm_conjTranspose_mul_self Vᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h₂
  simpa only [spatialNoiseBlock, V, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.cstar_norm_def] using h₂.trans h₁.symm

theorem spatialNoiseBlock_measurable {Ω : Type*} [MeasurableSpace Ω] {p T b : ℕ}
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin b → Fin T)
    (hU : ∀ i s, Measurable (fun ω => U ω i (t s))) :
    Measurable (fun ω => spatialNoiseBlock (U ω) t) := by
  change @Measurable Ω (Fin p → Fin p → ℝ) _ (borel _) _
  rw [← @BorelSpace.measurable_eq (Fin p → Fin p → ℝ) _ MeasurableSpace.pi]
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun ω => ∑ s, U ω i (t s) * U ω j (t s))
  exact Finset.measurable_sum Finset.univ fun s _ => (hU i s).mul (hU j s)

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem residual_coordinate_product_integrable (G : FixedFactorSource Ω E μ p T K S)
    (i j : Fin p) (s : ℤ) : Integrable (fun ω => G.u i (G.Z s ω) * G.u j (G.Z s ω)) μ := by
  have h2 k : MemLp (fun ω => G.u k (G.Z s ω)) 2 μ :=
    (memLp_four_of_source_tail ((G.measurable_u k).comp (G.measurable_Z s))
      S.hbu S.hru (G.residual_tail k s)).1.mono_exponent (by norm_num)
  exact (h2 i).integrable_mul (h2 j)

omit [IsProbabilityMeasure μ] in
theorem spatial_noise_block_measurable (G : FixedFactorSource Ω E μ p T K S)
    {b : ℕ} (t : Fin b → Fin T) : Measurable (fun ω => spatialNoiseBlock (G.residuals ω) t) := by
  exact spatialNoiseBlock_measurable G.residuals t fun i s =>
    (G.measurable_u i).comp (G.measurable_Z _)

theorem spatial_noise_block_integrable (G : FixedFactorSource Ω E μ p T K S)
    {b : ℕ} (t : Fin b → Fin T) : Integrable (fun ω => spatialNoiseBlock (G.residuals ω) t) μ := by
  have htr : Integrable (fun ω => Matrix.trace (spatialNoiseBlock (G.residuals ω) t)) μ := by
    change Integrable (fun ω => ∑ i, ∑ s, G.u i (G.Z (t s : ℤ) ω) * G.u i (G.Z (t s : ℤ) ω)) μ
    exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun s _ =>
      G.residual_coordinate_product_integrable i i _
  exact htr.mono' (G.spatial_noise_block_measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => positive_matrix_norm_le_trace (spatialNoiseBlock_posSemidef _ _))

theorem spatial_noise_block_mean (G : FixedFactorSource Ω E μ p T K S)
    {b : ℕ} (t : Fin b → Fin T) :
    (∫ ω, spatialNoiseBlock (G.residuals ω) t ∂μ) =
      (b : ℝ) • processPopulationSecondMoment μ G.Z G.u := by
  ext i j
  have he := (Matrix.matrixEntryContinuousLinearMap i j).integral_comp_comm (G.spatial_noise_block_integrable t)
  simp only [Matrix.matrixEntryContinuousLinearMap_apply] at he
  rw [← he]
  change (∫ ω, ∑ s, G.u i (G.Z (t s : ℤ) ω) * G.u j (G.Z (t s : ℤ) ω) ∂μ) =
    (b : ℝ) * ∫ ω, G.u i (G.Z 0 ω) * G.u j (G.Z 0 ω) ∂μ
  rw [integral_finsetSum Finset.univ fun s _ => G.residual_coordinate_product_integrable i j _]
  have hs := G.stationary.comp G.measurable_Z ((G.measurable_u i).mul (G.measurable_u j))
  have hm (s : Fin b) : (∫ ω, G.u i (G.Z (t s : ℤ) ω) * G.u j (G.Z (t s : ℤ) ω) ∂μ) =
      ∫ ω, G.u i (G.Z 0 ω) * G.u j (G.Z 0 ω) ∂μ := by
    simpa only [zero_add, Pi.mul_apply] using hs.integral_shift
      (fun s => ((G.measurable_u i).mul (G.measurable_u j)).comp (G.measurable_Z s)) 0 (t s : ℤ)
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem spatial_noise_blocks_mean_norm (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (times : Fin N → Fin b → Fin T) :
    ‖∑ k, ∫ ω, spatialNoiseBlock (G.residuals ω) (times k) ∂μ‖ ≤ (N : ℝ) * b * S.N := by
  have hsym i j : processPopulationSecondMoment μ G.Z G.u i j =
      processPopulationSecondMoment μ G.Z G.u j i := by
    simp only [processPopulationSecondMoment, Matrix.of_apply, mul_comm]
  have hn := symmetric_opNorm_le_of_row_bound _ S.hN hsym G.noise_row_bound
  simp only [G.spatial_noise_block_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) * b from mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg b))]
  exact mul_le_mul_of_nonneg_left hn (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg b))

theorem spatial_noise_blocks_cutoff_tail (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (times : Fin N → Fin b → Fin T) (htimes : ∀ k, Function.Injective (times k))
    (hN : N ≤ T) :
    μ.real {ω | ∃ k, (S.temporal + 1) * max (p : ℝ) T <
      ‖spatialNoiseBlock (G.residuals ω) (times k)‖} ≤ (b : ℝ) ^ 4 * S.M / min (p : ℝ) T := by
  simpa only [spatialNoiseBlock_norm_eq] using G.noise_blocks_norm_max_dimension_tail times htimes hN

end FixedFactorSource
end
end PoetFormal
