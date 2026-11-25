import PoetFormal.PCAResidualCancellation
import PoetFormal.SourceFixedConfidence

/-! # Fixed-multiplier entry confidence for the observed covariance

The actual observed matrix is expanded into factor, cross, and residual
sample products. All three fixed multipliers come from original source tails.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix BigOperators Topology
namespace PoetFormal
noncomputable section

theorem observation_covariance_factor_decomposition {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (N : Matrix (Fin p) (Fin p) ℝ) :
    residualSampleCovariance (B * Fᵀ + U) - (B * Bᵀ + N) =
      B * (factorSampleGram F - 1) * Bᵀ + B * ((T : ℝ)⁻¹ • (U * F))ᵀ +
      ((T : ℝ)⁻¹ • (U * F)) * Bᵀ + (residualSampleCovariance U - N) := by
  simp only [residualSampleCovariance,factorSampleGram,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,smul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  abel

namespace FixedFactorSource
section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem observed_covariance_entry_bound (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {g z w : ℝ} (hg : 0 ≤ g) (hz : 0 ≤ z)
    (hff : ∀ k l, |sampleProductError μ G.Z G.f G.f T ω k l| ≤ g)
    (hfu : ∀ k j, |sampleProductError μ G.Z G.f G.u T ω k j| ≤ z)
    (huu : ∀ i j, |sampleProductError μ G.Z G.u G.u T ω i j| ≤ w) (i j : Fin p) :
    |G.observedCovarianceError ω i j| ≤ (K : ℝ) ^ 2 * S.C ^ 2 * g + 2 * K * S.C * z + w := by
  let Q := factorSampleGram (G.factors ω) - 1
  let H := (T : ℝ)⁻¹ • (G.residuals ω * G.factors ω)
  have hQ (k l : Fin K) : |Q k l| ≤ g := by
    simpa only [G.factor_gram_product_error_eq,Q] using hff k l
  have hH (i : Fin p) (k : Fin K) : |H i k| ≤ z := by
    simpa only [H,G.normalized_cross_matrix_eq] using hfu k i
  have hBQ := matrix_product_entry_bound G.B Q S.hC G.loading_bound hQ
  have h1 := matrix_product_entry_bound (G.B * Q) G.Bᵀ (by have := S.hC; positivity) hBQ
    (fun i j => G.loading_bound j i) i j
  have h2 := matrix_product_entry_bound G.B Hᵀ S.hC G.loading_bound (fun i j => hH j i) i j
  have h3 := matrix_product_entry_bound H G.Bᵀ hz hH (fun i j => G.loading_bound j i) i j
  have h4 : |(residualSampleCovariance (G.residuals ω) - processPopulationSecondMoment μ G.Z G.u) i j| ≤ w := by
    rw [G.residual_sample_covariance_error_eq]
    exact huu i j
  change |(residualSampleCovariance (G.B * (G.factors ω)ᵀ + G.residuals ω) -
    (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)) i j| ≤ _
  rw [observation_covariance_factor_decomposition]
  change |((G.B * Q * G.Bᵀ) i j + (G.B * Hᵀ) i j + (H * G.Bᵀ) i j) +
    (residualSampleCovariance (G.residuals ω) - processPopulationSecondMoment μ G.Z G.u) i j| ≤ _
  have ht1 := abs_add_le ((G.B * Q * G.Bᵀ) i j) ((G.B * Hᵀ) i j)
  have ht2 := abs_add_le ((G.B * Q * G.Bᵀ) i j + (G.B * Hᵀ) i j) ((H * G.Bᵀ) i j)
  have ht3 := abs_add_le (((G.B * Q * G.Bᵀ) i j + (G.B * Hᵀ) i j) + (H * G.Bᵀ) i j)
    ((residualSampleCovariance (G.residuals ω) - processPopulationSecondMoment μ G.Z G.u) i j)
  nlinarith only [h1,h2,h3,h4,ht1,ht2,ht3]

theorem observed_covariance_entry_tail (G : FixedFactorSource Ω E μ p T K S)
    {g z w : ℝ} (hg : 0 ≤ g) (hz : 0 ≤ z) :
    μ.real {ω | ∃ i j, (K : ℝ) ^ 2 * S.C ^ 2 * g + 2 * K * S.C * z + w <
      |G.observedCovarianceError ω i j|} ≤
      (μ.real {ω | ∃ k l, g < |sampleProductError μ G.Z G.f G.f T ω k l|} +
        μ.real {ω | ∃ k j, z < |sampleProductError μ G.Z G.f G.u T ω k j|}) +
        μ.real {ω | ∃ i j, w < |sampleProductError μ G.Z G.u G.u T ω i j|} := by
  let A := {ω | ∃ k l, g < |sampleProductError μ G.Z G.f G.f T ω k l|}
  let B := {ω | ∃ k j, z < |sampleProductError μ G.Z G.f G.u T ω k j|}
  let C := {ω | ∃ i j, w < |sampleProductError μ G.Z G.u G.u T ω i j|}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ C) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rintro ω ⟨i,j,hij⟩
  by_contra hbad
  simp only [A,B,C,Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hbad
  exact (not_lt_of_ge (G.observed_covariance_entry_bound ω hg hz hbad.1.1 hbad.1.2 hbad.2 i j)) hij

end Finite

theorem observed_covariance_fixed_confidence
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryFixedConfidence μ (fun n => (G n).observedCovarianceError)
      (fun n => Real.sqrt (Real.log (p n) / T n)) := by
  obtain ⟨F,hF,hff⟩ := factor_products_fixed_confidence μ G hp hT hgrowth
  obtain ⟨Z,hZ,hfu⟩ := cross_products_fixed_confidence μ G hp hT hgrowth
  obtain ⟨W,hW,huu⟩ := residual_products_fixed_confidence μ G hp hT hgrowth
  let C := (K : ℝ) ^ 2 * S.C ^ 2 * F + 2 * K * S.C * Z + W
  refine ⟨C,by dsimp [C]; have := S.hC; positivity,?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using (hff.add hfu).add huu)
  apply Eventually.of_forall
  intro n
  have h := (G n).observed_covariance_entry_tail
    (g := F * Real.sqrt (Real.log (p n) / T n)) (z := Z * Real.sqrt (Real.log (p n) / T n))
    (w := W * Real.sqrt (Real.log (p n) / T n)) (by positivity) (by positivity)
  have he : (K : ℝ) ^ 2 * S.C ^ 2 * (F * Real.sqrt (Real.log (p n) / T n)) +
      2 * K * S.C * (Z * Real.sqrt (Real.log (p n) / T n)) + W * Real.sqrt (Real.log (p n) / T n) =
      C * Real.sqrt (Real.log (p n) / T n) := by dsimp [C]; ring
  rwa [he] at h

end FixedFactorSource
end
end PoetFormal
