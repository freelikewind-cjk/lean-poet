import PoetFormal.LoadingBounds

/-! # Actual source-data observation energies and loading error bounds -/
open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

def loadingAlignmentBound (K : ℕ) : ℝ := Real.sqrt (4 * (K : ℝ) + 4)
def loadingObservationBound (K : ℕ) (C N : ℝ) : ℝ := 4 * (K : ℝ) ^ 2 * C ^ 2 + 2 * (N + 1)
def loadingEntryRadius (K : ℕ) (C N g e z : ℝ) : ℝ :=
  (K : ℝ) * z * loadingAlignmentBound K + Real.sqrt (loadingObservationBound K C N * e) +
    (K : ℝ) ^ 2 * C * g * loadingAlignmentBound K

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

def loadingError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin p) (Fin K) ℝ :=
  pcaLoadings (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT -
    G.B * pcaAlignmentTranspose G.B (G.factors ω) (G.residuals ω) G.hKT

theorem observation_energy_of_source (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    (hg : G.factorGramError ω ≤ 1)
    (hu : ∀ i j, |sampleProductError μ G.Z G.u G.u T ω i j| ≤ 1) (i : Fin p) :
    rowMeanEnergy (G.B * (G.factors ω)ᵀ + G.residuals ω) i ≤ loadingObservationBound K S.C S.N := by
  have hf (j : Fin K) : (∑ t, G.factors ω t j ^ 2) / (T : ℝ) ≤ 2 := by
    have h := (matrix_entry_abs_le_frobenius (factorSampleGram (G.factors ω) - 1) j j).trans hg
    have he : (factorSampleGram (G.factors ω) - 1) j j =
        (∑ t, G.factors ω t j ^ 2) / (T : ℝ) - 1 := by
      simp only [factorSampleGram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two]
      ring
    rw [he] at h
    linarith [(abs_le.mp h).2]
  have hu' (j : Fin p) : rowMeanEnergy (G.residuals ω) j ≤ S.N + 1 := by
    have h := hu j j
    rw [sampleProductError_eq μ G.Z G.u G.u G.stationary G.measurable_Z G.measurable_u G.measurable_u G.hT] at h
    have hpop : |∫ w, G.u j (G.Z 0 w) * G.u j (G.Z 0 w) ∂μ| ≤ S.N := by
      have hsum := Finset.single_le_sum (s := Finset.univ)
        (fun l _ => abs_nonneg (processPopulationSecondMoment μ G.Z G.u j l)) (Finset.mem_univ j)
      exact hsum.trans (G.noise_row_bound j)
    have he : rowMeanEnergy (G.residuals ω) j =
        (∑ t : Fin T, G.u j (G.Z (t : ℤ) ω) * G.u j (G.Z (t : ℤ) ω)) / (T : ℝ) := by
      simp only [rowMeanEnergy, residuals, processWindow, pow_two]
    rw [he]
    linarith [(abs_le.mp h).2, (abs_le.mp hpop).2]
  have h := observation_row_energy_bound G.B (G.factors ω) (G.residuals ω) S.hC G.loading_bound hf hu' i
  convert h using 1
  unfold loadingObservationBound
  ring

theorem normalized_cross_matrix_eq (G : FixedFactorSource Ω E μ p T K S)
    (ω : Ω) (i : Fin p) (j : Fin K) :
    ((T : ℝ)⁻¹ • (G.residuals ω * G.factors ω)) i j =
      sampleProductError μ G.Z G.f G.u T ω j i := by
  rw [G.cross_sample_product_error_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, residuals, processWindow,
    factors, Matrix.of_apply, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

theorem loading_entry_bound_of_source (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {g e z : ℝ} (he : 0 ≤ e) (hz : 0 ≤ z) (hgsmall : g ≤ 1 / 2) (hesmall : e ≤ 1)
    (hg : G.factorGramError ω ≤ g) (hmean : G.meanError ω ≤ e)
    (hres : ∀ i j, |sampleProductError μ G.Z G.u G.u T ω i j| ≤ 1)
    (hcross : ∀ i j, |sampleProductError μ G.Z G.f G.u T ω i j| ≤ z)
    (i : Fin p) (j : Fin K) : |G.loadingError ω i j| ≤ loadingEntryRadius K S.C S.N g e z := by
  let R : Matrix (Fin K) (Fin K) ℝ := pcaAlignmentTranspose G.B (G.factors ω) (G.residuals ω) G.hKT
  have hRenergy := alignment_energy_bound (G.factors ω)
    (pcaFactors (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT) R G.hT
    (pcaFactors_gram _ _) (hg.trans hgsmall)
  rw [show matrixFrobenius (pcaFactors (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT - G.factors ω * R) ^ 2 /
    (T : ℝ) = G.meanError ω from pca_error_matrix_energy _ _ _ _] at hRenergy
  have hr : ∀ k l, |R k l| ≤ loadingAlignmentBound K := by
    intro k l
    apply (matrix_entry_abs_le_frobenius R k l).trans
    apply Real.le_sqrt_of_sq_le
    linarith [hmean.trans hesmall]
  have hv : 0 ≤ loadingObservationBound K S.C S.N := by
    have hN := S.hN
    unfold loadingObservationBound
    positivity
  exact pca_loading_entry_bound G.B (G.factors ω) (G.residuals ω) G.hT G.hKT S.hC hz hv he
    G.loading_bound hr (fun k l => by rw [G.normalized_cross_matrix_eq]; exact hcross l k)
    (fun k l => (matrix_entry_abs_le_frobenius _ k l).trans hg)
    (G.observation_energy_of_source ω (hg.trans (by linarith)) hres) hmean i j

theorem loading_entry_tail (G : FixedFactorSource Ω E μ p T K S)
    {g e z w : ℝ} (he : 0 ≤ e) (hz : 0 ≤ z) (hgsmall : g ≤ 1 / 2) (hesmall : e ≤ 1) (hwsmall : w ≤ 1) :
    μ.real {ω | ∃ i j, loadingEntryRadius K S.C S.N g e z < |G.loadingError ω i j|} ≤
      (μ.real {ω | g < |G.factorGramError ω|} + μ.real {ω | e < |G.meanError ω|}) +
      (μ.real {ω | ∃ i j, w < |sampleProductError μ G.Z G.u G.u T ω i j|} +
       μ.real {ω | ∃ i j, z < |sampleProductError μ G.Z G.f G.u T ω i j|}) := by
  let A := {ω | g < |G.factorGramError ω|}
  let B := {ω | e < |G.meanError ω|}
  let C := {ω | ∃ i j, w < |sampleProductError μ G.Z G.u G.u T ω i j|}
  let D := {ω | ∃ i j, z < |sampleProductError μ G.Z G.f G.u T ω i j|}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ (C ∪ D)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rintro ω ⟨i,j,hij⟩
  by_contra hbad
  simp only [A,B,C,D, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hbad
  have h := G.loading_entry_bound_of_source ω he hz hgsmall hesmall
    ((le_abs_self _).trans hbad.1.1) ((le_abs_self _).trans hbad.1.2)
    (fun k l => (hbad.2.1 k l).trans hwsmall) hbad.2.2 i j
  exact (not_lt_of_ge h) hij

end FixedFactorSource
end
end PoetFormal
