import PoetFormal.ResidualRecoveryBounds

open MeasureTheory
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

def residualRowRadius (K : ℕ) (C l e a : ℝ) : ℝ :=
  3 * ((K : ℝ) ^ 2 * l ^ 2 +
    (K : ℝ) ^ 3 * C ^ 2 * loadingAlignmentBound K ^ 2 * e +
    2 * (K : ℝ) ^ 4 * C ^ 2 * a ^ 2)

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

def residualRowError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) (i : Fin p) : ℝ :=
  rowMeanEnergy (G.residuals ω -
    pcaResidual (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT) i

omit [IsProbabilityMeasure μ] in
theorem residualRowError_nonneg (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) (i : Fin p) :
    0 ≤ G.residualRowError ω i := rowMeanEnergy_nonneg _ _

omit [IsProbabilityMeasure μ] in
theorem factor_total_energy_of_gram (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    (hg : G.factorGramError ω ≤ 1) :
    matrixFrobenius (G.factors ω) ^ 2 / (T : ℝ) ≤ 2 * (K : ℝ) := by
  have hf (j : Fin K) : (∑ t, G.factors ω t j ^ 2) / (T : ℝ) ≤ 2 := by
    have h := (matrix_entry_abs_le_frobenius (factorSampleGram (G.factors ω) - 1) j j).trans hg
    have he : (factorSampleGram (G.factors ω) - 1) j j =
        (∑ t, G.factors ω t j ^ 2) / (T : ℝ) - 1 := by
      simp only [factorSampleGram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two]
      ring
    rw [he] at h
    linarith [(abs_le.mp h).2]
  rw [matrixFrobenius_sq, matrixEntrySquareSum, Finset.sum_comm, Finset.sum_div]
  exact (Finset.sum_le_sum fun j _ => hf j).trans_eq (by simp; ring)

omit [IsProbabilityMeasure μ] in
theorem residual_row_error_of_source (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {l e a : ℝ} (he : 0 ≤ e) (hesmall : e ≤ 1)
    (hg : G.factorGramError ω ≤ 1 / 2) (hm : G.meanError ω ≤ e)
    (hl : ∀ i j, |G.loadingError ω i j| ≤ l) (ha : G.alignmentError ω ≤ a)
    (i : Fin p) : G.residualRowError ω i ≤ residualRowRadius K S.C l e a := by
  let R := pcaAlignmentTranspose G.B (G.factors ω) (G.residuals ω) G.hKT
  have hRenergy := alignment_energy_bound (G.factors ω)
    (pcaFactors (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT) R G.hT
    (pcaFactors_gram _ _) hg
  rw [show matrixFrobenius (pcaFactors (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT - G.factors ω * R) ^ 2 /
    (T : ℝ) = G.meanError ω from pca_error_matrix_energy _ _ _ _] at hRenergy
  have hr : ∀ k j, |R k j| ≤ loadingAlignmentBound K := by
    intro k j
    apply (matrix_entry_abs_le_frobenius R k j).trans
    apply Real.le_sqrt_of_sq_le
    linarith [hm.trans hesmall]
  have ha' : matrixFrobenius (R * Rᵀ - 1) ≤ a := by
    rw [← gram_identity_defects_equal]
    exact ha
  have h := pca_residual_row_error_bound G.B (G.factors ω) (G.residuals ω) G.hT G.hKT
    S.hC he (by positivity : (0 : ℝ) ≤ 2 * K) G.loading_bound hr hl hm ha'
    (G.factor_total_energy_of_gram ω (hg.trans (by norm_num))) i
  convert h using 1
  · rfl
  · unfold residualRowRadius
    ring

theorem residual_row_error_tail (G : FixedFactorSource Ω E μ p T K S)
    {l e a : ℝ} (he : 0 ≤ e) (hesmall : e ≤ 1) :
    μ.real {ω | ∃ i, residualRowRadius K S.C l e a < G.residualRowError ω i} ≤
      (μ.real {ω | 1 / 2 < |G.factorGramError ω|} + μ.real {ω | e < |G.meanError ω|}) +
      (μ.real {ω | ∃ i j, l < |G.loadingError ω i j|} + μ.real {ω | a < |G.alignmentError ω|}) := by
  let A := {ω | 1 / 2 < |G.factorGramError ω|}
  let B := {ω | e < |G.meanError ω|}
  let C := {ω | ∃ i j, l < |G.loadingError ω i j|}
  let D := {ω | a < |G.alignmentError ω|}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ (C ∪ D)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rintro ω ⟨i, hi⟩
  by_contra hbad
  simp only [A, B, C, D, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hbad
  exact (not_lt_of_ge (G.residual_row_error_of_source ω he hesmall
    ((le_abs_self _).trans hbad.1.1) ((le_abs_self _).trans hbad.1.2)
    hbad.2.1 ((le_abs_self _).trans hbad.2.2) i)) hi

end FixedFactorSource
end
end PoetFormal
