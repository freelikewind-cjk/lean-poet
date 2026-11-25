import PoetFormal.ResidualFourthMoments
import PoetFormal.EmpiricalProductVariance

/-! # Source bounds for the actual selected-residual product variance -/
open MeasureTheory
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

def productVarianceRadius (N J a b w : ℝ) : ℝ :=
  27 * a * (1 + 2 * (J + 1)) + b + (2 * N + 1) * w

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K M : ℕ} {S : FactorSourceParameters}

def selectedProductVariance (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => empiricalProductVariance (selectedPcaResidual (G.observed ω) hM g) i j

def selectedProductVarianceError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  G.selectedProductVariance hM g ω - Matrix.of G.residualProductVariance

omit [IsProbabilityMeasure μ] in
theorem selectedProductVariance_nonneg (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) (i j : Fin p) :
    0 ≤ G.selectedProductVariance hM g ω i j := empiricalProductVariance_nonneg _ _ _

theorem selected_product_variance_error_bound (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) {a b w : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hR : ∀ i t, |G.selectedCommonError hM g ω i t| ≤ a)
    (hF : ∀ i j, |G.residualFourthError ω i j| ≤ b)
    (hC : ∀ i j, |G.selectedResidualCovarianceError hM g ω i j| ≤ w) (i j : Fin p) :
    |G.selectedProductVarianceError hM g ω i j| ≤ productVarianceRadius S.N S.residualFourth a b w := by
  let V := selectedPcaResidual (G.observed ω) hM g
  let A := (∑ t : Fin T, V i t ^ 2 * V j t ^ 2) / (T : ℝ)
  let B := (∑ t : Fin T, G.residuals ω i t ^ 2 * G.residuals ω j t ^ 2) / (T : ℝ)
  let σ := processPopulationSecondMoment μ G.Z G.u i j
  have hfourth : |A - B| ≤ 27 * a * (1 + 2 * (S.residualFourth + 1)) := by
    apply empirical_fourth_product_perturbation (G.residuals ω) V G.hT ha ha1
      (fun i t => hR i t)
    exact G.residual_sample_fourth_bound ω (fun i j => (hF i j).trans hb1)
  have hσ : |σ| ≤ S.N :=
    (Finset.single_le_sum (s := Finset.univ)
      (fun j _ => abs_nonneg (processPopulationSecondMoment μ G.Z G.u i j)) (Finset.mem_univ j)).trans
        (G.noise_row_bound i)
  have hsq : |residualSampleCovariance V i j ^ 2 - σ ^ 2| ≤ (2 * S.N + 1) * w :=
    square_error_of_bounded_target S.hN hw hw1 hσ (hC i j)
  have hid : G.selectedProductVarianceError hM g ω i j =
      (A - B) + G.residualFourthError ω i j - (residualSampleCovariance V i j ^ 2 - σ ^ 2) := by
    simp only [selectedProductVarianceError,selectedProductVariance,Matrix.sub_apply,Matrix.of_apply]
    rw [empiricalProductVariance_eq _ G.hT,G.residual_product_variance_eq,G.residualFourthError_eq]
    dsimp [A,B,V,σ]
    ring
  rw [hid]
  have hsum := abs_sub ((A - B) + G.residualFourthError ω i j)
    (residualSampleCovariance V i j ^ 2 - σ ^ 2)
  have hsum' := abs_add_le (A - B) (G.residualFourthError ω i j)
  unfold productVarianceRadius
  linarith [hF i j]

theorem selected_product_variance_error_tail (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) {a b w : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    μ.real {ω | ∃ i j, productVarianceRadius S.N S.residualFourth a b w <
      |G.selectedProductVarianceError hM g ω i j|} ≤
      (μ.real {ω | ∃ i t, a < |G.selectedCommonError hM g ω i t|} +
        μ.real {ω | ∃ i j, b < |G.residualFourthError ω i j|}) +
        μ.real {ω | ∃ i j, w < |G.selectedResidualCovarianceError hM g ω i j|} := by
  let A := {ω | ∃ i t, a < |G.selectedCommonError hM g ω i t|}
  let B := {ω | ∃ i j, b < |G.residualFourthError ω i j|}
  let C := {ω | ∃ i j, w < |G.selectedResidualCovarianceError hM g ω i j|}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ C) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rintro ω ⟨i,j,hij⟩
  by_contra hbad
  simp only [A,B,C,Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hbad
  exact (not_lt_of_ge (G.selected_product_variance_error_bound hM g ω ha ha1 hb1 hw hw1
    hbad.1.1 hbad.1.2 hbad.2 i j)) hij

end FixedFactorSource
end
end PoetFormal
