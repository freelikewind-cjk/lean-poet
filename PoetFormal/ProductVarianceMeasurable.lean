import PoetFormal.SelectedProductVarianceSource

/-! # Measurability of the actual adaptive variance estimates -/
open MeasureTheory
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section
local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi

variable {Ω : Type*} [MeasurableSpace Ω] {p T : ℕ}

theorem residualSampleCovariance_measurable (V : Ω → Matrix (Fin p) (Fin T) ℝ) (hV : Measurable V) :
    Measurable fun ω => residualSampleCovariance (V ω) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable fun ω => (T : ℝ)⁻¹ * ∑ t, V ω i t * V ω j t
  exact (Finset.measurable_sum _ fun t _ =>
    ((hV.eval (a := i)).eval (a := t)).mul ((hV.eval (a := j)).eval (a := t))).const_mul _

theorem empiricalProductVariance_measurable (V : Ω → Matrix (Fin p) (Fin T) ℝ) (hV : Measurable V)
    (i j : Fin p) : Measurable fun ω => empiricalProductVariance (V ω) i j := by
  have hm := ((residualSampleCovariance_measurable V hV).eval (a := i)).eval (a := j)
  exact (Finset.measurable_sum _ fun t _ =>
    ((((hV.eval (a := i)).eval (a := t)).mul ((hV.eval (a := j)).eval (a := t))).sub hm).pow_const 2).div_const _

namespace FixedFactorSource
variable {E : Type*} [MeasurableSpace E] {μ : Measure Ω} {K M : ℕ} {S : FactorSourceParameters}

theorem selectedProductVariance_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) : Measurable (G.selectedProductVariance hM g) := by
  have hv := (selectedPcaResidual_measurable hM G.hT g).comp G.observed_measurable
  exact .of_eval fun i => .of_eval fun j => empiricalProductVariance_measurable _ hv i j

theorem selectedProductVarianceError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) : Measurable (G.selectedProductVarianceError hM g) :=
  .of_eval fun i => .of_eval fun j =>
    (((G.selectedProductVariance_measurable hM g).eval (a := i)).eval (a := j)).sub_const _

theorem selected_product_variance_error_event_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g x : ℝ) :
    MeasurableSet {ω | ∃ i j, x < |G.selectedProductVarianceError hM g ω i j|} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const
      (((G.selectedProductVarianceError_measurable hM g).eval (a := i)).eval (a := j)).norm

theorem selected_product_variance_band_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g a b : ℝ) :
    MeasurableSet {ω | ∀ i j, a ≤ G.selectedProductVariance hM g ω i j ∧
      G.selectedProductVariance hM g ω i j ≤ b} := by
  simp only [Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const (((G.selectedProductVariance_measurable hM g).eval (a := i)).eval (a := j))).inter
      (measurableSet_le (((G.selectedProductVariance_measurable hM g).eval (a := i)).eval (a := j)) measurable_const)

end FixedFactorSource
end
end PoetFormal
