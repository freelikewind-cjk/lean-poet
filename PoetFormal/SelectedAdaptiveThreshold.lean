import PoetFormal.SelectedProductVariance

/-! # The actual POET adaptive threshold and its source-derived scale

The entrywise standard deviations are bounded above and away from zero with
probability tending to one (Appendix A.1, A2). The threshold multiplier is a
single fixed constant. This module does not yet claim that the covariance
error lies below half this fixed threshold with probability tending to one.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal
noncomputable section
local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi

theorem sqrt_band_of_variance_band {x v J : ℝ}
    (h : v / 2 ≤ x ∧ x ≤ 2 * J + 1) :
    Real.sqrt (v / 2) ≤ Real.sqrt x ∧ Real.sqrt x ≤ Real.sqrt (2 * J + 1) :=
  ⟨Real.sqrt_le_sqrt h.1,Real.sqrt_le_sqrt h.2⟩

namespace FixedFactorSource
section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

def selectedAdaptiveThreshold (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => C * Real.sqrt (G.selectedProductVariance hM g ω i j) * loadingRate p T

theorem selectedAdaptiveThreshold_nonneg (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) {C : ℝ} (hC : 0 ≤ C) (ω : Ω) (i j : Fin p) :
    0 ≤ G.selectedAdaptiveThreshold hM g C ω i j :=
  mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (loadingRate_nonneg _ _)

theorem selectedAdaptiveThreshold_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) : Measurable (G.selectedAdaptiveThreshold hM g C) :=
  .of_eval fun i => .of_eval fun j =>
    (((((G.selectedProductVariance_measurable hM g).eval (a := i)).eval (a := j)).sqrt).const_mul C).mul_const _

theorem selected_adaptive_threshold_band (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) {C v : ℝ} (hC : 0 ≤ C) (ω : Ω)
    (h : ∀ i j, v / 2 ≤ G.selectedProductVariance hM g ω i j ∧
      G.selectedProductVariance hM g ω i j ≤ 2 * S.residualFourth + 1) :
    ∀ i j, C * Real.sqrt (v / 2) * loadingRate p T ≤ G.selectedAdaptiveThreshold hM g C ω i j ∧
      G.selectedAdaptiveThreshold hM g C ω i j ≤ C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate p T := by
  intro i j
  have hh := sqrt_band_of_variance_band (h i j)
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.1 hC) (loadingRate_nonneg _ _),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 hC) (loadingRate_nonneg _ _)⟩

theorem selected_adaptive_threshold_band_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C a b : ℝ) :
    MeasurableSet {ω | ∀ i j, a ≤ G.selectedAdaptiveThreshold hM g C ω i j ∧
      G.selectedAdaptiveThreshold hM g C ω i j ≤ b} := by
  simp only [Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const (((G.selectedAdaptiveThreshold_measurable hM g C).eval (a := i)).eval (a := j))).inter
      (measurableSet_le (((G.selectedAdaptiveThreshold_measurable hM g C).eval (a := i)).eval (a := j)) measurable_const)

theorem selected_product_standard_deviation_band_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g a b : ℝ) :
    MeasurableSet {ω | ∀ i j, a ≤ Real.sqrt (G.selectedProductVariance hM g ω i j) ∧
      Real.sqrt (G.selectedProductVariance hM g ω i j) ≤ b} := by
  simp only [Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const ((((G.selectedProductVariance_measurable hM g).eval (a := i)).eval (a := j)).sqrt)).inter
      (measurableSet_le ((((G.selectedProductVariance_measurable hM g).eval (a := i)).eval (a := j)).sqrt) measurable_const)

end Finite

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_product_standard_deviation_A2
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    0 < Real.sqrt (v / 2) ∧
      Tendsto (fun n => (μ n).real {ω | ∀ i j,
        Real.sqrt (v / 2) ≤ Real.sqrt ((G n).selectedProductVariance (hM n) (g n) ω i j) ∧
        Real.sqrt ((G n).selectedProductVariance (hM n) (g n) ω i j) ≤ Real.sqrt (2 * S.residualFourth + 1)})
        atTop (𝓝 1) := by
  refine ⟨Real.sqrt_pos.mpr (by positivity),?_⟩
  apply (selected_product_variance_band_probability_tendsto_one μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg).squeeze tendsto_const_nhds _ (fun _ => measureReal_le_one)
  intro n
  apply measureReal_mono (μ := μ n)
  intro ω hω i j
  exact sqrt_band_of_variance_band (hω i j)

theorem selected_adaptive_threshold_band_probability_tendsto_one
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v C : ℝ} (hc : 0 < c) (hv : 0 < v) (hC : 0 ≤ C)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto (fun n => (μ n).real {ω | ∀ i j,
      C * Real.sqrt (v / 2) * loadingRate (p n) (T n) ≤ (G n).selectedAdaptiveThreshold (hM n) (g n) C ω i j ∧
      (G n).selectedAdaptiveThreshold (hM n) (g n) C ω i j ≤
        C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate (p n) (T n)}) atTop (𝓝 1) := by
  apply (selected_product_variance_band_probability_tendsto_one μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg).squeeze tendsto_const_nhds _ (fun _ => measureReal_le_one)
  intro n
  apply measureReal_mono (μ := μ n)
  intro ω hω
  exact (G n).selected_adaptive_threshold_band (hM n) (g n) hC ω hω

end FixedFactorSource
end
end PoetFormal
