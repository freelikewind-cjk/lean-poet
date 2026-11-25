import PoetFormal.ResidualFixedConfidence

/-! # A single fixed adaptive threshold for the actual selected estimator

The lower threshold dominates the sample covariance error with probability
tending to one. The multiplier is chosen before any failure probability.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal
noncomputable section

theorem uniformEntryFixedConfidence_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {a b : ℕ → ℕ} (bad : ∀ n, Set (Ω n))
    (X Y : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ) (rate : ℕ → ℝ)
    (heq : ∀ n ω, ω ∉ bad n → Y n ω = X n ω)
    (hbad : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0))
    (hX : UniformEntryFixedConfidence μ X rate) : UniformEntryFixedConfidence μ Y rate := by
  obtain ⟨C,hC,ht⟩ := hX
  refine ⟨C,hC,squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [zero_add] using hbad.add ht)⟩
  apply Eventually.of_forall
  intro n
  exact event_transfer_bound (μ n) (bad n)
    (fun ω => ∃ i j, C * rate n < |Y n ω i j|)
    (fun ω => ∃ i j, C * rate n < |X n ω i j|)
    (fun ω hω hY => by rwa [heq n ω hω] at hY)

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_residual_covariance_fixed_confidence
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    UniformEntryFixedConfidence μ (fun n => (G n).selectedResidualCovarianceError (hM n) (g n))
      (fun n => loadingRate (p n) (T n)) := by
  apply uniformEntryFixedConfidence_transfer μ (fun n => {ω | (G n).selectedCount (hM n) (g n) ω ≠ K})
    (fun n => (G n).fixedResidualCovarianceError) _ _ _
    (selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg)
    (residual_covariance_fixed_confidence μ G hp hT hgrowth)
  intro n ω hω
  have he : (pcaSelectedCount ((G n).observed ω) (hM n) (g n) : ℕ) = K := by
    simpa only [Set.mem_ofPred_eq,not_not,selectedCount,observed] using hω
  simp only [selectedResidualCovarianceError,fixedResidualCovarianceError,
    selectedPcaResidual_eq_of_count _ _ _ (G n).hKT he]

theorem selected_residual_threshold_events_probability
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
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω |
        (∀ i j, v / 2 ≤ (G n).selectedProductVariance (hM n) (g n) ω i j ∧
          (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1) ∧
        (∀ i j, |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j| ≤
          C * Real.sqrt (v / 2) * loadingRate (p n) (T n) / 2)}) atTop (𝓝 1) := by
  obtain ⟨B,hB,hfixed⟩ := selected_residual_covariance_fixed_confidence μ G hM hKM hp hT hgrowth hTp hc hpop g hg
  have hroot : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨2 * B / Real.sqrt (v / 2),by positivity,?_⟩
  intro C hC
  have hcoef := (div_le_iff₀ hroot).mp hC
  let good (n : ℕ) : Set (Ω n) := {ω |
    (∀ i j, v / 2 ≤ (G n).selectedProductVariance (hM n) (g n) ω i j ∧
      (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1) ∧
    (∀ i j, |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j| ≤
      C * Real.sqrt (v / 2) * loadingRate (p n) (T n) / 2)}
  have hm (n : ℕ) : MeasurableSet (good n) := by
    have he : MeasurableSet {ω | ∀ i j,
        |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j| ≤
          C * Real.sqrt (v / 2) * loadingRate (p n) (T n) / 2} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le ((((G n).selectedResidualCovarianceError_measurable (hM n) (g n)).eval
          (a := i)).eval (a := j)).norm measurable_const
    exact ((G n).selected_product_variance_band_measurable (hM n) (g n) (v / 2)
      (2 * S.residualFourth + 1)).inter he
  have hbad : Tendsto (fun n => (μ n).real (good n)ᶜ) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
      (by simpa only [zero_add] using
        (selected_product_variance_band_failure_tendsto_zero μ G hM hKM hp hT hgrowth hTp hc hv hpop hvar g hg).add hfixed)
    apply Eventually.of_forall
    intro n
    let A := {ω | ∃ i j, (G n).selectedProductVariance (hM n) (g n) ω i j < v / 2 ∨
      2 * S.residualFourth + 1 < (G n).selectedProductVariance (hM n) (g n) ω i j}
    let D := {ω | ∃ i j, B * loadingRate (p n) (T n) <
      |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j|}
    apply (measureReal_mono (μ := μ n) (s₂ := A ∪ D) ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_contra hnot
    simp only [A,D,Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hnot
    apply hω
    refine ⟨hnot.1,fun i j => ?_⟩
    have hh := mul_le_mul_of_nonneg_right hcoef (loadingRate_nonneg (p n) (T n))
    exact (hnot.2 i j).trans (by nlinarith only [hh])
  have he n : (μ n).real (good n) = 1 - (μ n).real (good n)ᶜ := by
    have h := measureReal_compl (hm n) (μ := μ n)
    simp at h
    linarith
  change Tendsto (fun n => (μ n).real (good n)) atTop (𝓝 1)
  simp_rw [he]
  simpa only [sub_zero] using tendsto_const_nhds.sub hbad

end FixedFactorSource
end
end PoetFormal
