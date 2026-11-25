import PoetFormal.POETPrecision

/-! # All three original Theorem 3.2 rates for one actual POET estimator

The precision part is conditional on the complete sparse rate tending to
zero; that condition is not imposed on the two covariance bounds. A common
fixed threshold multiplier serves all conclusions. The population target
equals the actual covariance under observed_population_covariance's explicit
zero-factor-mean premise; no stronger mean convention is hidden here.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix BigOperators
namespace PoetFormal.FixedFactorSource
noncomputable section
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

def POETTheorem32Conclusion
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ) (rate : ℕ → ℝ) : Prop :=
  UniformEntryBigO μ (fun n => (G n).selectedPOETCovarianceError (hM n) (g n) C s)
    (fun n => loadingRate (p n) (T n)) ∧
  IsBigOInProbability μ (fun n => (G n).selectedRelativeCovarianceError (hM n) (g n) C s)
    (fun n => Real.sqrt (p n) * Real.log (p n) / T n + rate n) ∧
  (Tendsto rate atTop (𝓝 0) →
    Tendsto (fun n => (μ n).real {ω | ¬ IsUnit ((G n).selectedPOETCovariance (hM n) (g n) C s ω)})
      atTop (𝓝 0) ∧
    IsBigOInProbability μ (fun n => (G n).selectedPOETInverseError (hM n) (g n) C s) rate ∧
    ConvergesToZeroInProbability μ (fun n => (G n).selectedPOETInverseError (hM n) (g n) C s))

theorem selected_POET_theorem_3_2_approximate_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v q : ℝ} (hc : 0 < c) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (m : ℕ → ℝ) (hm0 : ∀ n, 0 ≤ m n)
    (hm : ∀ n i, ∑ j, |processPopulationSecondMoment (μ n) (G n).Z (G n).u i j| ^ q ≤ m n)
    {κ : ℝ} (hκ : 0 < κ)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      POETTheorem32Conclusion μ G hM g C s (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) := by
  obtain ⟨A,hA,hrel⟩ := selected_POET_relative_covariance_approximate_sparse μ G hM hKM hp hT hgrowth hTp
    hc hv hq0 hq1 hpop hvar g hg m hm0 hm hκ hNc hs
  by_cases hr : Tendsto (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) atTop (𝓝 0)
  · obtain ⟨B,hB,hprec⟩ := selected_POET_precision_approximate_sparse μ G hM hKM hp hT hgrowth hTp
      hc hv hq0 hq1 hpop hvar g hg m hm0 hm hκ hNc hr hs
    refine ⟨max A B, hA.trans_le (le_max_left _ _), fun C hC => ?_⟩
    have hCA := (le_max_left A B).trans hC
    have hCB := (le_max_right A B).trans hC
    exact ⟨(selected_POET_covariance_entries_isBigO_and_consistent μ G hM hKM hp hT hgrowth hTp
      hc hpop g hg (hA.trans_le hCA).le hs).1, hrel C hCA, fun _ => hprec C hCB⟩
  · refine ⟨A,hA,fun C hC => ?_⟩
    exact ⟨(selected_POET_covariance_entries_isBigO_and_consistent μ G hM hKM hp hT hgrowth hTp
      hc hpop g hg (hA.trans_le hC).le hs).1, hrel C hC, fun hh => (hr hh).elim⟩

theorem selected_POET_theorem_3_2_exact_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (k : ℕ → ℕ)
    (hk : ∀ n i, (Finset.univ.filter fun j =>
      processPopulationSecondMoment (μ n) (G n).Z (G n).u i j ≠ 0).card ≤ k n)
    {κ : ℝ} (hκ : 0 < κ)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      POETTheorem32Conclusion μ G hM g C s (fun n => (k n : ℝ) * loadingRate (p n) (T n)) := by
  obtain ⟨A,hA,hrel⟩ := selected_POET_relative_covariance_exact_sparse μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg k hk hκ hNc hs
  by_cases hr : Tendsto (fun n => (k n : ℝ) * loadingRate (p n) (T n)) atTop (𝓝 0)
  · obtain ⟨B,hB,hprec⟩ := selected_POET_precision_exact_sparse μ G hM hKM hp hT hgrowth hTp
      hc hv hpop hvar g hg k hk hκ hNc hr hs
    refine ⟨max A B, hA.trans_le (le_max_left _ _), fun C hC => ?_⟩
    have hCA := (le_max_left A B).trans hC
    have hCB := (le_max_right A B).trans hC
    exact ⟨(selected_POET_covariance_entries_isBigO_and_consistent μ G hM hKM hp hT hgrowth hTp
      hc hpop g hg (hA.trans_le hCA).le hs).1, hrel C hCA, fun _ => hprec C hCB⟩
  · refine ⟨A,hA,fun C hC => ?_⟩
    exact ⟨(selected_POET_covariance_entries_isBigO_and_consistent μ G hM hKM hp hT hgrowth hTp
      hc hpop g hg (hA.trans_le hC).le hs).1, hrel C hC, fun hh => (hr hh).elim⟩

end
end PoetFormal.FixedFactorSource
