import PoetFormal.SelectionLossLower
import PoetFormal.SelectionNoUnderfit

/-! # Exact remaining source obligation for random-K consistency

The original model still has to prove the displayed noise tail tends to zero.
This is a reduction, not an unconditional proof of POET C.6.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix Topology
namespace PoetFormal.FixedFactorSource
noncomputable section
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem residual_sample_diagonal_tail_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ∃ i,
      ε < |sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n) ω i i|}) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨C, hC, htail⟩ := residual_products_uniform_isBigO μ G hp hT hgrowth (δ / 2) (by positivity)
    have hz : Tendsto (fun n => C * Real.sqrt (Real.log (p n) / T n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).const_mul C
    filter_upwards [htail, hz.eventually_le_const hε] with n hn hc
    have h : (μ n).real {ω | ∃ i,
        ε < |sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n) ω i i|} ≤ δ / 2 := by
      apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
        C * Real.sqrt (Real.log (p n) / T n) <
          |sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n) ω i j|}) ?_).trans hn
      rintro ω ⟨i, hi⟩
      exact ⟨i, i, hc.trans_lt hi⟩
    linarith

theorem selection_overfit_tendsto_of_noise_tail
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hnoise : Tendsto (fun n => (μ n).real {ω |
      (c / 16) * g n ≤ noiseSelectionScale ((G n).residuals ω)}) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {ω |
      K < (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ)})
      atTop (𝓝 0) := by
  have hdiag := residual_sample_diagonal_tail_tendsto μ G hp hT hgrowth (show 0 < c / 2 by positivity)
  have herr := residual_rows_mean_square_tendsto μ G hp hT hgrowth (show 0 < c / 8 by positivity)
  have hbound := (hdiag.add herr).add hnoise
  have hpen : Tendsto (fun n => (M : ℝ) * g n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hg.const_mul (M : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using hbound)
  filter_upwards [hpen.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn
  exact (G n).selected_count_overfit_source_tail (hM n) hKM hc (hpop n) hn

/-- Original IC formulas, both error directions, with the remaining noise tail explicit. -/
theorem selection_original_IC_consistency_of_noise_tail
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (hnoise : Tendsto (fun n => (μ n).real {ω |
      (c / 16) * g n ≤ noiseSelectionScale ((G n).residuals ω)}) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {ω |
      (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ) ≠ K})
      atTop (𝓝 0) := by
  have hu := selection_underfit_original_IC_tendsto μ G hM hKM hp hT hgrowth g hg
  have ho := selection_overfit_tendsto_of_noise_tail μ G hM hKM hp hT hgrowth hc hpop g
    (poet_penalties_asymptotic hp hT g hg).1 hnoise
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using hu.add ho)
  apply Eventually.of_forall
  intro n
  apply (measureReal_mono (μ := μ n) (s₂ :=
    {ω | (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ) < K} ∪
    {ω | K < (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ)}) ?_).trans
    (measureReal_union_le _ _)
  intro ω hω
  exact lt_or_gt_of_ne hω

end
end PoetFormal.FixedFactorSource
