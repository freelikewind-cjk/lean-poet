import PoetFormal.NoiseLogAsymptotic

/-! # Actual noise is negligible relative to the original factor-selection penalties

The two dimension regimes exhaust the original T = o(p²) growth condition.
The result retains the jointly stationary, alpha-mixing source model.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix Topology
namespace PoetFormal.FixedFactorSource
noncomputable section
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem noise_original_IC_comparable_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | max (p n) (T n) ≤ min (p n) (T n) ^ 2 ∧
      ε * g n ≤ noiseSelectionScale ((G n).residuals ω)}) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => min (p n) (T n)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hp.eventually_ge_atTop b,hT.eventually_ge_atTop b] with n hn ht
    exact le_min hn ht
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (noiseLogFailure_tendsto S hm)
  filter_upwards [(noiseLogOrder_tendsto hm).eventually_ge_atTop (S.N ^ 2),
    noiseLogThreshold_original_IC_eventually S hp hT g hg hε] with n hgate hthreshold
  by_cases hcmp : max (p n) (T n) ≤ min (p n) (T n) ^ 2
  · exact (measureReal_mono (μ := μ n) (fun _ h => hthreshold.trans h.2)).trans
      ((G n).noise_scale_logarithmic_tail hcmp hgate)
  · simp only [hcmp, false_and, Set.ofPred_false, measureReal_empty]
    have hM := (G n).fluctuation_budget_nonneg
    unfold noiseLogFailure
    positivity

/-- No spectral tail or estimator-rate hypothesis remains in this statement. -/
theorem noise_original_IC_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ε * g n ≤ noiseSelectionScale ((G n).residuals ω)})
      atTop (𝓝 0) := by
  have hlarge := noise_original_IC_large_dimension_tendsto μ G hp hT g hg hε
  have hcmp := noise_original_IC_comparable_tendsto μ G hp hT g hg hε
  have hdim : ∀ᶠ n in atTop, T n ≤ p n ^ 2 := by
    filter_upwards [hTp.bound (by norm_num : (0 : ℝ) < 1)] with n hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (T n) : (0 : ℝ) ≤ T n),
      abs_of_nonneg (sq_nonneg (p n : ℝ)),one_mul] at hn
    exact_mod_cast hn
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using hlarge.add hcmp)
  filter_upwards [hdim] with n hn
  apply (measureReal_mono (μ := μ n) (s₂ :=
    {ω | T n ^ 2 ≤ p n ∧ ε * g n ≤ noiseSelectionScale ((G n).residuals ω)} ∪
    {ω | max (p n) (T n) ≤ min (p n) (T n) ^ 2 ∧
      ε * g n ≤ noiseSelectionScale ((G n).residuals ω)}) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hl : T n ^ 2 ≤ p n
  · exact Or.inl ⟨hl,hω⟩
  · refine Or.inr ⟨?_,hω⟩
    rcases le_total (p n) (T n) with h | h
    · simpa only [max_eq_right h,min_eq_left h] using hn
    · simp only [max_eq_left h,min_eq_right h]
      omega

/-- Consistency of the actual original-IC selector from source assumptions and
the original growth conditions, including selection in both directions. -/
theorem selection_original_IC_consistency
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    {M : ℕ} (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto (fun n => (μ n).real {ω |
      (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ) ≠ K})
      atTop (𝓝 0) := by
  exact selection_original_IC_consistency_of_noise_tail μ G hM hKM hp hT hgrowth hc hpop g hg
    (noise_original_IC_tendsto μ G hp hT hTp g hg (show 0 < c / 16 by positivity))

end
end PoetFormal.FixedFactorSource
