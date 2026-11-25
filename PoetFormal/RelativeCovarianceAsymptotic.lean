import PoetFormal.RelativeCovarianceRates

/-! # Combining the selected-count, loading, alignment, and residual events

This intermediate transfer theorem keeps the residual rate explicit. The final
source endpoints in POETRelative discharge it using the adaptive estimator.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal.FixedFactorSource
noncomputable section

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_relative_covariance_transfer
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (C : ℝ) (s : ℝ → ℝ → ℝ) {κ D : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D)
    (hcoerce : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (rate : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ rate n)
    (habsorb : ∀ᶠ n in atTop, loadingRate (p n) (T n) ≤ D * rate n)
    (hres : IsBigOInProbability μ
      (fun n => (G n).selectedResidualOperatorError (hM n) (g n) C s) rate) :
    IsBigOInProbability μ (fun n => (G n).selectedRelativeCovarianceError (hM n) (g n) C s)
      (fun n => relativeSignalRate (p n) (T n) + rate n) := by
  intro δ hδ
  obtain ⟨L,hL,hl⟩ := loading_max_error_isBigO μ G hp hT hgrowth (δ / 4) (by positivity)
  obtain ⟨A,hA,ha⟩ := alignment_error_isBigO μ G hp hT (δ / 4) (by positivity)
  obtain ⟨R,hR,hr⟩ := hres (δ / 4) (by positivity)
  have hcount := (selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg).eventually_le_const
    (show 0 < δ / 4 by positivity)
  have hsmall : ∀ᶠ n in atTop, A * alignmentRate (p n) (T n) ≤ 1 := by
    have ht := (alignmentRate_tendsto_zero hp hT).const_mul A
    simp only [mul_zero] at ht
    exact ht.eventually_le_const zero_lt_one
  have hlog : Tendsto (fun n => Real.log (p n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  refine ⟨relativeRateConstant κ L A R D, relativeRateConstant_pos hκ hL.le hA.le hR.le hD, ?_⟩
  filter_upwards [hl, ha, hr, hcount, hsmall, habsorb,
    hlog.eventually (eventually_ge_atTop 1)] with n hl' ha' hr' hc' hs' hab' hlog'
  have hrad := relative_covariance_radius_rate (G n).hp hlog' hκ hL.le hA.le hR.le hD (hr0 n) hab'
  have htail := (G n).selected_relative_covariance_tail (hM n) (g n) C s (r := R * rate n) hκ (hcoerce n)
    (mul_nonneg hL.le (loadingRate_nonneg (p n) (T n))) hs'
  have hcount' : (μ n).real {ω | (G n).selectedCount (hM n) (g n) ω ≠ K} ≤ δ / 4 := hc'
  calc
    _ ≤ (μ n).real {ω | relativeCovarianceRadius (p n) κ (L * loadingRate (p n) (T n))
        (A * alignmentRate (p n) (T n)) (R * rate n) <
          |(G n).selectedRelativeCovarianceError (hM n) (g n) C s ω|} :=
      measureReal_mono (μ := μ n) (fun _ hω => lt_of_le_of_lt hrad hω)
    _ ≤ _ := htail.trans (by linarith only [hcount', hl', ha', hr'])

end
end PoetFormal.FixedFactorSource
