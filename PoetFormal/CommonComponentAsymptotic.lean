import PoetFormal.CommonComponentSource
import PoetFormal.CommonComponentRates

/-! # Corollary 3.1 at fixed true dimension, from the primitive source -/
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace PoetFormal.FixedFactorSource
noncomputable section
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem common_entries_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n => (G n).commonError)
      (fun n => commonComponentRate (p n) (T n) S.rf) := by
  intro δ hδ
  obtain ⟨L,hL,hload⟩ := loading_entries_isBigO μ G hp hT hgrowth (δ / 4) (by positivity)
  obtain ⟨E,hE,hfactor⟩ := uniform_error_isBigO_original_rate μ G hp hT (δ / 4) (by positivity)
  obtain ⟨A,hA,halign⟩ := alignment_error_isBigO μ G hp hT (δ / 4) (by positivity)
  obtain ⟨F,hF,hmax⟩ := factor_maximum_isBigO μ G hT (δ / 4) (by positivity)
  have hC := S.hC
  refine ⟨commonComponentRateConstant K S.C L E A F,
    by unfold commonComponentRateConstant; positivity, ?_⟩
  have hw : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate, add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  have hl : Tendsto (fun n => L * loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hw.const_mul L
  have ha : Tendsto (fun n => A * alignmentRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (alignmentRate_tendsto_zero hp hT).const_mul A
  have hlogp := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  have hlogT := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT)
  filter_upwards [hload,hfactor,halign,hmax,
    hl.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    ha.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hlogp.eventually (eventually_ge_atTop 1), hlogT.eventually (eventually_ge_atTop 1),
    factorMaximumRate_eventually_le_power hT S.rf (by norm_num : (0 : ℝ) < 1 / 4)]
    with n hl' he' ha' hf' hlsmall hasmall hlp hlt hft
  have hf1 : 1 ≤ factorMaximumRate (T n) S.rf := Real.one_le_rpow hlt (inv_nonneg.mpr S.hrf.le)
  have hrad := common_component_radius_rate_bound (K := K) S.hC hL.le hE.le hA.le hF.le hlp hf1 hft
  have ht := (G n).common_entry_error_tail
    (l := L * loadingRate (p n) (T n))
    (e := E * (1 / Real.sqrt (T n : ℝ) + (T n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p n : ℝ)))
    (a := A * alignmentRate (p n) (T n)) (f := F * factorMaximumRate (T n) S.rf)
    (mul_nonneg hL.le (loadingRate_nonneg _ _)) (by positivity)
    (by unfold alignmentRate; positivity) hlsmall hasmall
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i t,
    commonComponentRadius K S.C (L * loadingRate (p n) (T n))
      (E * (1 / Real.sqrt (T n : ℝ) + (T n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p n : ℝ)))
      (A * alignmentRate (p n) (T n)) (F * factorMaximumRate (T n) S.rf) <
        |(G n).commonError ω i t|}) ?_).trans (ht.trans (by linarith))
  rintro ω ⟨i,t,hit⟩
  exact ⟨i,t,hrad.trans_lt hit⟩

end
end PoetFormal.FixedFactorSource
