import PoetFormal.ResidualRecoverySource

/-! # C.11 mean-square residual recovery at fixed true K

The row error is computed from the actual PCA residual. This closes the
mean-square part at fixed K, not the max-over-time statement or random K.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

def residualRowRateConstant (K : ℕ) (C L E A : ℝ) : ℝ :=
  3 * ((K : ℝ) ^ 2 * L ^ 2 + (K : ℝ) ^ 3 * C ^ 2 * loadingAlignmentBound K ^ 2 * E +
    2 * (K : ℝ) ^ 4 * C ^ 2 * A ^ 2) + 1

theorem residual_row_radius_rate_bound {p T K : ℕ} {C L E A : ℝ}
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hp : 1 ≤ Real.log (p : ℝ)) :
    residualRowRadius K C (L * loadingRate p T) (E * factorMeanRate p T)
      (A * alignmentRate p T) ≤ residualRowRateConstant K C L E A * loadingRate p T ^ 2 := by
  have he := mul_le_mul_of_nonneg_left (factorMeanRate_le_loadingRate_sq (T := T) hp) hE
  have ha := mul_le_mul_of_nonneg_left (alignmentRate_le_loadingRate (T := T) hp) hA
  have ha2 := pow_le_pow_left₀ (show 0 ≤ A * alignmentRate p T by unfold alignmentRate; positivity) ha 2
  have hm1 := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (K : ℝ) ^ 3 * C ^ 2 * loadingAlignmentBound K ^ 2 by positivity)
  have hm2 := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 2 * (K : ℝ) ^ 4 * C ^ 2 by positivity)
  unfold residualRowRadius residualRowRateConstant
  nlinarith only [hm1, hm2, sq_nonneg (loadingRate p T)]

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem residual_rows_mean_square_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | ∃ i, C * loadingRate (p n) (T n) ^ 2 < (G n).residualRowError ω i} ≤ δ := by
  intro δ hδ
  obtain ⟨D, hD, hgram⟩ := factor_gram_error_isBigO μ G (δ / 4) (by positivity)
  obtain ⟨E, hE, hmean⟩ := mean_error_isBigO μ G hp hT (δ / 4) (by positivity)
  obtain ⟨L, hL, hload⟩ := loading_entries_isBigO μ G hp hT hgrowth (δ / 4) (by positivity)
  obtain ⟨A, hA, halign⟩ := alignment_error_isBigO μ G hp hT (δ / 4) (by positivity)
  refine ⟨residualRowRateConstant K S.C L E A, by unfold residualRowRateConstant; positivity, ?_⟩
  have hd : Tendsto (fun n => D * (1 / Real.sqrt (T n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (inverse_sqrt_tendsto_zero hT).const_mul D
  have he : Tendsto (fun n => E * factorMeanRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (factorMeanRate_tendsto_zero hp hT).const_mul E
  have hlog : Tendsto (fun n => Real.log (p n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  filter_upwards [hgram, hmean, hload, halign,
    hd.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    he.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hlog.eventually (eventually_ge_atTop 1)] with n hd' he' hl' ha' hdsmall hesmall hlog'
  have hg : (μ n).real {ω | 1 / 2 < |(G n).factorGramError ω|} ≤ δ / 4 :=
    (measureReal_mono (μ := μ n) (fun _ hω => hdsmall.trans_lt hω)).trans hd'
  have ht := (G n).residual_row_error_tail
    (l := L * loadingRate (p n) (T n)) (e := E * factorMeanRate (p n) (T n))
    (a := A * alignmentRate (p n) (T n)) (by unfold factorMeanRate; positivity) hesmall
  have hrad := residual_row_radius_rate_bound (T := T n) (K := K) (C := S.C) (L := L) hE.le hA.le hlog'
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i,
    residualRowRadius K S.C (L * loadingRate (p n) (T n)) (E * factorMeanRate (p n) (T n))
      (A * alignmentRate (p n) (T n)) < (G n).residualRowError ω i}) ?_).trans
    (ht.trans (by linarith))
  rintro ω ⟨i, hi⟩
  exact ⟨i, hrad.trans_lt hi⟩

theorem residual_rows_mean_square_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ∃ i, ε < (G n).residualRowError ω i}) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate, add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨C, hC, htail⟩ := residual_rows_mean_square_isBigO μ G hp hT hgrowth (δ / 2) (by positivity)
    have hz : Tendsto (fun n => C * loadingRate (p n) (T n) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (hr.pow 2).const_mul C
    filter_upwards [htail, hz.eventually_le_const hε] with n hn hc
    have h : (μ n).real {ω | ∃ i, ε < (G n).residualRowError ω i} ≤ δ / 2 := by
      apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i,
        C * loadingRate (p n) (T n) ^ 2 < (G n).residualRowError ω i}) ?_).trans hn
      rintro ω ⟨i, hi⟩
      exact ⟨i, hc.trans_lt hi⟩
    linarith

end FixedFactorSource
end
end PoetFormal
