import PoetFormal.POETPrecisionEvents
import PoetFormal.POETRelative

/-! # Joint singularity and full-precision rate from actual source events -/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal
noncomputable section

theorem joint_tail_rate_conclusions {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (bad : ∀ n, Set (Ω n)) (Z : ∀ n, Ω n → ℝ) (rate : ℕ → ℝ)
    (hr : Tendsto rate atTop (𝓝 0))
    (hj : ∀ δ : ℝ, 0 < δ → ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | ω ∈ bad n ∨ H * rate n < |Z n ω|} ≤ δ) :
    Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0) ∧
      IsBigOInProbability μ Z rate ∧ ConvergesToZeroInProbability μ Z := by
  refine ⟨?_, ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
    · intro δ hδ
      obtain ⟨H,_,ht⟩ := hj (δ / 2) (by positivity)
      filter_upwards [ht] with n hn
      have hh := (measureReal_mono (μ := μ n) (fun _ hω => Or.inl hω)).trans hn
      linarith only [hh, hδ]
  · intro δ hδ
    obtain ⟨H,hH,ht⟩ := hj δ hδ
    refine ⟨H,hH,?_⟩
    filter_upwards [ht] with n hn
    exact (measureReal_mono (μ := μ n) (fun _ hω => Or.inr hω)).trans hn
  · intro ε hε
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
    · intro δ hδ
      obtain ⟨H,_,ht⟩ := hj (δ / 2) (by positivity)
      have hsmall : ∀ᶠ n in atTop, H * rate n ≤ ε := by
        have hh := hr.const_mul H
        simp only [mul_zero] at hh
        exact hh.eventually_le_const hε
      filter_upwards [ht,hsmall] with n hn hs
      have hh := (measureReal_mono (μ := μ n) (s₁ := {ω | ε < |Z n ω|})
        (fun _ hω => Or.inr (hs.trans_lt hω))).trans hn
      linarith only [hh, hδ]

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_full_precision_transfer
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
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (rate : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ rate n) (hrate : Tendsto rate atTop (𝓝 0))
    (habsorb : ∀ᶠ n in atTop, loadingRate (p n) (T n) ≤ D * rate n)
    (hres : IsBigOInProbability μ
      (fun n => (G n).selectedResidualOperatorError (hM n) (g n) C s) rate) :
    Tendsto (fun n => (μ n).real {ω | ¬ IsUnit ((G n).selectedPOETCovariance (hM n) (g n) C s ω)})
      atTop (𝓝 0) ∧
    IsBigOInProbability μ (fun n => (G n).selectedPOETInverseError (hM n) (g n) C s) rate ∧
    ConvergesToZeroInProbability μ (fun n => (G n).selectedPOETInverseError (hM n) (g n) C s) := by
  apply joint_tail_rate_conclusions μ _ _ rate hrate
  intro δ hδ
  obtain ⟨L,hL,hl⟩ := loading_max_error_isBigO μ G hp hT hgrowth (δ / 5) (by positivity)
  obtain ⟨A,hA,ha⟩ := alignment_error_isBigO μ G hp hT (δ / 5) (by positivity)
  obtain ⟨R,hR,hr⟩ := hres (δ / 5) (by positivity)
  have hcount := (selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg).eventually_le_const
    (show 0 < δ / 5 by positivity)
  have hw : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate, add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  have hls := hw.const_mul L
  have has := (alignmentRate_tendsto_zero hp hT).const_mul A
  have hrs := hrate.const_mul R
  simp only [mul_zero] at hls has hrs
  have hlog : Tendsto (fun n => Real.log (p n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  let H := S.precisionRadius K κ (L * D) (A * D) R + 1
  have hH : 0 < H := by
    have hh := S.precisionRadius_nonneg K hκ (mul_nonneg hL.le hD) (mul_nonneg hA.le hD) hR.le
    dsimp [H]
    linarith
  refine ⟨H,hH,?_⟩
  filter_upwards [hl,ha,hr,hcount,habsorb,hlog.eventually (eventually_ge_atTop 1),
    hls.eventually_le_const zero_lt_one,has.eventually_le_const zero_lt_one,
    hrs.eventually_le_const (half_pos hκ),hrs.eventually_le_const zero_lt_one,
    S.large_dimension_eventually hp,
    (S.spectralFailure_tendsto K hT).eventually_le_const (show 0 < δ / 5 by positivity)]
      with n hl' ha' hr' hc' hab' hlog' hl1 ha1 hrκ hr1 hlarge hspec
  have hrad : S.precisionRadius K κ (L * loadingRate (p n) (T n))
      (A * alignmentRate (p n) (T n)) (R * rate n) ≤ H * rate n := by
    have hlb : L * loadingRate (p n) (T n) ≤ (L * D) * rate n := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hab' hL.le
    have hab : A * alignmentRate (p n) (T n) ≤ (A * D) * rate n := by
      have hh := (alignmentRate_le_loadingRate (T := T n) hlog').trans hab'
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hA.le
    calc
      _ ≤ S.precisionRadius K κ ((L * D) * rate n) ((A * D) * rate n) (R * rate n) :=
        S.precisionRadius_mono K hκ hlb hab le_rfl
      _ = S.precisionRadius K κ (L * D) (A * D) R * rate n := S.precisionRadius_scale K κ _ _ _ _
      _ ≤ _ := by dsimp [H]; nlinarith only [hr0 n]
  have ht := (G n).selected_full_precision_joint_tail (hM n) (g n) C s hκ (hNc n)
    (mul_nonneg hL.le (loadingRate_nonneg (p n) (T n))) hl1
    (show 0 ≤ A * alignmentRate (p n) (T n) by unfold alignmentRate; positivity) ha1 hrκ hr1 hlarge
  have hc'' : (μ n).real {ω | (G n).selectedCount (hM n) (g n) ω ≠ K} ≤ δ / 5 := hc'
  apply (measureReal_mono (μ := μ n) (s₂ := {ω |
    ¬ IsUnit ((G n).selectedPOETCovariance (hM n) (g n) C s ω) ∨
      S.precisionRadius K κ (L * loadingRate (p n) (T n)) (A * alignmentRate (p n) (T n)) (R * rate n) <
        |(G n).selectedPOETInverseError (hM n) (g n) C s ω|}) ?_).trans
      (ht.trans (by linarith only [hc'',hl',ha',hr',hspec]))
  intro ω hω
  exact hω.elim Or.inl (fun he => Or.inr (hrad.trans_lt he))

end FixedFactorSource
end
end PoetFormal
