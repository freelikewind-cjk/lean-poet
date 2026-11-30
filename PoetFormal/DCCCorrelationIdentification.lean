import PoetFormal.DCCCorrelationPopulation

/-! Reduction of second-stage parameter convergence to identification in the
stationary population criterion. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

theorem biasCorrelationPopulationRisk_exists_min :
    ∃ p : CorrelationQmlParam, ∀ q, biasCorrelationPopulationRisk p ≤ biasCorrelationPopulationRisk q := by
  obtain ⟨p,_,hp⟩ := (isCompact_univ : IsCompact (Set.univ : Set CorrelationQmlParam)).exists_isMinOn
    Set.univ_nonempty biasCorrelationPopulationRisk_continuous.continuousOn
  exact ⟨p,fun q => hp (Set.mem_univ q)⟩

set_option maxHeartbeats 650000 in
/-- Uniform convergence of the actual finite-data second-stage criterion,
including marginal estimation and estimation of the residual target. -/
theorem biasFittedCorrelationLoss_uniform_population (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω |
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (¬ ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) ∨
      ∃ p : CorrelationQmlParam, ε ≤ |L p-biasCorrelationPopulationRisk p|}) atTop (𝓝 0) := by
  let K := 8397312*correlationNormalizationConstant*192
  let τ := ε/3
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let L (n : ℕ) (ω : SeedPath 3) := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω)
    ω n (C n ω) (rate n)
  let A (n : ℕ) := {ω | (¬ ∃ p : CorrelationQmlParam, ∀ q, L n ω p ≤ L n ω q) ∨
    ∃ p : CorrelationQmlParam, τ ≤ |L n ω p-biasReferenceCorrelationLoss ω n p|}
  let E (n : ℕ) := {ω | ∃ p : CorrelationQmlParam,
    τ ≤ |biasStationaryCorrelationAverage p n ω-biasCorrelationPopulationRisk p|}
  have hA : Tendsto (fun n => biasPathLaw.real (A n)) atTop (𝓝 0) :=
    biasFittedCorrelationLoss_uniform_reference fit hMarginal C rate hC hr hRate hτ
  have hE : Tendsto (fun n => biasPathLaw.real (E n)) atTop (𝓝 0) :=
    biasStationaryCorrelationAverage_uniform hτ
  have hAE := hA.add hE
  rw [zero_add] at hAE
  have hInit : Tendsto (fun n : ℕ => K*(n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hAE
  filter_upwards [hInit (Iio_mem_nhds hτ)] with n hn
  refine (measureReal_mono (s₂ := A n ∪ E n) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  rcases hω with hω | ⟨p,hp⟩
  · exact Or.inl (Or.inl hω)
  by_contra! hNot
  let U := biasReferenceCorrelationLoss ω n p
  let V := biasStationaryCorrelationAverage p n ω
  let W := biasCorrelationPopulationRisk p
  have h1 : |L n ω p-U| < τ := lt_of_not_ge (fun h => hNot (Or.inl (Or.inr ⟨p,h⟩)))
  have h2 : |U-V| < τ := (biasReferenceCorrelationLoss_initialization_error p n ω).trans_lt hn
  have h3 : |V-W| < τ := lt_of_not_ge (fun h => hNot (Or.inr ⟨p,h⟩))
  have hh : |L n ω p-W| ≤ |L n ω p-U|+|U-V|+|V-W| := by
    rw [show L n ω p-W = ((L n ω p-U)+(U-V))+(V-W) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  change ε ≤ |L n ω p-W| at hp
  dsimp only [τ] at h1 h2 h3
  linarith only [h1,h2,h3,hh,hp]

theorem biasFittedCorrelationOptimizer_population_nearly_minimal (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω |
      ∃ q : CorrelationQmlParam, ε ≤ biasCorrelationPopulationRisk (select n ω)-
        biasCorrelationPopulationRisk q}) atTop (𝓝 0) := by
  have h := biasFittedCorrelationLoss_uniform_population fit hMarginal C rate hC hr hRate (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)) h
  rintro ω ⟨q,hq⟩
  let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
  let U := biasCorrelationPopulationRisk
  change (¬ ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) ∨ ∃ p : CorrelationQmlParam, ε/2 ≤ |L p-U p|
  by_cases hEx : ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q
  · right
    by_contra! hSmall
    have hMin : L (select n ω) ≤ L q := hSelect n ω hEx q
    have h₁ : -(ε/2) < L (select n ω)-U (select n ω) := (abs_lt.mp (hSmall (select n ω))).1
    have h₂ : L q-U q < ε/2 := (abs_lt.mp (hSmall q)).2
    change ε ≤ U (select n ω)-U q at hq
    linarith only [hMin,h₁,h₂,hq]
  · exact Or.inl hEx

def biasCorrelationEffectiveWeight (p : CorrelationQmlParam) : ℝ := p.val.1/(1-p.val.2)

theorem biasCorrelationEffectiveWeight_continuous : Continuous biasCorrelationEffectiveWeight := by
  unfold biasCorrelationEffectiveWeight
  have ha : Continuous (fun p : CorrelationQmlParam => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hb : Continuous (fun p : CorrelationQmlParam => p.val.2) := continuous_snd.comp continuous_subtype_val
  refine ha.div (continuous_const.sub hb) fun p => ?_
  have h := (correlationQmlParam_bounds p).2.2.2
  linarith

theorem biasCorrelationEffectiveWeight_bounds (p : CorrelationQmlParam) :
    0 ≤ biasCorrelationEffectiveWeight p ∧ biasCorrelationEffectiveWeight p ≤ 1 := by
  obtain ⟨ha,_,hab,hb⟩ := correlationQmlParam_bounds p
  have hp : 0 < 1-p.val.2 := by linarith only [hb]
  exact ⟨div_nonneg ha hp.le,(div_le_one hp).2 (by linarith only [hab])⟩

set_option maxHeartbeats 650000 in
/-- Identification of the effective weight is sufficient. Distinct joint
minimizers are allowed to share that weight. -/
theorem biasFittedCorrelationOptimizer_weight_tendsto (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q)
    {w : ℝ} (hIdentify : ∀ p, (∀ q, biasCorrelationPopulationRisk p ≤ biasCorrelationPopulationRisk q) →
      biasCorrelationEffectiveWeight p = w) :
    TendstoInMeasure biasPathLaw (fun n ω => biasCorrelationEffectiveWeight (select n ω)) atTop (fun _ => w) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let S := {p : CorrelationQmlParam | ε ≤ |biasCorrelationEffectiveWeight p-w|}
  by_cases hS : S.Nonempty
  · have hc : IsClosed S := isClosed_le continuous_const
      ((biasCorrelationEffectiveWeight_continuous.sub continuous_const).abs)
    have hCompact := isCompact_univ.of_isClosed_subset hc (Set.subset_univ _)
    obtain ⟨p,hp,hMin⟩ := hCompact.exists_isMinOn hS biasCorrelationPopulationRisk_continuous.continuousOn
    obtain ⟨q,hq⟩ := biasCorrelationPopulationRisk_exists_min
    let δ := biasCorrelationPopulationRisk p-biasCorrelationPopulationRisk q
    have hδ : 0 < δ := by
      by_contra! h
      have hl : biasCorrelationPopulationRisk p ≤ biasCorrelationPopulationRisk q := sub_nonpos.mp h
      have hw := hIdentify p (fun q' => hl.trans (hq q'))
      change ε ≤ |biasCorrelationEffectiveWeight p-w| at hp
      rw [hw,sub_self,abs_zero] at hp
      exact (not_le_of_gt hε) hp
    have h := biasFittedCorrelationOptimizer_population_nearly_minimal fit hMarginal C rate hC hr hRate
      select hSelect hδ
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)) h
    intro ω hw
    have hw' : select n ω ∈ S := by simpa only [S,Set.mem_setOf_eq,Real.norm_eq_abs] using hw
    exact ⟨q,sub_le_sub_right (hMin hw') _⟩
  · have he (n : ℕ) : {ω | ε ≤ ‖biasCorrelationEffectiveWeight (select n ω)-w‖} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω hw => ?_
      exact hS ⟨select n ω,by simpa only [S,Set.mem_setOf_eq,Real.norm_eq_abs] using hw⟩
    simp only [he,measureReal_empty]
    exact tendsto_const_nhds

/-- Population identification of the effective weight transfers the
one-step error lower bound to any actual second-stage global optimizer. -/
theorem biasFittedCorrelationOptimizer_terminal_risk (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q)
    {w : ℝ} (hIdentify : ∀ p, (∀ q, biasCorrelationPopulationRisk p ≤ biasCorrelationPopulationRisk q) →
      biasCorrelationEffectiveWeight p = w) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ biasPathLaw.real {ω | (1/16000 : ℝ) ≤
        ‖(biasSampleFittedDccBlock n (biasSampleFittedMarginalParameters fit n ω) ω
          (select n ω).val.1 (select n ω).val.2 (C n ω) (rate n) 1).covariance (n+1) -
          biasVaryingCovariance (↑(n+1) : ℤ) ω‖} := by
  obtain ⟨p,hp⟩ := biasCorrelationPopulationRisk_exists_min
  have hw := biasCorrelationEffectiveWeight_bounds p
  rw [hIdentify p hp] at hw
  have hW := biasFittedCorrelationOptimizer_weight_tendsto fit hMarginal C rate hC hr hRate select
    hSelect hIdentify
  refine biasSampleFittedDcc_terminal_risk_eventually_positive fit hMarginal
    (fun n ω => (select n ω).val.1) (fun n ω => (select n ω).val.2) C (fun _ _ => 1)
    rate (B := 3/4) (by norm_num) (by norm_num) hw.1 hw.2 hr hRate hC ?_ ?_ hW
  · intro n ω
    obtain ⟨ha,hb,hab,hB⟩ := correlationQmlParam_bounds (select n ω)
    exact ⟨ha,hb,hab.trans (by norm_num),hB,by norm_num⟩
  · intro _ _ i
    simp

end
end PoetFormal.DCC
