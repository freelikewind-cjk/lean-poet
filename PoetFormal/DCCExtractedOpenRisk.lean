import PoetFormal.DCCExtractedOpenRefit

/-! The full-parameter late-date lower bound with actual fitted marginal
QML on finite residual samples whose probability spaces can vary with T. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace PoetFormal.DCC

noncomputable section

private theorem biasMarginalRisk_gap (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    ∃ η > (0 : ℝ), ∀ θ : MarginalQmlParam, r ≤ dist θ trueMarginalQmlParam →
      η ≤ biasMarginalQmlPopulationRisk i θ-biasMarginalQmlPopulationRisk i trueMarginalQmlParam := by
  let S := {θ : MarginalQmlParam | r ≤ dist θ trueMarginalQmlParam}
  by_cases hS : S.Nonempty
  · have hClosed : IsClosed S := isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hCompact := isCompact_univ.of_isClosed_subset hClosed (Set.subset_univ _)
    obtain ⟨θ₀,hθ₀,hMin⟩ := hCompact.exists_isMinOn hS (biasMarginalQmlPopulationRisk_continuous i).continuousOn
    have hPos : biasMarginalQmlPopulationRisk i trueMarginalQmlParam < biasMarginalQmlPopulationRisk i θ₀ := by
      by_contra! h
      have he := biasMarginalQmlPopulationRisk_unique i θ₀ h
      have hh : r ≤ dist θ₀ trueMarginalQmlParam := hθ₀
      rw [he,dist_self] at hh
      exact (not_le_of_gt hr) hh
    exact ⟨_,sub_pos.mpr hPos,fun θ hθ => sub_le_sub_right (hMin hθ) _⟩
  · exact ⟨1,by norm_num,fun θ hθ => (hS ⟨θ,hθ⟩).elim⟩

set_option maxHeartbeats 900000 in
/-- Uniform conditional consistency of the two explicitly refitted
marginal parameters, with no common ambient sample space required. -/
theorem biasExtractedMarginalDistance_tendsto_of_true_comparison
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (path : ∀ n, Ω n → SeedPath 3) (hLaw : ∀ n, MeasurePreserving (path n) (μ n) biasPathLaw)
    (fit : BiasMarginalFit) (hFit : ∀ i n (z : ℕ → ℝ),
      marginalQmlLoss (fit i n (fun j => z j.val)) z n ≤ marginalQmlLoss trueMarginalQmlParam z n)
    (x : ∀ n, Ω n → Fin n → Fin 2 → ℝ) (ε : ∀ n, Ω n → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hData : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path n ω) i| ≤ ε n ω)
    (hErr : ∀ δ > (0 : ℝ), Tendsto (fun n => (μ n).real {ω | δ ≤ ε n ω}) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (μ n).real {ω | r ≤ biasFittedMarginalDistance
      (extractedResidualMarginalParameters fit (x n ω))}) atTop (𝓝 0) := by
  let θ (n : ℕ) (ω : Ω n) := extractedResidualMarginalParameters fit (x n ω)
  have hOne (i : Fin 2) : Tendsto (fun n => (μ n).real {ω | r ≤ dist (θ n ω i) trueMarginalQmlParam}) atTop (𝓝 0) := by
    obtain ⟨η,hη,hGap⟩ := biasMarginalRisk_gap i hr
    let u := η/8
    let v := min (1/2 : ℝ) (u/176)
    have hu : 0 < u := by dsimp [u]; positivity
    have hv : 0 < v := lt_min (by norm_num) (by positivity)
    let A (n : ℕ) : Set (SeedPath 3) := {ω | ∃ p : MarginalQmlParam,
      u ≤ |biasMarginalQmlStationaryAverage i p n ω-biasMarginalQmlPopulationRisk i p|}
    have hA : Tendsto (fun n => biasPathLaw.real (A n)) atTop (𝓝 0) :=
      biasMarginalQmlStationaryAverage_uniform i (biasMarginalQmlStationaryAverage_tendsto i) hu
    have hE := hA.add (hErr v hv)
    rw [add_zero] at hE
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hE
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (216 : ℝ)) (Iio_mem_nhds hu)] with n hn
    let E : Set (Ω n) := {ω | v ≤ ε n ω}
    refine (measureReal_mono (s₂ := (path n) ⁻¹' A n ∪ E) ?_ (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_preimage_le (hLaw n) (A n)) le_rfl))
    intro ω hω
    by_contra hBad
    have hvε : ε n ω < v := lt_of_not_ge fun h => hBad (Or.inr h)
    have hεHalf : ε n ω ≤ 1/2 := hvε.le.trans (min_le_left _ _)
    have hεu : 176*ε n ω ≤ u := by
      have h := hvε.le.trans (min_le_right (1/2 : ℝ) (u/176))
      linarith only [h]
    let X (j : ℕ) := finiteResidualPairPath (x n ω) ((j : ℤ)+1) i
    let y (t : ℤ) := biasVaryingReturn t (path n ω) i
    let Y (j : ℕ) := y ((j : ℤ)+1)
    let θhat := θ n ω i
    have hX (j : ℕ) (hj : j < n) : X j = x n ω ⟨j,hj⟩ i := by
      unfold X finiteResidualPairPath
      rw [dite_eq_left (show (0 : ℤ) < (j : ℤ)+1 ∧ (j : ℤ)+1 ≤ (n : ℤ) by omega)]
      simp
    have hXY (j : ℕ) (hj : j < n) : |X j-Y j| ≤ ε n ω := by
      rw [hX j hj]
      exact hData n ω ⟨j,hj⟩ i
    have hY (j : ℕ) : |Y j| ≤ 3/2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs]
      exact (biasVaryingReturn_sq_le_two i (path n ω) _).trans (by norm_num)
    have hX₂ (j : ℕ) (hj : j < n) : |X j| ≤ 2 := by
      have h := abs_sub_le (X j) (Y j) 0
      simp only [sub_zero] at h
      linarith only [h,hXY j hj,hY j,hεHalf]
    have hArg : (fun j : Fin n => X j.val) = fun j => x n ω j i := by
      funext j
      exact hX j.val j.isLt
    have hOpt : marginalQmlLoss θhat X n ≤ marginalQmlLoss trueMarginalQmlParam X n := by
      have h := hFit i n X
      rwa [hArg] at h
    have hApprox := marginalQmlMinimizer_true_loss_error (hε n ω) hX₂
      (fun j _ => (hY j).trans (by norm_num)) (fun j _ => biasVaryingReturn_sq_le_two i (path n ω) _)
      hXY θhat trueMarginalQmlParam hOpt
    let F := biasMarginalQmlPopulationRisk i
    let S (p : MarginalQmlParam) := biasMarginalQmlStationaryAverage i p n (path n ω)
    have hInit (p : MarginalQmlParam) : |marginalQmlLoss p Y n-S p| ≤ 216/(n : ℝ) :=
      marginalQmlLoss_initialization_error p y (biasVaryingReturn_sq_le_two i (path n ω)) n
    have hU (p : MarginalQmlParam) : |S p-F p| < u :=
      lt_of_not_ge fun h => hBad (Or.inl ⟨p,h⟩)
    have hPopulation := hGap θhat hω
    change η ≤ F θhat-F trueMarginalQmlParam at hPopulation
    change 216/(n : ℝ) < u at hn
    linarith only [hPopulation,hn,hεu,hApprox,(abs_lt.mp (hU θhat)).1,
      (abs_lt.mp (hU trueMarginalQmlParam)).2,(abs_le.mp (hInit θhat)).1,
      (abs_le.mp (hInit trueMarginalQmlParam)).2,show u = η/8 from rfl,hη]
  have hSum := (hOne 0).add (hOne 1)
  rw [add_zero] at hSum
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSum
  refine Eventually.of_forall fun n => (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  change r ≤ max (dist (θ n ω 0) trueMarginalQmlParam) (dist (θ n ω 1) trueMarginalQmlParam) at hω
  exact le_max_iff.mp hω

theorem biasExtractedMarginalDistance_tail_tendsto_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (path : ∀ n, Ω n → SeedPath 3) (hLaw : ∀ n, MeasurePreserving (path n) (μ n) biasPathLaw)
    (fit : BiasMarginalFit) (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (x : ∀ n, Ω n → Fin n → Fin 2 → ℝ) (ε : ∀ n, Ω n → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hData : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path n ω) i| ≤ ε n ω)
    (hErr : ∀ δ > (0 : ℝ), Tendsto (fun n => (μ n).real {ω | δ ≤ ε n ω}) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (μ n).real {ω | r ≤ biasFittedMarginalDistance
      (extractedResidualMarginalParameters fit (x n ω))}) atTop (𝓝 0) :=
  biasExtractedMarginalDistance_tendsto_of_true_comparison μ path hLaw fit
    (fun i n z => hFit i n z trueMarginalQmlParam) x ε hε hData hErr hr

set_option maxHeartbeats 1250000 in
/-- The marginal QML and thresholded target fit on the extracted sample
cannot give accurate covariance forecasts on every deterministic date
near T+1, for any shared choice of the residual DCC coefficients. -/
theorem biasExtractedOpenResidual_late_risk_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (path : ∀ n, Ω n → SeedPath 3) (hLaw : ∀ n, MeasurePreserving (path n) (μ n) biasPathLaw)
    (fit : BiasMarginalFit) (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (x : ∀ n, Ω n → Fin n → Fin 2 → ℝ) (ε : ∀ n, Ω n → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hData : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path n ω) i| ≤ ε n ω)
    (hErr : ∀ δ > (0 : ℝ), Tendsto (fun n => (μ n).real {ω | δ ≤ ε n ω}) atTop (𝓝 0))
    (C a b : ∀ n, Ω n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n ω, 0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1)
    (skip : ∀ n, Set (Ω n)) (hSkip : Tendsto (fun n => (μ n).real (skip n)) atTop (𝓝 0)) :
    ∃ K : ℕ, ∃ p > (0 : ℝ), ∀ᶠ n in atTop, ∃ t : ℕ, n+1-K < t ∧ t ≤ n+1 ∧
      p ≤ (μ n).real {ω | ω ∉ skip n ∧ (1/16000 : ℝ) ≤
        ‖(extractedResidualBlockWithCoefficients (extractedResidualMarginalParameters fit (x n ω))
          (x n ω) (C n ω) (rate n) (a n ω) (b n ω)).covariance t-biasVaryingCovariance t (path n ω)‖} := by
  let θ (n : ℕ) (ω : Ω n) := extractedResidualMarginalParameters fit (x n ω)
  let τ : ℝ := 1/100000000000000
  let δ : ℝ := τ/100000
  have hτ : 0 < τ := by norm_num [τ]
  have hδ : 0 < δ := by unfold δ; positivity
  let D := fun (n : ℕ) (ω : Ω n) => biasFittedMarginalDistance (θ n ω)
  let P (n : ℕ) : Set (SeedPath 3) := {w | δ <
    ‖standardizedShockTarget (biasGarchInput w) n-biasDccTarget (425/3208)‖}
  let E (n : ℕ) : Set (Ω n) := {ω | δ ≤ ε n ω}
  let H (n : ℕ) : Set (Ω n) := {ω | δ ≤ D n ω}
  let bad (n : ℕ) := ((path n) ⁻¹' P n ∪ E n) ∪ H n
  have hP : Tendsto (fun n => (μ n).real ((path n) ⁻¹' P n)) atTop (𝓝 0) := by
    have hLim : Tendsto (fun n : ℕ => 1088/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
      simpa only [div_div,zero_div] using (tendsto_const_div_atTop_nhds_zero_nat (1088 : ℝ)).div_const (δ^2)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (measureReal_preimage_le (hLaw n) (P n)).trans (biasSampleTarget_opNorm_tail hn hδ)
  have hH := biasExtractedMarginalDistance_tail_tendsto_varying μ path hLaw fit hFit x ε hε hData hErr hδ
  have hER := hErr δ hδ
  have hAll := (hP.add hER).add hH
  simp only [add_zero] at hAll
  have hBad : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hAll
    exact Eventually.of_forall fun n => (measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)
  obtain ⟨len,hlen,hLen⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 999999/1000000)
      (by norm_num)) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/960000000)))).exists
  have hSmall : 6*(999999/1000000 : ℝ)^len ≤ 1/160000000 := by
    change (999999/1000000 : ℝ)^len < 1/960000000 at hLen
    linarith only [hLen]
  have hKEvent : ∀ᶠ k : ℕ in atTop, (1/2 : ℝ)^k < τ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)) (Iio_mem_nhds hτ)
  obtain ⟨k,hk⟩ := hKEvent.exists
  have hkPow : (1/2 : ℝ)^k ≤ τ := (show (1/2 : ℝ)^k < τ from hk).le
  let K := biasPairedRunStart len 1
  let q := (biasPairedRunProbability len).toReal
  have hK : 0 < K := by simp [K,biasPairedRunStart]
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hq : 0 < q := ENNReal.toReal_pos (biasPairedRunProbability_pos len).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (biasPairedRunProbability_le_one len))
  let c := q/(4*(K : ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hCrate : Tendsto (fun n => Cmax*rate n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hRate.const_mul Cmax
  have hRatio := tendsto_const_div_atTop_nhds_zero_nat (2*(k : ℝ))
  refine ⟨K,c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2*(k+K+1)), hInv (Iio_mem_nhds hδ),
    hCrate (Iio_mem_nhds hδ), hRatio (Iio_mem_nhds hτ), hBad (Iio_mem_nhds (half_pos hq)),
    hSkip (Iio_mem_nhds hc)] with n hn hI hRate' hRatio' hBad' hSkip'
  let w := n+1-K
  have hpN : 0 < n := by omega
  have hWindow : w+K = n+1 := by dsimp [w]; omega
  have hKlow : k ≤ w+1 := by dsimp [w]; omega
  have hNum : (n : ℝ)/2 ≤ (↑(w+1-k : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have hNat : n ≤ (w+1-k+1)*2 := by dsimp [w]; omega
    exact_mod_cast hNat
  have hRatioSmall : (k : ℝ)/(↑(w+1-k : ℕ)+1) ≤ τ := by
    have hNr : 0 < (n : ℝ) := by exact_mod_cast hpN
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hNr) hNum).trans ?_
    change 2*(k : ℝ)/(n : ℝ) < τ at hRatio'
    rw [show (k : ℝ)/((n : ℝ)/2) = 2*(k : ℝ)/(n : ℝ) by ring]
    exact hRatio'.le
  have hInput (ω : Ω n) (hω : ω ∉ bad n) : ε n ω ≤ 1/2 ∧
      (∀ (j : Fin n) i, |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path n ω) i| ≤ ε n ω) ∧
      biasExtractedOpenWindowError (biasExtractedOpenInputError (θ n ω) (path n ω) n (ε n ω) (C n ω) (rate n))
        k (w+1-k) ≤ 1/8000000000 := by
    have hx : ε n ω < δ := lt_of_not_ge fun he => hω (Or.inl (Or.inr he))
    have hd : D n ω < δ := lt_of_not_ge fun he => hω (Or.inr he)
    have hP' : ‖standardizedShockTarget (biasGarchInput (path n ω)) n-biasDccTarget (425/3208)‖ ≤ δ :=
      le_of_not_gt fun he => hω (Or.inl (Or.inl he))
    have hC' : C n ω*rate n ≤ δ :=
      (mul_le_mul_of_nonneg_right (hC n ω).2 (hr n)).trans (le_of_lt hRate')
    have hS : ‖standardizedResidualTarget (biasVaryingGarchInput (path n ω)) n (C n ω) (rate n)-
        biasDccTarget (425/3208)‖ ≤ 8*(C n ω*rate n)+δ := by
      rw [biasVaryingGarchInput_target_eq]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (standardizedShockTarget (biasGarchInput (path n ω)) n) _).trans
        (add_le_add ((biasResidualTarget_threshold_error_le n (path n ω) (hC n ω).1 (hr n)).trans_eq (by ring)) hP')
    change (n : ℝ)⁻¹ < δ at hI
    change biasFittedMarginalDistance (θ n ω) < δ at hd
    refine ⟨hx.le.trans (by norm_num [δ,τ]),hData n ω,?_⟩
    unfold biasExtractedOpenWindowError biasExtractedOpenInputError biasCorrelationInputError
    dsimp only [δ,τ] at hS hI hd hx hC' hkPow hRatioSmall
    linarith only [hS,hI,hd,hx,hC',hkPow,hRatioSmall]
  obtain ⟨t,ht₀,ht₁,hR⟩ := biasExtractedOpenResidual_some_date_risk_under_map (μ n) (path n) (hLaw n)
    hpN (x n) (θ n) (ε n) (C n) (a n) (b n) (rate n) (bad n) hlen hKlow hWindow.le
    hSmall (hAB n) (hε n) (fun ω => (hC n ω).1) (hr n) hInput
  refine ⟨t,ht₀,ht₁.trans hWindow.le,?_⟩
  let A : Set (Ω n) := {ω | (1/16000 : ℝ) ≤
    ‖(extractedResidualBlockWithCoefficients (θ n ω) (x n ω) (C n ω) (rate n) (a n ω) (b n ω)).covariance t -
      biasVaryingCovariance t (path n ω)‖}
  let S := (skip n)ᶜ ∩ A
  have hSub : A ⊆ S ∪ skip n := by
    intro ω hA
    by_cases he : ω ∈ skip n
    · exact Or.inr he
    · exact Or.inl ⟨he,hA⟩
  have hUnion : (μ n).real A ≤ (μ n).real S+(μ n).real (skip n) :=
    (measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hHalf : q/(2*(K : ℝ)) ≤ (μ n).real A := by
    have hh : (q-(μ n).real (bad n))/(K : ℝ) ≤ (μ n).real A := hR
    have hs : (μ n).real (bad n) < q/2 := hBad'
    calc
      _ = (q/2)/(K : ℝ) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right (by linarith only [hs]) hKr.le).trans hh
  have hSkip'' : (μ n).real (skip n) < c := hSkip'
  change c ≤ (μ n).real S
  have hDouble : q/(2*(K : ℝ)) = 2*c := by unfold c; ring
  linarith only [hUnion,hHalf,hSkip'',hDouble]

end
end PoetFormal.DCC
