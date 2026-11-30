import PoetFormal.DCCCorrelationWeightExclusion

/-! A single terminal run gives a forecast lower bound for every effective
weight admitted by the population risk comparison. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace PoetFormal.DCC

noncomputable section

theorem biasPositiveRun_gap_of_high_weight {w : ℝ} (hw : 27/100 ≤ w) (h₁ : w ≤ 1) :
    (1/2000 : ℝ) ≤ |biasRunCorrelation w (425/3208) true 0 1-biasDccCorrelation (1/8) true true false 0 1| := by
  have h₀ : 0 ≤ w := (by norm_num : (0 : ℝ) ≤ 27/100).trans hw
  rw [biasRunCorrelation_cross h₀ h₁,(biasDccCorrelation_cross (1/8) true true false).1]
  rw [show biasSign true = 1 by simp [biasSign],mul_one]
  let d := biasRunScale w
  have hmax : (24/25 : ℝ)*w ≤ 24/25 := mul_le_of_le_one_right (by norm_num) h₁
  have hmin : (24/25 : ℝ)*(27/100) ≤ (24/25)*w := mul_le_mul_of_nonneg_left hw (by norm_num)
  have hS₁ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24/25) h₀) hmax 2
  have hS₀ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (24/25)*(27/100)) hmin 2
  have hD : 0 < d := Real.sqrt_pos.2 (by linarith only [hS₁])
  have hDmax : d ≤ 967/1000 := by
    apply (sq_le_sq₀ hD.le (by norm_num)).mp
    unfold d biasRunScale
    rw [Real.sq_sqrt (by linarith only [hS₁])]
    linarith only [hS₀]
  let f (x : ℝ) := (1-x)*(425/3208)+x*(7/25)
  have hN : f (27/100) ≤ f w := by unfold f; linarith only [hw]
  have hLower : f (27/100)/(967/1000) ≤ f w/d :=
    (div_le_div_of_nonneg_left (by norm_num [f]) hD hDmax).trans (div_le_div_of_nonneg_right hN hD.le)
  refine (le_trans ?_ (le_abs_self _))
  change (1/2000 : ℝ) ≤ f w/d-_
  unfold f at hLower ⊢
  linarith only [hLower]

set_option maxHeartbeats 750000 in
private theorem highWeight_terminal_refit_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    {len n : ℕ} (hlen : 0 < len) (hn : len ≤ n)
    (select : Ω → CorrelationQmlParam) (C : Ω → ℝ)
    {Cmax rate δ : ℝ} (hδ : 0 < δ) (hSmall : 6*(3/4 : ℝ)^len+2*δ ≤ 1/160000000)
    (hr : 0 ≤ rate) (hThreshold : 8*Cmax*rate ≤ δ) (hC : ∀ ω, 0 ≤ C ω ∧ C ω ≤ Cmax) :
    (biasSeedLaw.real {biasResetPacket true})^len ≤
      μ.real {ω | (1/4000 : ℝ) ≤
        biasTerminalRefitError n (path ω) (select ω).val.1 (select ω).val.2 (C ω) rate 1} +
      1088/((n : ℝ)*δ^2) +
      μ.real {ω | biasCorrelationEffectiveWeight (select ω) ≤ 27/100} := by
  let start := n+1-len
  have hEnd : start+len = n+1 := by dsimp only [start]; omega
  let H₀ := biasResetHistoryHit start (fun _ : Fin len => true)
  let H := path ⁻¹' H₀
  let G : Set Ω := {ω | (1/4000 : ℝ) ≤
    biasTerminalRefitError n (path ω) (select ω).val.1 (select ω).val.2 (C ω) rate 1}
  let E₀ : Set (SeedPath 3) := {ω | δ <
    ‖standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)‖}
  let E := path ⁻¹' E₀
  let W : Set Ω := {ω | biasCorrelationEffectiveWeight (select ω) ≤ 27/100}
  have hSub : H ⊆ G ∪ E ∪ W := by
    intro ω hH
    by_cases hW : ω ∈ W
    · exact Or.inr hW
    by_cases hErr : ω ∈ E
    · exact Or.inl (Or.inr hErr)
    refine Or.inl (Or.inl ?_)
    let p := select ω
    let w := biasCorrelationEffectiveWeight p
    obtain ⟨ha,hb,hab,hB⟩ := correlationQmlParam_bounds p
    have hw₁ : w ≤ 1 := (biasCorrelationEffectiveWeight_bounds p).2
    have hw₀ : 0 ≤ w := (biasCorrelationEffectiveWeight_bounds p).1
    have hw : 27/100 ≤ w := (lt_of_not_ge hW).le
    let block := biasRefittedResidualBlock n (path ω) p.val.1 p.val.2 (C ω) rate 1
    let S := standardizedResidualTarget (biasGarchInput (path ω)) n (C ω) rate
    let emp := standardizedShockTarget (biasGarchInput (path ω)) n
    have hEmp : ‖emp-biasDccTarget (425/3208)‖ ≤ δ := le_of_not_gt hErr
    have hS : ‖S-biasDccTarget (425/3208)‖ ≤ 2*δ := by
      rw [← sub_add_sub_cancel S emp (biasDccTarget (425/3208))]
      have hc : 8*C ω*rate ≤ δ :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC ω).2 (by norm_num)) hr).trans hThreshold
      exact (norm_add_le _ _).trans ((add_le_add
        ((biasResidualTarget_threshold_error_le n (path ω) (hC ω).1 hr).trans hc) hEmp).trans_eq (by ring))
    have hShock (k : ℕ) : block.inputs.shock k = biasShockPath k (path ω) :=
      biasGarchInput_standardized (path ω) k
    have hRun (k : ℕ) (hk : k < len) : block.inputs.shock (start+k) = biasInnovation true true false := by
      rw [hShock]
      have hH' : path ω ∈ biasResetHistoryHit start (fun _ : Fin len => true) := hH
      exact biasShock_at_resetPacket (path ω) (start+k) true (Set.mem_iInter.mp hH' (⟨k,hk⟩ : Fin len))
    have hI : ‖block.inputs.initial‖ ≤ 3 := by change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 3; norm_num
    have hBudget : 6*(3/4 : ℝ)^len+2*δ+4*|block.inputs.a/(1-block.inputs.b)-w| ≤ 1/160000000 := by
      change 6*(3/4 : ℝ)^len+2*δ+4*|w-w| ≤ _
      simpa only [sub_self,abs_zero,mul_zero,add_zero] using hSmall
    have h := biasDccRefit_run_gap block.inputs (path ω) ha hb (hab.trans (by norm_num)) hB (by norm_num)
      hw₀ hw₁ hS hI hShock hlen hBudget true start hRun (biasPositiveRun_gap_of_high_weight hw hw₁)
    change (1/4000 : ℝ) ≤ ‖block.covariance (n+1)-biasTrueCovariance (↑(n+1) : ℤ) (path ω)‖
    rw [biasRefittedResidualBlock_covariance]
    simpa only [hEnd] using h
  have hE : μ.real E ≤ 1088/((n : ℝ)*δ^2) :=
    (measureReal_preimage_le hLaw E₀).trans (biasSampleTarget_opNorm_tail (hlen.trans_le hn) hδ)
  have hMeas : MeasurableSet H₀ :=
    MeasurableSet.iInter fun i : Fin len => (measurable_pi_apply _)
      (measurableSet_singleton (biasResetPacket true))
  have hMass : μ.real H = (biasSeedLaw.real {biasResetPacket true})^len := by
    change μ.real (path ⁻¹' H₀) = _
    rw [hLaw.measureReal_preimage hMeas.nullMeasurableSet]
    simp [H₀,measureReal_def,biasResetHistoryHit_measure,ENNReal.toReal_pow]
  calc
    _ = μ.real H := hMass.symm
    _ ≤ μ.real (G ∪ E ∪ W) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ (μ.real G+1088/((n : ℝ)*δ^2))+μ.real W :=
      (measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le G E).trans (add_le_add le_rfl hE)) le_rfl)

private theorem highWeight_terminal_refit_eventually_positive
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (select : ℕ → Ω → CorrelationQmlParam) (C : ℕ → Ω → ℝ)
    (rate : ℕ → ℝ) {Cmax : ℝ} (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hW : Tendsto (fun n : ℕ => μ.real {ω | biasCorrelationEffectiveWeight (select n ω) ≤ 27/100})
      atTop (𝓝 0)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ μ.real {ω | (1/4000 : ℝ) ≤
      biasTerminalRefitError n (path ω) (select n ω).val.1 (select n ω).val.2 (C n ω) (rate n) 1} := by
  let δ : ℝ := 1/1920000000
  have hδ : 0 < δ := by norm_num [δ]
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨len,hlen,hLength⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hPow (Iio_mem_nhds hδ))).exists
  have hSmall : 6*(3/4 : ℝ)^len+2*δ ≤ 1/160000000 := by
    change (3/4 : ℝ)^len < δ at hLength
    dsimp only [δ] at hLength ⊢
    linarith only [hLength]
  let p := (biasSeedLaw.real {biasResetPacket true})^len
  have hP : 0 < p := pow_pos (ENNReal.toReal_pos (biasResetPacket_mass_pos true).ne' (measure_ne_top _ _)) _
  have hThreshold : Tendsto (fun n => 8*Cmax*rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul (8*Cmax)
  have hT : Tendsto (fun (n : ℕ) => 1088/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
    simpa only [div_div,zero_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (1088 : ℝ)).div_const (δ^2)
  have hTail := hT.add hW
  rw [zero_add] at hTail
  refine ⟨p/2,half_pos hP,?_⟩
  filter_upwards [eventually_ge_atTop len,hThreshold (Iio_mem_nhds hδ),hTail (Iio_mem_nhds (half_pos hP))]
    with n hn hTh hBad
  have h := highWeight_terminal_refit_bound μ path hLaw hlen hn (select n) (C n) hδ hSmall (hr n)
    (show 8*Cmax*rate n ≤ δ from hTh.le) (hC n)
  change p ≤ _ at h
  change _ + _ < p/2 at hBad
  linarith only [h,hBad]

theorem biasCorrelationHighWeight_forecast_risk_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → Ω → CorrelationQmlParam)
    (hW : Tendsto (fun n : ℕ => μ.real {ω | biasCorrelationEffectiveWeight (select n ω) ≤ 27/100})
      atTop (𝓝 0))
    (F : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (hClose : TendstoInMeasure μ (fun n ω => F n ω -
      (biasVaryingRefittedBlock n (path ω) (select n ω).val.1 (select n ω).val.2
        (C n ω) (rate n) 1).covariance (n+1)) atTop (fun _ => 0)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ μ.real {ω | (1/16000 : ℝ) ≤
        ‖F n ω-biasVaryingCovariance (↑(n+1) : ℤ) (path ω)‖} := by
  obtain ⟨c,hc,hRisk⟩ := highWeight_terminal_refit_eventually_positive μ path hLaw select C rate hC hr hRate hW
  let a (n : ℕ) (ω : Ω) := (select n ω).val.1
  let b (n : ℕ) (ω : Ω) := (select n ω).val.2
  let O (n : ℕ) (ω : Ω) := (biasVaryingRefittedBlock n (path ω) (a n ω) (b n ω) (C n ω) (rate n) 1).covariance (n+1)
  let V (n : ℕ) (ω : Ω) := biasVaryingCovariance (↑(n+1) : ℤ) (path ω)
  have hTail : Tendsto (fun n : ℕ => μ.real {ω | (1/16000 : ℝ) ≤ ‖F n ω-O n ω‖}) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp hClose (1/16000) (by norm_num)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hRisk,hTail (Iio_mem_nhds (half_pos hc))] with n hn hSmall
  let A := {ω | (1/4000 : ℝ) ≤ biasTerminalRefitError n (path ω) (a n ω) (b n ω) (C n ω) (rate n) 1}
  let D := {ω | (1/16000 : ℝ) ≤ ‖F n ω-V n ω‖}
  let E := {ω | (1/16000 : ℝ) ≤ ‖F n ω-O n ω‖}
  change c ≤ μ.real A at hn
  change μ.real E < c/2 at hSmall
  change c/2 ≤ μ.real D
  have hSub : A ⊆ D ∪ E := by
    intro ω hω
    by_contra! hNot
    have hω' : (1/4000 : ℝ) ≤ biasTerminalRefitError n (path ω) (a n ω) (b n ω) (C n ω) (rate n) 1 := hω
    have hd : ‖F n ω-V n ω‖ < (1/16000 : ℝ) := lt_of_not_ge (fun h => hNot (Or.inl h))
    have he : ‖F n ω-O n ω‖ < (1/16000 : ℝ) := lt_of_not_ge (fun h => hNot (Or.inr h))
    have hG : (1/2 : ℝ)*biasTerminalRefitError n (path ω) (a n ω) (b n ω) (C n ω) (rate n) 1 ≤
        ‖O n ω-V n ω‖ := biasVaryingTerminalRefitError_ge n (path ω) (a n ω) (b n ω) (C n ω) (rate n) 1
    have hTri := norm_add_le (O n ω-F n ω) (F n ω-V n ω)
    rw [sub_add_sub_cancel,norm_sub_rev (O n ω) (F n ω)] at hTri
    linarith only [hω',hd,he,hG,hTri]
  have hUnion : c ≤ μ.real D+μ.real E :=
    (hn.trans (measureReal_mono hSub (measure_ne_top _ _))).trans (measureReal_union_le _ _)
  linarith only [hUnion,hSmall]

theorem biasCorrelationHighWeight_forecast_risk
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hW : Tendsto (fun n : ℕ => biasPathLaw.real {ω | biasCorrelationEffectiveWeight (select n ω) ≤ 27/100})
      atTop (𝓝 0))
    (F : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (hClose : TendstoInMeasure biasPathLaw (fun n ω => F n ω -
      (biasVaryingRefittedBlock n ω (select n ω).val.1 (select n ω).val.2
        (C n ω) (rate n) 1).covariance (n+1)) atTop (fun _ => 0)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ biasPathLaw.real {ω | (1/16000 : ℝ) ≤
        ‖F n ω-biasVaryingCovariance (↑(n+1) : ℤ) ω‖} :=
  biasCorrelationHighWeight_forecast_risk_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) C rate hC hr hRate select hW F hClose

/-- Both stages are fitted to the same finite data. The conclusion allows
any exact joint correlation optimum whenever the sample minimum exists. -/
theorem biasFittedCorrelationOptimizer_terminal_risk_unconditional (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ biasPathLaw.real {ω | (1/16000 : ℝ) ≤
        ‖(biasSampleFittedDccBlock n (biasSampleFittedMarginalParameters fit n ω) ω
          (select n ω).val.1 (select n ω).val.2 (C n ω) (rate n) 1).covariance (n+1) -
          biasVaryingCovariance (↑(n+1) : ℤ) ω‖} := by
  have hW := biasFittedCorrelationOptimizer_low_weight_tail fit hMarginal C rate hC hr hRate select hSelect
  refine biasCorrelationHighWeight_forecast_risk C rate hC hr hRate select hW _ ?_
  apply biasSampleFittedDccBlock_terminal_tendsto fit hMarginal
    (fun n ω => (select n ω).val.1) (fun n ω => (select n ω).val.2) C (fun _ _ => 1) rate
    (B := 3/4) (by norm_num) hr hRate hC
  · intro n ω
    obtain ⟨ha,hb,hab,hB⟩ := correlationQmlParam_bounds (select n ω)
    exact ⟨ha,hb,hab.trans (by norm_num),hB,by norm_num⟩
  · intro _ _ i
    simp

end
end PoetFormal.DCC
