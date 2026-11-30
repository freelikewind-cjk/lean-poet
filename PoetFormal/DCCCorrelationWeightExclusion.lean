import PoetFormal.DCCCorrelationConditionalRisk

/-! A direct comparison of two population risk bounds excludes low
effective weights. No uniqueness of the population minimizer is needed. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private theorem rawWindow_trace_two (p : CorrelationQmlParam) (n : ℕ) (t : ℤ) (ω : SeedPath 3) :
    biasCorrelationRawWindow p n t ω 0 0+biasCorrelationRawWindow p n t ω 1 1 = 2 := by
  induction n generalizing t with
  | zero => norm_num [biasCorrelationRawWindow,Matrix.one_apply]
  | succ n ih =>
    let z := biasShockPath (t-1) ω
    have h := biasShock_squared_sum (t-1) ω
    simp only [biasCorrelationRawWindow,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    change ((1-p.val.1-p.val.2)*1+p.val.1*(z 0*z 0)+p.val.2*biasCorrelationRawWindow p n (t-1) ω 0 0)+
      ((1-p.val.1-p.val.2)*1+p.val.1*(z 1*z 1)+p.val.2*biasCorrelationRawWindow p n (t-1) ω 1 1)=2
    change (z 0)^2+(z 1)^2=2 at h
    have hh := congrArg (fun x : ℝ => p.val.1*x) h
    have hR := congrArg (fun x : ℝ => p.val.2*x) (ih (t-1))
    change p.val.1*((z 0)^2+(z 1)^2)=p.val.1*2 at hh
    change p.val.2*(biasCorrelationRawWindow p n (t-1) ω 0 0+
      biasCorrelationRawWindow p n (t-1) ω 1 1)=p.val.2*2 at hR
    linarith only [hh,hR]

theorem biasStationaryCorrelationRaw_trace_two (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    biasStationaryCorrelationRaw p t ω 0 0+biasStationaryCorrelationRaw p t ω 1 1 = 2 := by
  let f (A : Matrix (Fin 2) (Fin 2) ℝ) := A 0 0+A 1 1
  have hf : Continuous f := by unfold f; fun_prop
  have h := (hf.tendsto _).comp (biasStationaryCorrelationRaw_tendsto p t ω)
  have he : (fun n : ℕ => f (biasCorrelationRawWindow p n t ω)) = fun _ => (2 : ℝ) := by
    funext n
    exact rawWindow_trace_two p n t ω
  change Tendsto (fun n : ℕ => f (biasCorrelationRawWindow p n t ω)) atTop
    (𝓝 (f (biasStationaryCorrelationRaw p t ω))) at h
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private def rawCrossFloor (p : CorrelationQmlParam) : ℝ :=
  (425/3208)-(425/3208+7/25)*biasCorrelationEffectiveWeight p

private theorem rawWindow_cross_ge (p : CorrelationQmlParam) (n : ℕ) (t : ℤ) (ω : SeedPath 3) :
    rawCrossFloor p*(1-p.val.2^n) ≤ biasCorrelationRawWindow p n t ω 0 1 := by
  obtain ⟨ha,hb,_,hB⟩ := correlationQmlParam_bounds p
  have hD : (0 : ℝ) < 1-p.val.2 := by linarith only [hB]
  have hW : (1-p.val.2)*biasCorrelationEffectiveWeight p = p.val.1 := by
    unfold biasCorrelationEffectiveWeight
    field_simp [hD.ne']
  have hS : (1-p.val.1-p.val.2)*(425/3208)-p.val.1*(7/25) =
      (1-p.val.2)*rawCrossFloor p := by
    unfold rawCrossFloor
    linear_combination (425/3208+7/25 : ℝ)*hW
  induction n generalizing t with
  | zero => norm_num [biasCorrelationRawWindow,Matrix.one_apply]
  | succ n ih =>
    let z := biasShockPath (t-1) ω
    have hz : -(7/25 : ℝ) ≤ z 0*z 1 := by
      unfold z biasShockPath
      rw [biasInnovation_cross]
      cases (copyPath (t-1) ω) 0 <;> norm_num [biasSign]
    have hPow : rawCrossFloor p*(1-p.val.2^(n+1)) =
        (1-p.val.2)*rawCrossFloor p+p.val.2*(rawCrossFloor p*(1-p.val.2^n)) := by
      rw [pow_succ]
      ring
    rw [hPow]
    simp only [biasCorrelationRawWindow,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    change _ ≤ (1-p.val.1-p.val.2)*(425/3208)+p.val.1*(z 0*z 1)+
      p.val.2*biasCorrelationRawWindow p n (t-1) ω 0 1
    linarith only [hS,mul_le_mul_of_nonneg_left hz ha,mul_le_mul_of_nonneg_left (ih (t-1)) hb]

theorem biasStationaryCorrelationRaw_cross_ge (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    (425/3208)-(425/3208+7/25)*biasCorrelationEffectiveWeight p ≤ biasStationaryCorrelationRaw p t ω 0 1 := by
  have hc : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) := by fun_prop
  have hR := (hc.tendsto _).comp (biasStationaryCorrelationRaw_tendsto p t ω)
  obtain ⟨_,hb,_,hB⟩ := correlationQmlParam_bounds p
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one hb (hB.trans_lt (by norm_num))
  have hL : Tendsto (fun n : ℕ => rawCrossFloor p*(1-p.val.2^n)) atTop (𝓝 (rawCrossFloor p)) := by
    simpa only [sub_zero,mul_one] using
      (tendsto_const_nhds (x := rawCrossFloor p)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hPow)
  exact le_of_tendsto_of_tendsto' hL hR (fun n => rawWindow_cross_ge p n t ω)

theorem biasStationaryCorrelation_ge_of_low_weight (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3)
    (hw : biasCorrelationEffectiveWeight p ≤ 27/100) : (21/1000 : ℝ) ≤ biasStationaryCorrelation p t ω := by
  let Q := biasStationaryCorrelationRaw p t ω
  let D := Real.sqrt (Q 0 0)*Real.sqrt (Q 1 1)
  have hf := biasStationaryCorrelationRaw_floor p t ω
  have h0 := (by norm_num : (0 : ℝ) < 1/8).trans_le (pairQuadraticFloor_diagonal hf 0)
  have h1 := (by norm_num : (0 : ℝ) < 1/8).trans_le (pairQuadraticFloor_diagonal hf 1)
  have hD : 0 < D := mul_pos (Real.sqrt_pos.2 h0) (Real.sqrt_pos.2 h1)
  have htrace : Q 0 0+Q 1 1=2 := biasStationaryCorrelationRaw_trace_two p t ω
  have hD₁ : D ≤ 1 := by
    apply (sq_le_sq₀ hD.le (by norm_num)).mp
    dsimp only [D]
    rw [mul_pow,Real.sq_sqrt h0.le,Real.sq_sqrt h1.le,pow_two]
    change Q 0 0*Q 1 1 ≤ 1*1
    have he : Q 1 1 = 2-Q 0 0 := by linarith only [htrace]
    rw [he]
    nlinarith only [sq_nonneg (Q 0 0-1)]
  have hq := biasStationaryCorrelationRaw_cross_ge p t ω
  have hQ : (21/1000 : ℝ) ≤ Q 0 1 := by
    change (425/3208)-(425/3208+7/25)*biasCorrelationEffectiveWeight p ≤ Q 0 1 at hq
    linarith only [hq,hw]
  unfold biasStationaryCorrelation
  rw [pairDccCorrelation_entry]
  change (21/1000 : ℝ) ≤ Q 0 1/D
  exact (le_div_iff₀ hD).2 ((mul_le_of_le_one_right (by norm_num) hD₁).trans hQ)

def biasPopulationBenchmarkParam : CorrelationQmlParam := ⟨(7/24,0), by
  change (((0 : ℝ) ≤ 7/24 ∧ (0 : ℝ) ≤ 0) ∧ ((7/24 : ℝ) ≤ 3/4 ∧ (0 : ℝ) ≤ 3/4)) ∧
    (7/24 : ℝ)+0 ≤ 3/4
  norm_num⟩

theorem biasPopulationBenchmark_correlation (t : ℤ) (ω : SeedPath 3) :
    biasStationaryCorrelation biasPopulationBenchmarkParam t ω =
      biasDccCorrelation (425/3208) (copyPath (t-1) ω 0) ((ω (t-1)).2.2 1) ((ω (t-1)).2.2 2) 0 1 := by
  unfold biasStationaryCorrelation
  rw [biasStationaryCorrelationRaw_recursion]
  have hA : biasPopulationBenchmarkParam.val.1 = (7/24 : ℝ) := rfl
  have hB : biasPopulationBenchmarkParam.val.2 = (0 : ℝ) := rfl
  rw [hA,hB,sub_zero,zero_smul,add_zero,show (1 : ℝ)-7/24=17/24 by norm_num]
  rfl

theorem biasPopulationBenchmark_corr_error (t : ℤ) (ω : SeedPath 3) :
    |biasStationaryCorrelation biasPopulationBenchmarkParam t ω-biasTrueCorrelation t ω| ≤ 7/1250 := by
  rw [biasPopulationBenchmark_correlation,(biasDccCorrelation_cross _ _ _ _).1]
  unfold biasTrueCorrelation
  rw [biasTrueCovariance_apply]
  simp only [Fin.zero_ne_one,ite_false,biasState]
  cases (copyPath (t-1) ω) 0 <;> norm_num [biasSign]

theorem biasPopulationBenchmark_corr_abs_le (t : ℤ) (ω : SeedPath 3) :
    |biasStationaryCorrelation biasPopulationBenchmarkParam t ω| ≤ 1/5 := by
  rw [biasPopulationBenchmark_correlation,(biasDccCorrelation_cross _ _ _ _).1]
  cases (copyPath (t-1) ω) 0 <;> norm_num [biasSign]

def biasNegativePrevious (t : ℤ) : Set (SeedPath 3) := {ω | biasState (t-1) ω = -1}

theorem biasNegativePrevious_measurable (t : ℤ) : MeasurableSet (biasNegativePrevious t) :=
  measurableSet_eq_fun (biasState_measurable (t-1)) measurable_const

theorem biasNegativePrevious_mass (t : ℤ) : (1/4 : ℝ) ≤ biasPathLaw.real (biasNegativePrevious t) := by
  let A := biasNegativePrevious t
  have hE : biasState (t-1) = fun ω => 1-A.indicator (fun _ => (2 : ℝ)) ω := by
    funext ω
    cases hz : copyPath (t-1) ω 0 with
    | false =>
      have hNeg : biasState (t-1) ω = -1 := by simp [biasState,hz,biasSign]
      rw [Set.indicator_of_mem (show ω ∈ A from hNeg),hNeg]
      norm_num
    | true =>
      have hPos : biasState (t-1) ω = 1 := by simp [biasState,hz,biasSign]
      have hs : ω ∉ A := by
        intro hp
        change biasState (t-1) ω = -1 at hp
        linarith only [hPos,hp]
      rw [Set.indicator_of_notMem hs,hPos,sub_zero]
  have hM := biasNegativePrevious_measurable t
  have h := biasState_mean (t-1)
  rw [hE,integral_sub (integrable_const _) ((integrable_const _).indicator hM)] at h
  simp only [integral_const,integral_indicator_const _ hM,probReal_univ,smul_eq_mul,mul_one] at h
  linarith only [h]

theorem biasTrueCorrelation_le_of_negative (t : ℤ) (ω : SeedPath 3) (h : ω ∈ biasNegativePrevious t) :
    biasTrueCorrelation t ω ≤ 8/1000 := by
  unfold biasTrueCorrelation
  rw [biasTrueCovariance_apply]
  simp only [Fin.zero_ne_one,ite_false]
  change biasState (t-1) ω = -1 at h
  rw [h]
  norm_num

theorem biasCorrelationRisk_low_weight_lower (p : CorrelationQmlParam)
    (hw : biasCorrelationEffectiveWeight p ≤ 27/100) :
    (169/4000000 : ℝ) ≤ biasCorrelationPopulationRisk p-biasCorrelationTrueRisk := by
  let L (ω : SeedPath 3) := correlationExpectedContrast (biasStationaryCorrelation p 0 ω) (biasTrueCorrelation 0 ω)-
    correlationExpectedContrast (biasTrueCorrelation 0 ω) (biasTrueCorrelation 0 ω)
  let A := biasNegativePrevious 0
  have hR := (biasStationaryCorrelation_past p 0).mono (seedPast_le 3 0) le_rfl
  have hS := (biasTrueCorrelation_past 0).mono (seedPast_le 3 0) le_rfl
  have hL : Integrable L biasPathLaw :=
    (correlationExpectedContrast_integrable hR hS (biasStationaryCorrelation_det_floor p 0)
      (fun ω => (biasTrueCorrelation_abs_le 0 ω).trans (by norm_num))).sub biasCorrelationTrueContrast_integrable
  have hInd : Integrable (A.indicator fun _ => (169/1000000 : ℝ)) biasPathLaw :=
    (integrable_const _).indicator (biasNegativePrevious_measurable 0)
  have hP (ω : SeedPath 3) : A.indicator (fun _ => (169/1000000 : ℝ)) ω ≤ L ω := by
    have h := correlationExpectedContrast_excess_ge_sq
      (correlation_abs_lt_one_of_det_floor (biasStationaryCorrelation_det_floor p 0 ω))
      (correlation_abs_lt_one_of_det_floor (biasTrueCorrelation_det_floor 0 ω))
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      have hGap : (13/1000 : ℝ) ≤ biasStationaryCorrelation p 0 ω-biasTrueCorrelation 0 ω := by
        linarith only [biasStationaryCorrelation_ge_of_low_weight p 0 ω hw,
          biasTrueCorrelation_le_of_negative 0 ω hA]
      exact ((show (169/1000000 : ℝ) = (13/1000)^2 by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) hGap 2)).trans h
    · rw [Set.indicator_of_notMem hA]
      exact (sq_nonneg _).trans h
  have h := integral_mono hInd hL hP
  rw [integral_indicator_const _ (biasNegativePrevious_measurable 0),smul_eq_mul] at h
  rw [biasCorrelationRisk_excess_eq]
  have hh := mul_le_mul_of_nonneg_right (biasNegativePrevious_mass 0) (by norm_num : (0 : ℝ) ≤ 169/1000000)
  exact (by linarith only [hh,h])

theorem biasCorrelationRisk_benchmark_upper :
    biasCorrelationPopulationRisk biasPopulationBenchmarkParam-biasCorrelationTrueRisk ≤ (6/5)*(7/1250)^2 := by
  let p := biasPopulationBenchmarkParam
  let L (ω : SeedPath 3) := correlationExpectedContrast (biasStationaryCorrelation p 0 ω) (biasTrueCorrelation 0 ω)-
    correlationExpectedContrast (biasTrueCorrelation 0 ω) (biasTrueCorrelation 0 ω)
  have hR := (biasStationaryCorrelation_past p 0).mono (seedPast_le 3 0) le_rfl
  have hS := (biasTrueCorrelation_past 0).mono (seedPast_le 3 0) le_rfl
  have hL : Integrable L biasPathLaw :=
    (correlationExpectedContrast_integrable hR hS (biasStationaryCorrelation_det_floor p 0)
      (fun ω => (biasTrueCorrelation_abs_le 0 ω).trans (by norm_num))).sub biasCorrelationTrueContrast_integrable
  have hP (ω : SeedPath 3) : L ω ≤ (6/5)*(7/1250)^2 := by
    have h := correlationExpectedContrast_excess_le_sq (biasPopulationBenchmark_corr_abs_le 0 ω)
      (biasTrueCorrelation_abs_le 0 ω)
    have hs := pow_le_pow_left₀ (abs_nonneg _) (biasPopulationBenchmark_corr_error 0 ω) 2
    rw [sq_abs] at hs
    exact h.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  rw [biasCorrelationRisk_excess_eq]
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using integral_mono hL (integrable_const _) hP

theorem biasCorrelationRisk_low_weight_gap (p : CorrelationQmlParam)
    (hw : biasCorrelationEffectiveWeight p ≤ 27/100) :
    (1/250000 : ℝ) ≤ biasCorrelationPopulationRisk p-biasCorrelationPopulationRisk biasPopulationBenchmarkParam := by
  linarith only [biasCorrelationRisk_low_weight_lower p hw,biasCorrelationRisk_benchmark_upper]

theorem biasFittedCorrelationOptimizer_low_weight_tail (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω | biasCorrelationEffectiveWeight (select n ω) ≤ 27/100}) atTop (𝓝 0) := by
  have h := biasFittedCorrelationOptimizer_population_nearly_minimal fit hMarginal C rate hC hr hRate select
    hSelect (ε := 1/250000) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)) h
  intro ω hw
  exact ⟨biasPopulationBenchmarkParam,biasCorrelationRisk_low_weight_gap (select n ω) hw⟩

end
end PoetFormal.DCC
