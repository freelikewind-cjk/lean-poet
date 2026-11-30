import PoetFormal.DCCExtractedCorrelationLoss
import PoetFormal.DCCExtractedResidualFit
import PoetFormal.DCCCorrelationFittedTerminal

/-! Both steps of the residual fit use the extracted finite sample. Its
conditional covariance is compared to the same population target as in the
directly observed two-coordinate counterexample. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

/-- Outside the sample the path can be extended by zero. The initialized
correlation criterion and the one-step forecast use only the sample. -/
def finiteResidualPairPath {n d : ℕ} (x : Fin n → Fin d → ℝ) (t : ℤ) : Fin d → ℝ :=
  if h : 0 < t ∧ t ≤ (n : ℤ) then x ⟨(t-1).toNat,by omega⟩ else 0

private theorem finiteResidualPairPath_apply {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (j : ℕ) (hj : j < n) : finiteResidualPairPath x ((j : ℤ)+1) = x ⟨j,hj⟩ := by
  have hh : (0 : ℤ) < (j : ℤ)+1 ∧ (j : ℤ)+1 ≤ (n : ℤ) := by omega
  simp [finiteResidualPairPath,hh]

private theorem finiteResidualPairPath_bound {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (hx : ∀ (j : Fin n) i, |x j i| ≤ 2) (j : ℕ) (i : Fin 2) :
    |finiteResidualPairPath x ((j : ℤ)+1) i| ≤ 2 := by
  unfold finiteResidualPairPath
  split
  · exact hx _ _
  · norm_num

def extractedResidualMarginalParameters (fit : BiasMarginalFit)
    {n : ℕ} (x : Fin n → Fin 2 → ℝ) : Fin 2 → MarginalQmlParam :=
  fun i => fit i n (fun j => x j i)

def extractedResidualDccBlock (θ : Fin 2 → MarginalQmlParam)
    {n : ℕ} (x : Fin n → Fin 2 → ℝ) (c rate : ℝ)
    (p : CorrelationQmlParam) : DCCVolatilityBlock 2 :=
  let g := initializedResidualGarchInput θ (finiteResidualPairPath x)
  dccBlockFromGarch g p.val.1 p.val.2 (standardizedResidualTarget g n c rate) 1

def extractedResidualCorrelationLoss (θ : Fin 2 → MarginalQmlParam)
    {n : ℕ} (x : Fin n → Fin 2 → ℝ) (c rate : ℝ)
    (p : CorrelationQmlParam) : ℝ :=
  initializedCorrelationLoss (extractedResidualDccBlock θ x c rate p).inputs n

private theorem residual_abs_le_three_halves (ω : SeedPath 3) (t : ℤ) (i : Fin 2) :
    |biasVaryingReturn t ω i| ≤ 3/2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

theorem biasExtractedResidualMarginalDistance_tendsto_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw) (fit : BiasMarginalFit)
    (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n)
    (x : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path ω) i| ≤ ε n ω)
    (hErr : TendstoInMeasure μ ε atTop (fun _ => 0)) :
    TendstoInMeasure μ
      (fun n ω => biasFittedMarginalDistance (extractedResidualMarginalParameters fit (x n ω)))
      atTop (fun _ => 0) := by
  apply biasFittedMarginalDistance_tendsto_of_coordinatewise
  intro i
  have hClose (n : ℕ) (ω : Ω) (k : ℕ) (hk : k < n) :
      |finiteResidualPairPath (x n ω) ((k : ℤ)+1) i-biasVaryingReturn ((k : ℤ)+1) (path ω) i| ≤ ε n ω := by
    rw [finiteResidualPairPath_apply _ k hk]
    exact hxy n ω ⟨k,hk⟩ i
  have h := biasExtractedResidualMarginalFit_tendsto_under_map μ path hLaw i
    (fun n ω k => finiteResidualPairPath (x n ω) ((k : ℤ)+1) i) ε hε hClose hErr (fit i) (hFit i)
  have hInputs (n : ℕ) (ω : Ω) :
      (fun k : Fin n => finiteResidualPairPath (x n ω) ((k.val : ℤ)+1) i) =
        (fun k => x n ω k i) := by
    funext k
    rw [finiteResidualPairPath_apply _ k.val k.isLt]
  simpa only [hInputs,extractedResidualMarginalParameters] using h

theorem biasExtractedResidualMarginalDistance_tendsto (fit : BiasMarginalFit)
    (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n)
    (x : (n : ℕ) → SeedPath 3 → Fin n → Fin 2 → ℝ) (ε : ℕ → SeedPath 3 → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε n ω)
    (hErr : TendstoInMeasure biasPathLaw ε atTop (fun _ => 0)) :
    TendstoInMeasure biasPathLaw
      (fun n ω => biasFittedMarginalDistance (extractedResidualMarginalParameters fit (x n ω)))
      atTop (fun _ => 0) :=
  biasExtractedResidualMarginalDistance_tendsto_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) fit hFit x ε hε hxy hErr

private theorem residualSample_abs_le_two {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (ω : SeedPath 3) {ε : ℝ} (hSmall : ε ≤ 1/2)
    (hxy : ∀ (j : Fin n) i, |x j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε) :
    ∀ (j : Fin n) i, |x j i| ≤ 2 := by
  intro j i
  let y := biasVaryingReturn ((j.val : ℤ)+1) ω i
  have h := abs_sub_le (x j i) y 0
  rw [sub_zero,sub_zero] at h
  linarith only [h,hxy j i,residual_abs_le_three_halves ω ((j.val : ℤ)+1) i,hSmall]

private theorem residualSample_pair_floors (θ : Fin 2 → MarginalQmlParam)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 2 → ℝ) (ω : SeedPath 3)
    {ε c rate : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hx : ∀ (j : Fin n) i, |x j i| ≤ 2)
    (hxy : ∀ (j : Fin n) i, |x j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε)
    (hGood : biasCorrelationInputError θ ω n c rate+288*ε+128*c*rate ≤ 1/8) :
    pairQuadraticFloor (1/2)
      (standardizedResidualTarget (initializedResidualGarchInput θ (finiteResidualPairPath x)) n c rate) ∧
    pairQuadraticFloor (1/2) (standardizedResidualTarget (biasSampleFittedGarchInput θ ω) n c rate) := by
  let g := initializedResidualGarchInput θ (finiteResidualPairPath x)
  let v := biasSampleFittedGarchInput θ ω
  let S := standardizedResidualTarget g n c rate
  let U := standardizedResidualTarget v n c rate
  let P := biasDccTarget (425/3208)
  have hy (j : ℕ) (i : Fin 2) : |biasVaryingReturn ((j : ℤ)+1) ω i| ≤ 2 :=
    (residual_abs_le_three_halves ω _ _).trans (by norm_num)
  have hxy' (j : ℕ) (hj : j < n) (i : Fin 2) :
      |finiteResidualPairPath x ((j : ℤ)+1) i-biasVaryingReturn ((j : ℤ)+1) ω i| ≤ ε := by
    rw [finiteResidualPairPath_apply _ j hj]
    exact hxy ⟨j,hj⟩ i
  have hDiff : ‖S-U‖ ≤ 288*ε+128*c*rate :=
    (initializedResidualInputs_sample_error θ hε hc hr (finiteResidualPairPath_bound x hx) hy hxy'
      biasPopulationBenchmarkParam).1
  have hRef : ‖U-P‖ ≤ biasCorrelationInputError θ ω n c rate :=
    biasFittedCorrelationTarget_error θ ω hn hc hr
  have hS : ‖S-P‖ ≤ 1/8 := (norm_sub_le_norm_sub_add_norm_sub S U P).trans
    ((add_le_add hDiff hRef).trans (by linarith only [hGood]))
  have hU : ‖U-P‖ ≤ 1/8 := hRef.trans (by
    linarith only [hGood,hε,mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hc) hr])
  exact ⟨pairQuadraticFloor_of_target_error S hS,pairQuadraticFloor_of_target_error U hU⟩

private def extractedLossConstant : ℝ :=
  8397312*(correlationNormalizationConstant*(416+43009)+260)

private def extractedForecastConstant : ℝ :=
  let s := Real.sqrt (1/8 : ℝ)
  (2/s)^2*416+(4/s)*32*(2/s+2*416/(2*s^3))

set_option maxHeartbeats 1400000 in
private theorem biasExtractedResidual_good_sample (θ : Fin 2 → MarginalQmlParam)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 2 → ℝ) (ω : SeedPath 3)
    {ε c rate τ : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hxy : ∀ (j : Fin n) i, |x j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε)
    (hτ : τ ≤ 1/3400) (hErr : ε ≤ τ) (hThreshold : c*rate ≤ τ)
    (hSample : biasCorrelationInputError θ ω n c rate+(n : ℝ)⁻¹+
      biasFittedMarginalDistance θ ≤ τ) :
    (∃ p : CorrelationQmlParam, ∀ q, extractedResidualCorrelationLoss θ x c rate p ≤
      extractedResidualCorrelationLoss θ x c rate q) ∧
    (∀ p, |extractedResidualCorrelationLoss θ x c rate p-biasReferenceCorrelationLoss ω n p| ≤
      extractedLossConstant*τ) ∧
    (∀ p, ‖(extractedResidualDccBlock θ x c rate p).covariance (n+1) -
      (biasSampleFittedDccBlock n θ ω p.val.1 p.val.2 c rate 1).covariance (n+1)‖ ≤
      extractedForecastConstant*τ) := by
  let g := initializedResidualGarchInput θ (finiteResidualPairPath x)
  let S := standardizedResidualTarget g n c rate
  let E := biasCorrelationInputError θ ω n c rate
  have hI : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hδ := biasFittedMarginalDistance_nonneg θ
  have hE : 0 ≤ E := by
    unfold E biasCorrelationInputError
    have hC := mul_nonneg hc hr
    positivity
  have hEτ : E ≤ τ := by linarith only [hSample,hI,hδ]
  have hIτ : (n : ℝ)⁻¹ ≤ τ := by linarith only [hSample,hE,hδ]
  have hDτ : (n : ℝ)⁻¹+biasFittedMarginalDistance θ ≤ τ := by linarith only [hSample,hE]
  have hRateBound : 288*ε+128*c*rate ≤ 416*τ := by linarith only [hErr,hThreshold]
  have hGood : E+288*ε+128*c*rate ≤ 1/8 := by linarith only [hEτ,hRateBound,hτ]
  have hx := residualSample_abs_le_two x ω (hErr.trans (hτ.trans (by norm_num))) hxy
  have hy (j : ℕ) (i : Fin 2) : |biasVaryingReturn ((j : ℤ)+1) ω i| ≤ 2 :=
    (residual_abs_le_three_halves ω _ _).trans (by norm_num)
  have hxy' (j : ℕ) (hj : j < n) (i : Fin 2) :
      |finiteResidualPairPath x ((j : ℤ)+1) i-biasVaryingReturn ((j : ℤ)+1) ω i| ≤ ε := by
    rw [finiteResidualPairPath_apply _ j hj]
    exact hxy ⟨j,hj⟩ i
  obtain ⟨hS,hU⟩ := residualSample_pair_floors θ hn x ω hε hc hr hx hxy hGood
  have hg := initializedResidualGarchInput_shock_bound θ (finiteResidualPairPath x)
    (finiteResidualPairPath_bound x hx)
  have hNorm := standardizedResidualTarget_norm_le_of_shocks_abs_le_four g n (fun j i => by
    simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hg (j.val+1) i) hc hr
  refine ⟨?_,?_,?_⟩
  · have hCont : Continuous (extractedResidualCorrelationLoss θ x c rate) :=
      initializedCorrelationLoss_continuous g S hS hNorm hg n
    obtain ⟨p,_,hp⟩ := (isCompact_univ : IsCompact (Set.univ : Set CorrelationQmlParam)).exists_isMinOn
      Set.univ_nonempty hCont.continuousOn
    exact ⟨p,fun q => hp (Set.mem_univ q)⟩
  · intro p
    let R := correlationNormalizationConstant
    have hR : 0 ≤ R := correlationNormalizationConstant_nonneg
    have h₁ := initializedResidualCorrelationLoss_sample_error θ hε hc hr (finiteResidualPairPath_bound x hx)
      hy hxy' p hS hU
    change |extractedResidualCorrelationLoss θ x c rate p-biasFittedCorrelationLoss θ ω n c rate p| ≤ _ at h₁
    have h₂ := biasFittedCorrelationLoss_reference_error θ ω hn hc hr (hEτ.trans (hτ.trans (by norm_num))) p
    have hA : E+43008*(n : ℝ)⁻¹ ≤ 43009*τ := by linarith only [hEτ,hIτ]
    have hOne : 8397312*(R*(288*ε+128*c*rate)+36*ε) ≤ 8397312*(R*(416*τ)+36*τ) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hRateBound hR)
        (mul_le_mul_of_nonneg_left hErr (by norm_num))) (by norm_num)
    have hTwo : 8397312*(R*(E+43008*(n : ℝ)⁻¹)+224*((n : ℝ)⁻¹+biasFittedMarginalDistance θ)) ≤
        8397312*(R*(43009*τ)+224*τ) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA hR)
        (mul_le_mul_of_nonneg_left hDτ (by norm_num))) (by norm_num)
    refine ((abs_sub_le _ (biasFittedCorrelationLoss θ ω n c rate p) _).trans
      (add_le_add (h₁.trans hOne) (h₂.trans hTwo))).trans_eq ?_
    unfold extractedLossConstant
    change 8397312*(R*(416*τ)+36*τ)+8397312*(R*(43009*τ)+224*τ) =
      8397312*(R*(416+43009)+260)*τ
    ring
  · intro p
    have h := initializedResidualForecast_sample_error θ hε hc hr (finiteResidualPairPath_bound x hx)
      hy hxy' p hS hU
    let s := Real.sqrt (1/8 : ℝ)
    have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
    refine h.trans ?_
    calc
      _ ≤ (2/s)^2*(416*τ)+(4/s)*32*(2*τ/s+2*(416*τ)/(2*s^3)) := by
        change (2/s)^2*(288*ε+128*c*rate)+
          (4/s)*32*(2*ε/s+2*(288*ε+128*c*rate)/(2*s^3)) ≤ _
        gcongr
      _ = extractedForecastConstant*τ := by
        unfold extractedForecastConstant
        change _ = ((2/s)^2*416+(4/s)*32*(2/s+2*416/(2*s^3)))*τ
        ring

private def extractedResidualBadEvent {Ω : Type*} (B ε : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) :
    Set Ω :=
  {ω | τ ≤ ‖B n ω-0‖} ∪ {ω | τ ≤ ‖ε n ω-0‖}

private theorem extractedResidualBadEvent_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {B ε : ℕ → Ω → ℝ}
    (hB : TendstoInMeasure μ B atTop (fun _ => 0))
    (hε : TendstoInMeasure μ ε atTop (fun _ => 0))
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => μ.real (extractedResidualBadEvent B ε τ n)) atTop (𝓝 0) := by
  have h := (tendstoInMeasure_iff_measureReal_norm.mp hB τ hτ).add
    (tendstoInMeasure_iff_measureReal_norm.mp hε τ hτ)
  rw [zero_add] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun _ => measureReal_union_le _ _) h

private theorem extractedResidualGoodEvent_bounds {Ω : Type*} {B ε : ℕ → Ω → ℝ} {τ : ℝ}
    {n : ℕ} {ω : Ω} (h : ω ∉ extractedResidualBadEvent B ε τ n) :
    B n ω ≤ τ ∧ ε n ω ≤ τ := by
  have hB : ‖B n ω-0‖ < τ := lt_of_not_ge (fun hc => h (Or.inl hc))
  have hε : ‖ε n ω-0‖ < τ := lt_of_not_ge (fun hc => h (Or.inr hc))
  rw [sub_zero,Real.norm_eq_abs] at hB hε
  exact ⟨(le_abs_self _).trans hB.le,(le_abs_self _).trans hε.le⟩

set_option maxHeartbeats 1200000 in
/-- The actual correlation objective on extracted residuals has a global
minimum and converges uniformly to the population criterion, with
probability tending to one. Marginal estimates need only be consistent. -/
theorem biasExtractedResidualLoss_uniform_population_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (θ : ℕ → Ω → Fin 2 → MarginalQmlParam)
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hBt : TendstoInMeasure μ (biasConsistentCorrelationSampleBudget_under_map path θ C rate)
      atTop (fun _ => 0))
    (x : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure μ ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path ω) i| ≤ ε n ω)
    {Cmax : ℝ} (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => μ.real {ω |
      let L := extractedResidualCorrelationLoss (θ n ω) (x n ω) (C n ω) (rate n)
      (¬ ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) ∨
      ∃ p : CorrelationQmlParam, η ≤ |L p-biasCorrelationPopulationRisk p|}) atTop (𝓝 0) := by
  let B := biasConsistentCorrelationSampleBudget_under_map path θ C rate
  let K := extractedLossConstant
  have hK : 0 ≤ K := by
    have hR := correlationNormalizationConstant_nonneg
    unfold K extractedLossConstant
    positivity
  let δ := η/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let τ := min (1/3400 : ℝ) (δ/(K+1))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hProd : K*τ < δ := by
    have hh := (le_div_iff₀ (show 0 < K+1 by positivity)).mp
      (show τ ≤ δ/(K+1) from min_le_right _ _)
    linarith only [hh,hτ]
  let A (n : ℕ) := extractedResidualBadEvent B ε τ n
  let E₀ (n : ℕ) : Set (SeedPath 3) := {z | ∃ p : CorrelationQmlParam,
    δ ≤ |biasStationaryCorrelationAverage p n z-biasCorrelationPopulationRisk p|}
  let E (n : ℕ) := path ⁻¹' E₀ n
  have hLimit := (extractedResidualBadEvent_tendsto hBt hErr hτ).add
    (measureReal_preimage_tendsto_zero hLaw E₀ (biasStationaryCorrelationAverage_uniform hδ))
  rw [zero_add] at hLimit
  have hThreshold : Tendsto (fun n => Cmax*rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul Cmax
  have hInit : Tendsto (fun n : ℕ => 8397312*correlationNormalizationConstant*192*(n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h.const_mul (8397312*correlationNormalizationConstant*192)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLimit
  filter_upwards [eventually_gt_atTop 0,hThreshold (Iio_mem_nhds hτ),hInit (Iio_mem_nhds hδ)]
    with n hn hTh hStart
  refine (measureReal_mono (s₂ := A n ∪ E n) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hNot
  obtain ⟨hBudget,hErr⟩ := extractedResidualGoodEvent_bounds (B := B) (ε := ε) (τ := τ)
    (fun h : ω ∈ A n => hNot (Or.inl h))
  obtain ⟨hEx,hL,_⟩ := biasExtractedResidual_good_sample (θ n ω) hn (x n ω) (path ω)
    (hε n ω) (hC n ω).1 (hr n) (hxy n ω) (min_le_left _ _) hErr
    ((mul_le_mul_of_nonneg_right (hC n ω).2 (hr n)).trans hTh.le) hBudget
  rcases hω with hω | ⟨p,hp⟩
  · exact hω hEx
  let L := extractedResidualCorrelationLoss (θ n ω) (x n ω) (C n ω) (rate n) p
  let R := biasReferenceCorrelationLoss (path ω) n p
  let S := biasStationaryCorrelationAverage p n (path ω)
  let P := biasCorrelationPopulationRisk p
  have h₁ : |L-R| < δ := (hL p).trans_lt hProd
  have h₂ : |R-S| < δ := (biasReferenceCorrelationLoss_initialization_error p n (path ω)).trans_lt hStart
  have h₃ : |S-P| < δ := lt_of_not_ge (fun hc => hNot (Or.inr ⟨p,hc⟩))
  have hTri := (abs_sub_le L R P).trans (add_le_add le_rfl (abs_sub_le R S P))
  change η ≤ |L-P| at hp
  dsimp only [δ] at h₁ h₂ h₃
  linarith only [hp,hTri,h₁,h₂,h₃]

theorem biasExtractedResidualLoss_uniform_population
    (θ : ℕ → SeedPath 3 → Fin 2 → MarginalQmlParam)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ)
    (hBt : TendstoInMeasure biasPathLaw (biasConsistentCorrelationSampleBudget θ C rate) atTop (fun _ => 0))
    (x : (n : ℕ) → SeedPath 3 → Fin n → Fin 2 → ℝ) (ε : ℕ → SeedPath 3 → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure biasPathLaw ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε n ω)
    {Cmax : ℝ} (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω |
      let L := extractedResidualCorrelationLoss (θ n ω) (x n ω) (C n ω) (rate n)
      (¬ ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) ∨
      ∃ p : CorrelationQmlParam, η ≤ |L p-biasCorrelationPopulationRisk p|}) atTop (𝓝 0) :=
  biasExtractedResidualLoss_uniform_population_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) θ C rate hBt x ε hε hErr hxy hC hr hRate hη

private theorem low_weight_tail_of_population_control
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (L : ℕ → Ω → CorrelationQmlParam → ℝ)
    (select : ℕ → Ω → CorrelationQmlParam)
    (hSelect : ∀ n ω, (∃ p : CorrelationQmlParam, ∀ q, L n ω p ≤ L n ω q) →
      ∀ q, L n ω (select n ω) ≤ L n ω q)
    (hL : Tendsto (fun n : ℕ => μ.real {ω |
      (¬ ∃ p : CorrelationQmlParam, ∀ q, L n ω p ≤ L n ω q) ∨
      ∃ p : CorrelationQmlParam, (1/500000 : ℝ) ≤ |L n ω p-biasCorrelationPopulationRisk p|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ.real {ω | biasCorrelationEffectiveWeight (select n ω) ≤ 27/100})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)) hL
  intro ω hω
  by_contra hNot
  let p := select n ω
  let q := biasPopulationBenchmarkParam
  have hp : biasCorrelationEffectiveWeight p ≤ 27/100 := hω
  have hGap := biasCorrelationRisk_low_weight_gap p hp
  have hEx : ∃ v : CorrelationQmlParam, ∀ w, L n ω v ≤ L n ω w := by
    by_contra hc
    exact hNot (Or.inl hc)
  have hMin : L n ω p ≤ L n ω q := hSelect n ω hEx q
  have hSmall (v : CorrelationQmlParam) :
      |L n ω v-biasCorrelationPopulationRisk v| < (1/500000 : ℝ) :=
    lt_of_not_ge (fun hv => hNot (Or.inr ⟨v,hv⟩))
  have h₁ := (abs_lt.mp (hSmall p)).1
  have h₂ := (abs_lt.mp (hSmall q)).2
  change (1/250000 : ℝ) ≤ biasCorrelationPopulationRisk p-biasCorrelationPopulationRisk q at hGap
  linarith only [hMin,hGap,h₁,h₂]

set_option maxHeartbeats 1100000 in
theorem biasExtractedResidualForecast_tendsto_reference_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (θ : ℕ → Ω → Fin 2 → MarginalQmlParam)
    (hθ : TendstoInMeasure μ (fun n ω => biasFittedMarginalDistance (θ n ω))
      atTop (fun _ => 0))
    (x : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure μ ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path ω) i| ≤ ε n ω)
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → Ω → CorrelationQmlParam) :
    TendstoInMeasure μ (fun n ω =>
      (extractedResidualDccBlock (θ n ω) (x n ω) (C n ω) (rate n) (select n ω)).covariance (n+1) -
      (biasVaryingRefittedBlock n (path ω) (select n ω).val.1 (select n ω).val.2
        (C n ω) (rate n) 1).covariance (n+1)) atTop (fun _ => 0) := by
  let a (n : ℕ) (ω : Ω) := (select n ω).val.1
  let b (n : ℕ) (ω : Ω) := (select n ω).val.2
  let F (n : ℕ) (ω : Ω) :=
    (extractedResidualDccBlock (θ n ω) (x n ω) (C n ω) (rate n) (select n ω)).covariance (n+1)
  let G (n : ℕ) (ω : Ω) := (biasSampleFittedDccBlock n (θ n ω) (path ω) (a n ω) (b n ω)
    (C n ω) (rate n) 1).covariance (n+1)
  let O (n : ℕ) (ω : Ω) := (biasVaryingRefittedBlock n (path ω) (a n ω) (b n ω)
    (C n ω) (rate n) 1).covariance (n+1)
  let B := biasConsistentCorrelationSampleBudget_under_map path θ C rate
  have hBt := biasConsistentCorrelationSampleBudget_tendsto_under_map μ path hLaw θ hθ C rate hC hr hRate
  have hCore : TendstoInMeasure μ (fun n ω => G n ω-O n ω) atTop (fun _ => 0) := by
    apply biasConsistentMarginalDccBlock_terminal_tendsto_under_map μ path θ hθ a b C (fun _ _ => 1) rate
      (B := 3/4) (by norm_num) hr hRate hC
    · intro n ω
      obtain ⟨ha,hb,hab,hB⟩ := correlationQmlParam_bounds (select n ω)
      exact ⟨ha,hb,hab.trans (by norm_num),hB,by norm_num⟩
    · intro _ _ i
      simp
  have hThreshold : Tendsto (fun n => Cmax*rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul Cmax
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun η hη => ?_
  let K := extractedForecastConstant
  have hK : 0 ≤ K := by unfold K extractedForecastConstant; positivity
  let δ := η/2
  have hδ : 0 < δ := half_pos hη
  let τ := min (1/3400 : ℝ) (δ/(K+1))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hProd : K*τ < δ := by
    have hh := (le_div_iff₀ (show 0 < K+1 by positivity)).mp
      (show τ ≤ δ/(K+1) from min_le_right _ _)
    linarith only [hh,hτ]
  let A (n : ℕ) := extractedResidualBadEvent B ε τ n
  let E (n : ℕ) := {ω | δ ≤ ‖G n ω-O n ω-0‖}
  have hLimit := (extractedResidualBadEvent_tendsto hBt hErr hτ).add
    (tendstoInMeasure_iff_measureReal_norm.mp hCore δ hδ)
  rw [zero_add] at hLimit
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLimit
  filter_upwards [eventually_gt_atTop 0,hThreshold (Iio_mem_nhds hτ)] with n hn hTh
  refine (measureReal_mono (s₂ := A n ∪ E n) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hNot
  obtain ⟨hBudget,hE⟩ := extractedResidualGoodEvent_bounds (B := B) (ε := ε) (τ := τ)
    (fun h : ω ∈ A n => hNot (Or.inl h))
  obtain ⟨_,_,hPred⟩ := biasExtractedResidual_good_sample (θ n ω) hn (x n ω) (path ω)
    (hε n ω) (hC n ω).1 (hr n) (hxy n ω) (min_le_left _ _) hE
    ((mul_le_mul_of_nonneg_right (hC n ω).2 (hr n)).trans hTh.le) hBudget
  have h₁ : ‖F n ω-G n ω‖ < δ := (hPred (select n ω)).trans_lt hProd
  have h₂ : ‖G n ω-O n ω‖ < δ := by
    have h : ‖G n ω-O n ω-0‖ < δ := lt_of_not_ge (fun hc => hNot (Or.inr hc))
    simpa only [sub_zero] using h
  have hTri := norm_sub_le_norm_sub_add_norm_sub (F n ω) (G n ω) (O n ω)
  change η ≤ ‖F n ω-O n ω-0‖ at hω
  rw [sub_zero] at hω
  dsimp only [δ] at h₁ h₂
  linarith only [hω,hTri,h₁,h₂]

theorem biasExtractedResidualForecast_tendsto_reference
    (θ : ℕ → SeedPath 3 → Fin 2 → MarginalQmlParam)
    (hθ : TendstoInMeasure biasPathLaw (fun n ω => biasFittedMarginalDistance (θ n ω))
      atTop (fun _ => 0))
    (x : (n : ℕ) → SeedPath 3 → Fin n → Fin 2 → ℝ) (ε : ℕ → SeedPath 3 → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure biasPathLaw ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε n ω)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam) :
    TendstoInMeasure biasPathLaw (fun n ω =>
      (extractedResidualDccBlock (θ n ω) (x n ω) (C n ω) (rate n) (select n ω)).covariance (n+1) -
      (biasVaryingRefittedBlock n ω (select n ω).val.1 (select n ω).val.2
        (C n ω) (rate n) 1).covariance (n+1)) atTop (fun _ => 0) :=
  biasExtractedResidualForecast_tendsto_reference_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) θ hθ x ε hε hErr hxy C rate hC hr hRate select

set_option maxHeartbeats 1000000 in
/-- The error stays bounded away from zero with fixed positive probability
when both stages are reoptimized on the perturbed sample. No independence
between the original residuals and the extracted sample is required. -/
theorem biasExtractedResidualRefit_terminal_risk_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw) (fit : BiasMarginalFit)
    (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n)
    (x : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure μ ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path ω) i| ≤ ε n ω)
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → Ω → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := extractedResidualCorrelationLoss (extractedResidualMarginalParameters fit (x n ω))
        (x n ω) (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ μ.real {ω | (1/16000 : ℝ) ≤
      ‖(extractedResidualDccBlock (extractedResidualMarginalParameters fit (x n ω)) (x n ω)
        (C n ω) (rate n) (select n ω)).covariance (n+1) - biasVaryingCovariance (↑(n+1) : ℤ) (path ω)‖} := by
  let θ (n : ℕ) (ω : Ω) := extractedResidualMarginalParameters fit (x n ω)
  let L (n : ℕ) (ω : Ω) := extractedResidualCorrelationLoss (θ n ω) (x n ω) (C n ω) (rate n)
  have hθ := biasExtractedResidualMarginalDistance_tendsto_under_map μ path hLaw fit hFit x ε hε hxy hErr
  have hB := biasConsistentCorrelationSampleBudget_tendsto_under_map μ path hLaw θ hθ C rate hC hr hRate
  have hL := biasExtractedResidualLoss_uniform_population_under_map μ path hLaw θ C rate hB x ε hε hErr hxy hC hr hRate
    (η := 1/500000) (by norm_num)
  have hW := low_weight_tail_of_population_control L select hSelect hL
  exact biasCorrelationHighWeight_forecast_risk_under_map μ path hLaw C rate hC hr hRate select hW _
    (biasExtractedResidualForecast_tendsto_reference_under_map μ path hLaw θ hθ x ε hε hErr hxy
      C rate hC hr hRate select)

theorem biasExtractedResidualRefit_terminal_risk (fit : BiasMarginalFit)
    (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n)
    (x : (n : ℕ) → SeedPath 3 → Fin n → Fin 2 → ℝ) (ε : ℕ → SeedPath 3 → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure biasPathLaw ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε n ω)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := extractedResidualCorrelationLoss (extractedResidualMarginalParameters fit (x n ω))
        (x n ω) (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ biasPathLaw.real {ω | (1/16000 : ℝ) ≤
      ‖(extractedResidualDccBlock (extractedResidualMarginalParameters fit (x n ω)) (x n ω)
        (C n ω) (rate n) (select n ω)).covariance (n+1) - biasVaryingCovariance (↑(n+1) : ℤ) ω‖} :=
  biasExtractedResidualRefit_terminal_risk_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) fit hFit x ε hε hErr hxy C rate hC hr hRate select hSelect

end
end PoetFormal.DCC
