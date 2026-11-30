import PoetFormal.DCCBiasSampleGarch
import PoetFormal.DCCLawPullback

/-! The stationary population objective on the identifiable residual model
has a unique optimum at the true parameter. -/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

theorem biasVaryingReturn_sq_le_two (i : Fin 2) (ω : SeedPath 3) (t : ℤ) :
    (biasVaryingReturn t ω i)^2 ≤ 2 := by
  have ha : |biasShockPath t ω i| ≤ 7/5 := biasInnovation_abs_le _ _ _ _
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  rw [biasVaryingReturn_sq]
  exact (mul_le_of_le_one_left (sq_nonneg _) (biasVaryingVariance_bounds t ω i).2).trans
    (hs.trans (by norm_num))

def biasMarginalQmlPrediction (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) (ω : SeedPath 3) : ℝ :=
  marginalQmlStationaryVariance θ (fun s => biasVaryingReturn s ω i) t

def biasMarginalQmlPeriodLoss (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) (ω : SeedPath 3) : ℝ :=
  marginalGaussianLoss (biasMarginalQmlPrediction i θ t ω) (biasVaryingReturn t ω i)

def biasMarginalQmlPopulationRisk (i : Fin 2) (θ : MarginalQmlParam) : ℝ :=
  ∫ ω, biasMarginalQmlPeriodLoss i θ 0 ω ∂biasPathLaw

theorem biasMarginalQmlPrediction_bounds (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) (ω : SeedPath 3) :
    (1/4 : ℝ) ≤ biasMarginalQmlPrediction i θ t ω ∧ biasMarginalQmlPrediction i θ t ω ≤ 4 :=
  marginalQmlStationaryVariance_bounds θ _ (biasVaryingReturn_sq_le_two i ω) t

theorem biasMarginalQmlPrediction_true (i : Fin 2) (t : ℤ) (ω : SeedPath 3) :
    biasMarginalQmlPrediction i trueMarginalQmlParam t ω = biasVaryingVariance t ω i := by
  apply marginalQmlStationaryVariance_unique trueMarginalQmlParam _ _ (biasVaryingReturn_sq_le_two i ω)
  · intro s
    have h := biasVaryingVariance_bounds s ω i
    exact ⟨(by norm_num : (1/4 : ℝ) ≤ 1/2).trans h.1,h.2.trans (by norm_num)⟩
  · exact fun s => biasVaryingVariance_garch_recursion s ω i

private theorem measurable_return_past (t s : ℤ) (hs : s < t) :
    Measurable[biasVaryingReturnPast t] (biasVaryingReturn s) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le s (le_iSup_of_le (Set.mem_Iic.mpr (by omega)) le_rfl)

theorem biasMarginalQmlPrediction_measurable_past (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    Measurable[biasVaryingReturnPast t] (biasMarginalQmlPrediction i θ t) := by
  letI : MeasurableSpace (SeedPath 3) := biasVaryingReturnPast t
  change Measurable (fun ω : SeedPath 3 => ∑' k : ℕ, θ.val.2.2^k*
    (θ.val.1+θ.val.2.1*(biasVaryingReturn (t-1-(k : ℤ)) ω i)^2))
  apply Measurable.tsum
  intro k
  have h := (measurable_pi_apply i).comp (measurable_return_past t (t-1-(k : ℤ)) (by omega))
  exact measurable_const.mul (measurable_const.add (measurable_const.mul (h.pow_const 2)))

private theorem returnPast_le (t : ℤ) : biasVaryingReturnPast t ≤ (inferInstance : MeasurableSpace (SeedPath 3)) := by
  rw [biasVaryingReturnPast_eq]
  exact (biasShockPast_le t).trans (seedPast_le 3 t)

theorem biasMarginalQmlPeriodLoss_measurable (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    Measurable (biasMarginalQmlPeriodLoss i θ t) := by
  have hv := (biasMarginalQmlPrediction_measurable_past i θ t).mono (returnPast_le t) le_rfl
  have hx := (measurable_pi_apply i).comp (biasVaryingReturn_measurable t)
  exact hv.log.add ((hx.pow_const 2).div hv)

theorem biasMarginalQmlPeriodLoss_abs_le (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) (ω : SeedPath 3) :
    |biasMarginalQmlPeriodLoss i θ t ω| ≤ 11 :=
  marginalGaussianLoss_abs_le (biasMarginalQmlPrediction_bounds i θ t ω).1
    (biasMarginalQmlPrediction_bounds i θ t ω).2 (biasVaryingReturn_sq_le_two i ω t)

private theorem biasMarginalQmlPeriodLoss_integrable (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    Integrable (biasMarginalQmlPeriodLoss i θ t) biasPathLaw :=
  (integrable_const (11 : ℝ)).mono' (biasMarginalQmlPeriodLoss_measurable i θ t).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using biasMarginalQmlPeriodLoss_abs_le i θ t ω)

private theorem biasMarginalQmlPeriodLoss_shift (i : Fin 2) (θ : MarginalQmlParam) (t k : ℤ) (ω : SeedPath 3) :
    biasMarginalQmlPeriodLoss i θ t (fun j => ω (j+k)) = biasMarginalQmlPeriodLoss i θ (t+k) ω := by
  unfold biasMarginalQmlPeriodLoss
  rw [biasVaryingReturn_shift]
  congr 1
  change (∑' n : ℕ, θ.val.2.2^n*(θ.val.1+θ.val.2.1*
      (biasVaryingReturn (t-1-(n : ℤ)) (fun j => ω (j+k)) i)^2)) =
    ∑' n : ℕ, θ.val.2.2^n*(θ.val.1+θ.val.2.1*(biasVaryingReturn (t+k-1-(n : ℤ)) ω i)^2)
  apply tsum_congr
  intro n
  rw [biasVaryingReturn_shift,show t-1-(n : ℤ)+k = t+k-1-(n : ℤ) by omega]

theorem biasMarginalQmlPopulationRisk_eq_integral (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    biasMarginalQmlPopulationRisk i θ = ∫ ω, biasMarginalQmlPeriodLoss i θ t ω ∂biasPathLaw := by
  let S (ω : SeedPath 3) : SeedPath 3 := fun j => ω (j+t)
  have hm : Measurable S := by fun_prop
  have hShift : biasPathLaw.map S = biasPathLaw := IIDSourceProcess.shift_law biasSeedLaw t
  unfold biasMarginalQmlPopulationRisk
  nth_rw 1 [← hShift]
  rw [integral_map hm.aemeasurable (biasMarginalQmlPeriodLoss_measurable i θ 0).aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simpa only [S,zero_add] using biasMarginalQmlPeriodLoss_shift i θ 0 t ω

theorem biasMarginalQmlPopulationRisk_parameter_error (i : Fin 2) (θ ψ : MarginalQmlParam) :
    |biasMarginalQmlPopulationRisk i θ-biasMarginalQmlPopulationRisk i ψ| ≤ 504*dist θ ψ := by
  unfold biasMarginalQmlPopulationRisk
  rw [← integral_sub (biasMarginalQmlPeriodLoss_integrable i θ 0) (biasMarginalQmlPeriodLoss_integrable i ψ 0)]
  rw [← Real.norm_eq_abs]
  have hB (ω : SeedPath 3) : ‖biasMarginalQmlPeriodLoss i θ 0 ω-biasMarginalQmlPeriodLoss i ψ 0 ω‖ ≤
      504*dist θ ψ := by
      rw [Real.norm_eq_abs]
      have h := marginalGaussianLoss_variance_error (biasMarginalQmlPrediction_bounds i θ 0 ω).1
        (biasMarginalQmlPrediction_bounds i ψ 0 ω).1 (biasVaryingReturn_sq_le_two i ω 0)
      exact h.trans ((mul_le_mul_of_nonneg_left (marginalQmlStationaryVariance_parameter_error θ ψ _
        (biasVaryingReturn_sq_le_two i ω) 0) (by norm_num)).trans_eq (by ring))
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := biasPathLaw) (Eventually.of_forall hB)

theorem biasMarginalQmlPopulationRisk_continuous (i : Fin 2) : Continuous (biasMarginalQmlPopulationRisk i) := by
  have h : LipschitzWith 504 (biasMarginalQmlPopulationRisk i) := LipschitzWith.of_dist_le_mul fun θ ψ => by
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using biasMarginalQmlPopulationRisk_parameter_error i θ ψ
  exact h.continuous

private theorem prediction_sqError_integrable (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    Integrable (fun ω => (biasMarginalQmlPrediction i θ t ω-biasVaryingVariance t ω i)^2) biasPathLaw := by
  have hθ := (biasMarginalQmlPrediction_measurable_past i θ t).mono (returnPast_le t) le_rfl
  have hv := (biasVaryingVariance_measurable_returnPast t t le_rfl i).mono (returnPast_le t) le_rfl
  refine (integrable_const (25 : ℝ)).mono' ((hθ.sub hv).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  change |biasMarginalQmlPrediction i θ t ω-biasVaryingVariance t ω i|^2 ≤ 25
  have hf := biasMarginalQmlPrediction_bounds i θ t ω
  have ht := biasVaryingVariance_bounds t ω i
  have h : |biasMarginalQmlPrediction i θ t ω-biasVaryingVariance t ω i| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith only [hf.1,hf.2,ht.1,ht.2]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)

set_option maxHeartbeats 500000 in
theorem biasMarginalQmlPopulationRisk_sq_error (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    (∫ ω, (biasMarginalQmlPrediction i θ t ω-biasVaryingVariance t ω i)^2 ∂biasPathLaw) ≤
      256*(biasMarginalQmlPopulationRisk i θ-biasMarginalQmlPopulationRisk i trueMarginalQmlParam) := by
  have h := biasVaryingGaussianRisk_controls_sq_error t i (biasMarginalQmlPrediction i θ t)
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1 : ℝ) ≤ 4)
    (biasMarginalQmlPrediction_measurable_past i θ t) (biasMarginalQmlPrediction_bounds i θ t)
  simp_rw [← biasMarginalQmlPrediction_true i t] at h
  change _ ≤ 16*(4 : ℝ)^2*(∫ ω, biasMarginalQmlPeriodLoss i θ t ω-
    biasMarginalQmlPeriodLoss i trueMarginalQmlParam t ω ∂biasPathLaw) at h
  rw [integral_sub (biasMarginalQmlPeriodLoss_integrable i θ t)
    (biasMarginalQmlPeriodLoss_integrable i trueMarginalQmlParam t),
    ← biasMarginalQmlPopulationRisk_eq_integral i θ t,
    ← biasMarginalQmlPopulationRisk_eq_integral i trueMarginalQmlParam t] at h
  simpa only [biasMarginalQmlPrediction_true i t] using h.trans_eq (by ring)

set_option maxHeartbeats 500000 in
/-- Any population minimizer equals the true GARCH parameter, with all
three coefficients allowed to vary on the compact fitting domain. -/
theorem biasMarginalQmlPopulationRisk_unique (i : Fin 2) (θ : MarginalQmlParam)
    (h : biasMarginalQmlPopulationRisk i θ ≤ biasMarginalQmlPopulationRisk i trueMarginalQmlParam) :
    θ = trueMarginalQmlParam := by
  have hAe (t : ℤ) : biasMarginalQmlPrediction i θ t =ᵐ[biasPathLaw] fun ω => biasVaryingVariance t ω i := by
    have hu := biasMarginalQmlPopulationRisk_sq_error i θ t
    have h₀ : 0 ≤ ∫ ω, (biasMarginalQmlPrediction i θ t ω-biasVaryingVariance t ω i)^2 ∂biasPathLaw :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hz : (∫ ω, (biasMarginalQmlPrediction i θ t ω-biasVaryingVariance t ω i)^2 ∂biasPathLaw) = 0 := by
      linarith only [hu,h,h₀]
    have hZ := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (prediction_sqError_integrable i θ t)).1 hz
    filter_upwards [hZ] with ω hw
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hw)
  have hRec (t : ℤ) : ∀ᵐ ω ∂biasPathLaw, biasVaryingVariance (t+1) ω i =
      θ.val.1+θ.val.2.1*(biasVaryingReturn t ω i)^2+θ.val.2.2*biasVaryingVariance t ω i := by
    filter_upwards [hAe t,hAe (t+1)] with ω h0 h1
    have he := marginalQmlStationaryVariance_recursion θ (fun s => biasVaryingReturn s ω i)
      (biasVaryingReturn_sq_le_two i ω) (t+1)
    change biasMarginalQmlPrediction i θ (t+1) ω = θ.val.1+
      θ.val.2.1*(biasVaryingReturn (t+1-1) ω i)^2+θ.val.2.2*biasMarginalQmlPrediction i θ (t+1-1) ω at he
    simpa only [add_sub_cancel_right,h0,h1] using he
  obtain ⟨hω,hα,hβ⟩ := biasVaryingGarch_parameters_identified i θ.val.1 θ.val.2.1 θ.val.2.2 hRec
  apply Subtype.ext
  exact Prod.ext hω (Prod.ext hα hβ)

def biasMarginalQmlSample (i : Fin 2) (n : ℕ) (ω : SeedPath 3) : Fin n → ℝ :=
  fun k => biasVaryingReturn ((k.val : ℤ)+1) ω i

def biasMarginalQmlStationaryAverage (i : Fin 2) (θ : MarginalQmlParam) (n : ℕ) (ω : SeedPath 3) : ℝ :=
  marginalQmlStationaryLoss θ (fun t => biasVaryingReturn t ω i) n

set_option maxHeartbeats 600000 in
/-- The parameter modulus turns pointwise convergence in probability of
stationary objectives into uniform convergence over the compact box. -/
theorem biasMarginalQmlStationaryAverage_uniform (i : Fin 2)
    (hPoint : ∀ θ : MarginalQmlParam, TendstoInMeasure biasPathLaw
      (biasMarginalQmlStationaryAverage i θ) atTop (fun _ => biasMarginalQmlPopulationRisk i θ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω | ∃ θ : MarginalQmlParam,
      ε ≤ |biasMarginalQmlStationaryAverage i θ n ω-biasMarginalQmlPopulationRisk i θ|}) atTop (𝓝 0) := by
  classical
  let r : ℝ := ε/4032
  have hr : 0 < r := by positivity
  obtain ⟨S,_,hS,hCover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set MarginalQmlParam)) hr
  let F := hS.toFinset
  let E (n : ℕ) (ψ : MarginalQmlParam) : Set (SeedPath 3) := {ω |
    ε/2 ≤ |biasMarginalQmlStationaryAverage i ψ n ω-biasMarginalQmlPopulationRisk i ψ|}
  have hE (ψ : MarginalQmlParam) : Tendsto (fun n => biasPathLaw.real (E n ψ)) atTop (𝓝 0) := by
    simpa only [E,Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp (hPoint ψ) _ (half_pos hε))
  have hSum : Tendsto (fun n => ∑ ψ ∈ F, biasPathLaw.real (E n ψ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F (fun ψ _ => hE ψ)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_) hSum
  refine (measureReal_mono (s₂ := ⋃ ψ ∈ F, E n ψ) ?_ (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le F _)
  rintro ω ⟨θ,hθ⟩
  obtain ⟨ψ,hψS,hψ⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_univ θ))
  have hd : dist θ ψ < r := hψ
  have hψF : ψ ∈ F := hS.mem_toFinset.mpr hψS
  refine Set.mem_iUnion₂.mpr ⟨ψ,hψF,?_⟩
  have ha := marginalQmlStationaryLoss_parameter_error θ ψ (fun t => biasVaryingReturn t ω i)
    (biasVaryingReturn_sq_le_two i ω) n
  have hp := biasMarginalQmlPopulationRisk_parameter_error i ψ θ
  rw [dist_comm ψ θ] at hp
  let U (x : MarginalQmlParam) := biasMarginalQmlStationaryAverage i x n ω
  let V (x : MarginalQmlParam) := biasMarginalQmlPopulationRisk i x
  have hTri : |U θ-V θ| ≤ |U θ-U ψ|+|U ψ-V ψ|+|V ψ-V θ| := by
    rw [show U θ-V θ = ((U θ-U ψ)+(U ψ-V ψ))+(V ψ-V θ) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  change ε ≤ |U θ-V θ| at hθ
  change |U θ-U ψ| ≤ 504*dist θ ψ at ha
  change |V ψ-V θ| ≤ 504*dist θ ψ at hp
  change ε/2 ≤ |U ψ-V ψ|
  change dist θ ψ < ε/4032 at hd
  linarith only [hd,hθ,hTri,ha,hp,hε]

set_option maxHeartbeats 650000 in
/-- A vanishing objective gap on the original residuals is sufficient for
consistency. The candidate can be estimated from a different residual path. -/
theorem biasMarginalQmlApproximateEstimator_tendsto_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw) (i : Fin 2)
    (est : ℕ → Ω → MarginalQmlParam) (err : ℕ → Ω → ℝ)
    (hFit : ∀ n ω,
      let x : ℕ → ℝ := fun j => biasVaryingReturn ((j : ℤ)+1) (path ω) i
      marginalQmlLoss (est n ω) x n ≤ marginalQmlLoss trueMarginalQmlParam x n+err n ω)
    (hErr : TendstoInMeasure μ err atTop (fun _ => 0))
    (hPoint : ∀ θ : MarginalQmlParam, TendstoInMeasure biasPathLaw
      (biasMarginalQmlStationaryAverage i θ) atTop (fun _ => biasMarginalQmlPopulationRisk i θ)) :
    TendstoInMeasure μ est atTop (fun _ => trueMarginalQmlParam) := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  let Bad := {θ : MarginalQmlParam | ε ≤ dist θ trueMarginalQmlParam}
  by_cases hBad : Bad.Nonempty
  · have hClosed : IsClosed Bad := isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hCompact := isCompact_univ.of_isClosed_subset hClosed (Set.subset_univ _)
    obtain ⟨θB,hθB,hMin⟩ := hCompact.exists_isMinOn hBad (biasMarginalQmlPopulationRisk_continuous i).continuousOn
    let F := biasMarginalQmlPopulationRisk i
    let δ := F θB-F trueMarginalQmlParam
    have hδ : 0 < δ := by
      apply sub_pos.mpr
      by_contra! h
      have he := biasMarginalQmlPopulationRisk_unique i θB h
      have hd : ε ≤ dist θB trueMarginalQmlParam := hθB
      rw [he,dist_self] at hd
      exact (not_le_of_gt hε) hd
    let e := δ/5
    have he : 0 < e := by positivity
    have hU := measureReal_preimage_tendsto_zero hLaw
      (fun n => {z | ∃ θ : MarginalQmlParam,
        e ≤ |biasMarginalQmlStationaryAverage i θ n z-F θ|})
      (biasMarginalQmlStationaryAverage_uniform i hPoint he)
    have hE := tendstoInMeasure_iff_measureReal_norm.mp hErr e he
    have hT := hU.add hE
    rw [add_zero] at hT
    have hInit := tendsto_const_div_atTop_nhds_zero_nat (432 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hT
    filter_upwards [hInit (Iio_mem_nhds he)] with n hn
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro ω hω
    by_contra hBadEvent
    let θhat := est n ω
    have hEst : θhat ∈ Bad := hω
    have hPop : F θB ≤ F θhat := hMin hEst
    let x (t : ℤ) := biasVaryingReturn t (path ω) i
    let y (j : ℕ) := x ((j : ℤ)+1)
    let S (θ : MarginalQmlParam) := biasMarginalQmlStationaryAverage i θ n (path ω)
    have hNo (θ : MarginalQmlParam) : |S θ-F θ| < e := by
      exact lt_of_not_ge (fun hc => hBadEvent (Or.inl ⟨θ,hc⟩))
    have hSmall : err n ω < e := by
      have h := lt_of_not_ge (fun hc : e ≤ ‖err n ω-0‖ => hBadEvent (Or.inr hc))
      exact (le_abs_self _).trans_lt (by simpa only [sub_zero,Real.norm_eq_abs] using h)
    have hInit' (θ : MarginalQmlParam) : |marginalQmlLoss θ y n-S θ| ≤ 216/(n : ℝ) :=
      marginalQmlLoss_initialization_error θ x (biasVaryingReturn_sq_le_two i (path ω)) n
    have hMLE : marginalQmlLoss θhat y n ≤ marginalQmlLoss trueMarginalQmlParam y n+err n ω :=
      hFit n ω
    have hn' : 432/(n : ℝ) < e := hn
    have hDouble : 216/(n : ℝ)+216/(n : ℝ) = 432/(n : ℝ) := by ring
    have hBound : F θhat ≤ F trueMarginalQmlParam+3*e+432/(n : ℝ) := by
      linarith only [(abs_lt.mp (hNo θhat)).1,(abs_lt.mp (hNo trueMarginalQmlParam)).2,
        (abs_le.mp (hInit' θhat)).1,(abs_le.mp (hInit' trueMarginalQmlParam)).2,hMLE,hDouble,hSmall]
    dsimp only [e,δ] at hn' hBound hδ
    linarith only [hBound,hPop,hn',hδ]
  · have hEmpty (n : ℕ) : {ω | ε ≤ dist (est n ω) trueMarginalQmlParam} =
      (∅ : Set Ω) := by
      ext ω
      constructor
      · intro h
        exact False.elim (hBad ⟨_,h⟩)
      · exact False.elim
    simp only [hEmpty,measureReal_empty]
    exact tendsto_const_nhds

theorem biasMarginalQmlApproximateEstimator_tendsto_of_pointwise (i : Fin 2)
    (est : ℕ → SeedPath 3 → MarginalQmlParam) (err : ℕ → SeedPath 3 → ℝ)
    (hFit : ∀ n ω,
      let x : ℕ → ℝ := fun j => biasVaryingReturn ((j : ℤ)+1) ω i
      marginalQmlLoss (est n ω) x n ≤ marginalQmlLoss trueMarginalQmlParam x n+err n ω)
    (hErr : TendstoInMeasure biasPathLaw err atTop (fun _ => 0))
    (hPoint : ∀ θ : MarginalQmlParam, TendstoInMeasure biasPathLaw
      (biasMarginalQmlStationaryAverage i θ) atTop (fun _ => biasMarginalQmlPopulationRisk i θ)) :
    TendstoInMeasure biasPathLaw est atTop (fun _ => trueMarginalQmlParam) :=
  biasMarginalQmlApproximateEstimator_tendsto_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) i est err hFit hErr hPoint

theorem biasMarginalQmlEstimator_tendsto_of_pointwise (i : Fin 2)
    (fit : ∀ n : ℕ, (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (hPoint : ∀ θ : MarginalQmlParam, TendstoInMeasure biasPathLaw
      (biasMarginalQmlStationaryAverage i θ) atTop (fun _ => biasMarginalQmlPopulationRisk i θ)) :
    TendstoInMeasure biasPathLaw (fun n ω => fit n (biasMarginalQmlSample i n ω)) atTop
      (fun _ => trueMarginalQmlParam) := by
  refine biasMarginalQmlApproximateEstimator_tendsto_of_pointwise i _ (fun _ _ => 0)
    (fun n ω => ?_) ?_ hPoint
  · let x (j : ℕ) := biasVaryingReturn ((j : ℤ)+1) ω i
    change marginalQmlLoss (fit n (fun k : Fin n => x k.val)) x n ≤
      marginalQmlLoss trueMarginalQmlParam x n+0
    rw [add_zero]
    exact hFit n x trueMarginalQmlParam
  · refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    simp [not_le_of_gt hε]

private theorem shock_sq_of_same_seed (i : Fin 2) (t : ℤ) {x y : SeedPath 3} (h : x t = y t) :
    (biasShockPath t x i)^2 = (biasShockPath t y i)^2 := by
  simp only [biasShockPath,biasInnovation_square,h]

private theorem shock_sq_le_two (i : Fin 2) (ω : SeedPath 3) (t : ℤ) : (biasShockPath t ω i)^2 ≤ 2 := by
  have h : |biasShockPath t ω i| ≤ 7/5 := biasInnovation_abs_le _ _ _ _
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num : (7/5 : ℝ)^2 ≤ 2)

theorem biasVaryingVariance_forgets_seed_past (i : Fin 2) (s : ℤ) (x y : SeedPath 3)
    (h : ∀ t ≥ s, x t = y t) (k : ℕ) :
    |biasVaryingVariance (s+(k : ℤ)) x i-biasVaryingVariance (s+(k : ℤ)) y i| ≤ (1/2 : ℝ)^k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pow_zero]
    rw [abs_le]
    have hx := biasVaryingVariance_bounds s x i
    have hy := biasVaryingVariance_bounds s y i
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  | succ k ih =>
    let t := s+(k : ℤ)
    have ht : s ≤ t := by dsimp [t]; omega
    have he : s+((k+1 : ℕ) : ℤ) = t+1 := by dsimp [t]; omega
    have hs := shock_sq_of_same_seed i t (h t ht)
    have hRec (w : SeedPath 3) : biasVaryingVariance (t+1) w i =
        1/2+(1/4+(1/8)*(biasShockPath t w i)^2)*biasVaryingVariance t w i := by
      rw [biasVaryingVariance_garch_recursion (t+1),add_sub_cancel_right,biasVaryingReturn_sq]
      ring
    let m := (1/4 : ℝ)+(1/8)*(biasShockPath t x i)^2
    have hm₀ : 0 ≤ m := by dsimp [m]; positivity
    have hm₁ : m ≤ 1/2 := by dsimp [m]; linarith only [shock_sq_le_two i x t]
    rw [he,hRec x,hRec y,← hs]
    change |(1/2+m*biasVaryingVariance t x i)-(1/2+m*biasVaryingVariance t y i)| ≤ _
    rw [show (1/2+m*biasVaryingVariance t x i)-(1/2+m*biasVaryingVariance t y i) =
      m*(biasVaryingVariance t x i-biasVaryingVariance t y i) by ring,abs_mul,abs_of_nonneg hm₀,pow_succ]
    exact (mul_le_mul hm₁ ih (abs_nonneg _) (by norm_num)).trans_eq (mul_comm _ _)

theorem biasVaryingReturn_square_forgets_seed_past (i : Fin 2) (s : ℤ) (x y : SeedPath 3)
    (h : ∀ t ≥ s, x t = y t) (k : ℕ) :
    |(biasVaryingReturn (s+(k : ℤ)) x i)^2-(biasVaryingReturn (s+(k : ℤ)) y i)^2| ≤ 2*(1/2 : ℝ)^k := by
  let t := s+(k : ℤ)
  have ht : s ≤ t := by dsimp [t]; omega
  change |(biasVaryingReturn t x i)^2-(biasVaryingReturn t y i)^2| ≤ _
  rw [biasVaryingReturn_sq,biasVaryingReturn_sq,← shock_sq_of_same_seed i t (h t ht),← sub_mul,
    abs_mul,abs_of_nonneg (sq_nonneg (biasShockPath t x i))]
  exact (mul_le_mul (biasVaryingVariance_forgets_seed_past i s x y h k) (shock_sq_le_two i x t)
    (sq_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 500000 in
theorem biasMarginalQmlPrediction_forgets_seed_past (i : Fin 2) (θ : MarginalQmlParam) (s : ℤ)
    (x y : SeedPath 3) (h : ∀ t ≥ s, x t = y t) (k : ℕ) :
    |biasMarginalQmlPrediction i θ (s+(k : ℤ)) x-biasMarginalQmlPrediction i θ (s+(k : ℤ)) y| ≤
      (4+(k : ℝ))*(1/2 : ℝ)^k := by
  have ha := θ.property.1.2.1
  have ha' := θ.property.2.2.1
  have hb := θ.property.1.2.2
  have hb' := θ.property.2.2.2
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pow_zero,mul_one]
    rw [abs_le]
    have hx := biasMarginalQmlPrediction_bounds i θ s x
    have hy := biasMarginalQmlPrediction_bounds i θ s y
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  | succ k ih =>
    let t := s+(k : ℤ)
    have he : s+((k+1 : ℕ) : ℤ) = t+1 := by dsimp [t]; omega
    have hRec (ω : SeedPath 3) : biasMarginalQmlPrediction i θ (t+1) ω =
        θ.val.1+θ.val.2.1*(biasVaryingReturn t ω i)^2+θ.val.2.2*biasMarginalQmlPrediction i θ t ω := by
      have h' := marginalQmlStationaryVariance_recursion θ (fun j => biasVaryingReturn j ω i)
        (biasVaryingReturn_sq_le_two i ω) (t+1)
      simpa only [add_sub_cancel_right,biasMarginalQmlPrediction] using h'
    let e := (biasVaryingReturn t x i)^2-(biasVaryingReturn t y i)^2
    let d := biasMarginalQmlPrediction i θ t x-biasMarginalQmlPrediction i θ t y
    have hSplit : biasMarginalQmlPrediction i θ (t+1) x-biasMarginalQmlPrediction i θ (t+1) y =
        θ.val.2.1*e+θ.val.2.2*d := by rw [hRec x,hRec y]; dsimp [e,d]; ring
    rw [he,hSplit,Nat.cast_succ,pow_succ]
    calc
      _ ≤ θ.val.2.1*|e|+θ.val.2.2*|d| := by
        have hh := abs_add_le (θ.val.2.1*e) (θ.val.2.2*d)
        rwa [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at hh
      _ ≤ (1/4)*(2*(1/2 : ℝ)^k)+(1/2)*((4+(k : ℝ))*(1/2 : ℝ)^k) := add_le_add
        (mul_le_mul ha' (biasVaryingReturn_square_forgets_seed_past i s x y h k) (abs_nonneg _) (by norm_num))
        (mul_le_mul hb' ih (abs_nonneg _) (by norm_num))
      _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Changing only seeds before s affects the Gaussian criterion at s+k
by an explicitly summable amount, uniformly over the fit domain. -/
theorem biasMarginalQmlPeriodLoss_forgets_seed_past (i : Fin 2) (θ : MarginalQmlParam) (s : ℤ)
    (x y : SeedPath 3) (h : ∀ t ≥ s, x t = y t) (k : ℕ) :
    |biasMarginalQmlPeriodLoss i θ (s+(k : ℤ)) x-biasMarginalQmlPeriodLoss i θ (s+(k : ℤ)) y| ≤
      (152+36*(k : ℝ))*(1/2 : ℝ)^k := by
  let t := s+(k : ℤ)
  let v := biasMarginalQmlPrediction i θ t x
  let w := biasMarginalQmlPrediction i θ t y
  let p := biasVaryingReturn t x i
  let q := biasVaryingReturn t y i
  have hv : (1/4 : ℝ) ≤ v := (biasMarginalQmlPrediction_bounds i θ t x).1
  have hw : (1/4 : ℝ) ≤ w := (biasMarginalQmlPrediction_bounds i θ t y).1
  have hw₀ := (by norm_num : (0 : ℝ) < 1/4).trans_le hw
  have hVar := (marginalGaussianLoss_variance_error hv hw (biasVaryingReturn_sq_le_two i x t)).trans
    (mul_le_mul_of_nonneg_left (biasMarginalQmlPrediction_forgets_seed_past i θ s x y h k) (by norm_num : (0 : ℝ) ≤ 36))
  have hX : |marginalGaussianLoss w p-marginalGaussianLoss w q| ≤ 8*(1/2 : ℝ)^k := by
    rw [show marginalGaussianLoss w p-marginalGaussianLoss w q = (p^2-q^2)/w by
      unfold marginalGaussianLoss; rw [sub_div]; ring,abs_div,abs_of_pos hw₀]
    exact ((div_le_div_of_nonneg_right (biasVaryingReturn_square_forgets_seed_past i s x y h k) hw₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1/4) hw)).trans_eq (by ring)
  change |marginalGaussianLoss v p-marginalGaussianLoss w q| ≤ _
  rw [← sub_add_sub_cancel (marginalGaussianLoss v p) (marginalGaussianLoss w p) (marginalGaussianLoss w q)]
  exact (abs_add_le _ _).trans ((add_le_add hVar hX).trans_eq (by ring))

end
end PoetFormal.DCC
