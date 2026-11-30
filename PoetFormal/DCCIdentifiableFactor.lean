import PoetFormal.DCCFullObservedCovariance
import PoetFormal.DCCBiasSampleGarchLaw

/-! Bounded, independently signed factors with three identifiable GARCH(1,1)
coefficients. Independent copies can supply the observed factor, the latent
factor, and independent panel noise. Only finite-sample OLS standardizes a
design column; the marginal likelihood here always uses the original data. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix

namespace PoetFormal.DCC

noncomputable section

/-- A fresh sign at each date preserves the full squared path of an
identifiable scalar GARCH. The dispersion is bounded away from zero. -/
def identifiableFactor (i : Fin 2) (t : ℤ) (w : JointBiasPath) : ℝ :=
  encodedObservedFactor (w.1 t) * biasVaryingReturn t w.2 i

theorem identifiableFactor_sq (i : Fin 2) (t : ℤ) (w : JointBiasPath) :
    (identifiableFactor i t w)^2 = (biasVaryingReturn t w.2 i)^2 := by
  unfold identifiableFactor
  rw [mul_pow, show (encodedObservedFactor (w.1 t))^2 = 1 from biasSign_sq _, one_mul]

theorem identifiableFactor_sq_bounds (i : Fin 2) (t : ℤ) (w : JointBiasPath) :
    (1/50 : ℝ) ≤ (identifiableFactor i t w)^2 ∧ (identifiableFactor i t w)^2 ≤ 2 := by
  rw [identifiableFactor_sq]
  refine ⟨?_, biasVaryingReturn_sq_le_two i w.2 t⟩
  have hsq : (1/25 : ℝ) ≤ (biasShockPath t w.2 i)^2 := by
    change (1/25 : ℝ) ≤ (biasInnovation _ _ _ i)^2
    rw [biasInnovation_square]
    fin_cases i <;> cases hs : ((w.2 t).2.2 2) <;> norm_num [biasAmplitude, hs]
  rw [biasVaryingReturn_sq]
  exact (by norm_num : (1/50 : ℝ) = (1/2)*(1/25)).le.trans
    (mul_le_mul (biasVaryingVariance_bounds t w.2 i).1 hsq (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (biasVaryingVariance_bounds t w.2 i).1))

theorem identifiableFactor_measurable (i : Fin 2) (t : ℤ) :
    Measurable (identifiableFactor i t) :=
  (((measurable_of_countable encodedObservedFactor).comp (measurable_pi_apply (X := fun _ : ℤ => Bool) t)).comp
    measurable_fst).mul (((measurable_pi_apply i).comp (biasVaryingReturn_measurable t)).comp measurable_snd)

theorem identifiableFactor_stationary (i : Fin 2) :
    Mixing.IsStrictlyStationary (identifiableFactor i) jointBiasLaw := by
  intro n t k
  let sh (w : JointBiasPath) : JointBiasPath := ((fun s => w.1 (s+k)), fun s => w.2 (s+k))
  have hs : MeasurePreserving sh jointBiasLaw jointBiasLaw :=
    MeasurePreserving.prod
      (show MeasurePreserving (fun (x : ℤ → Bool) s => x (s+k)) observedSignPathLaw observedSignPathLaw from
        ⟨by fun_prop, IIDSourceProcess.shift_law (uniformOn (Set.univ : Set Bool)) k⟩)
      (show MeasurePreserving (fun (x : SeedPath 3) s => x (s+k)) biasPathLaw biasPathLaw from
        ⟨by fun_prop, IIDSourceProcess.shift_law biasSeedLaw k⟩)
  have hm : Measurable (fun (w : JointBiasPath) (j : Fin n) => identifiableFactor i (t j) w) :=
    measurable_pi_iff.mpr fun j => identifiableFactor_measurable i (t j)
  have h := congrArg (Measure.map (fun (w : JointBiasPath) (j : Fin n) => identifiableFactor i (t j) w)) hs.map_eq
  rw [Measure.map_map hm hs.measurable] at h
  simpa only [Function.comp_def, sh, identifiableFactor, biasVaryingReturn_shift] using h

theorem identifiableFactor_garch (i : Fin 2) (t : ℤ) (w : JointBiasPath) :
    biasVaryingVariance (t+1) w.2 i = 1/2+(1/8)*(identifiableFactor i t w)^2+
      (1/4)*biasVaryingVariance t w.2 i := by
  simpa only [identifiableFactor_sq, add_sub_cancel_right] using
    biasVaryingVariance_garch_recursion (t+1) w.2 i

/-- Identification is over the whole three-coefficient recurrence, including
an arbitrary intercept and both lag coefficients. -/
theorem identifiableFactor_parameters_identified (i : Fin 2) (ω α β : ℝ)
    (h : ∀ t : ℤ, ∀ᵐ w ∂jointBiasLaw, biasVaryingVariance (t+1) w.2 i =
      ω + α*(identifiableFactor i t w)^2 + β*biasVaryingVariance t w.2 i) :
    ω = 1/2 ∧ α = 1/8 ∧ β = 1/4 := by
  apply biasVaryingGarch_parameters_identified i
  intro t
  have hm (s : ℤ) : Measurable (fun z => biasVaryingVariance s z i) :=
    (biasVaryingVariance_measurable_past s i).mono ((biasShockPast_le s).trans (seedPast_le 3 s)) le_rfl
  have hx := (measurable_pi_apply i).comp (biasVaryingReturn_measurable t)
  have hp : MeasurePreserving Prod.snd jointBiasLaw biasPathLaw := measurePreserving_snd
  have hs : MeasurableSet {z : SeedPath 3 | biasVaryingVariance (t+1) z i =
      ω + α*(biasVaryingReturn t z i)^2 + β*biasVaryingVariance t z i} :=
    measurableSet_eq_fun (hm (t+1))
      ((measurable_const.add (measurable_const.mul (hx.pow_const 2))).add (measurable_const.mul (hm t)))
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable hs).2
  simpa only [identifiableFactor_sq] using h t

abbrev identifiableFactorPast (i : Fin 2) (t : ℤ) : MeasurableSpace JointBiasPath :=
  Mixing.pastSigma (identifiableFactor i) (t-1)

private abbrev factorUpper (t : ℤ) : MeasurableSpace JointBiasPath :=
  @Prod.instMeasurableSpace (ℤ → Bool) (SeedPath 3) inferInstance (biasVaryingReturnPast t)

private theorem factorUpper_le (t : ℤ) : factorUpper t ≤
    (inferInstance : MeasurableSpace JointBiasPath) :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (jointReturnPast_le t))

private theorem factorPast_le_upper (i : Fin 2) (t : ℤ) : identifiableFactorPast i t ≤ factorUpper t := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hr : Measurable[biasVaryingReturnPast t] (biasVaryingReturn s) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
  have hu := (measurable_of_countable encodedObservedFactor).comp
    (measurable_pi_apply (X := fun _ : ℤ => Bool) s)
  exact ((hu.comp (@measurable_fst _ _ inferInstance (biasVaryingReturnPast t))).mul
    (((measurable_pi_apply i).comp hr).comp
      (@measurable_snd (ℤ → Bool) _ inferInstance (biasVaryingReturnPast t)))).comap_le

/-- The variance is a function of past scalar factor observations. -/
theorem identifiableFactor_variance_measurable_past (i : Fin 2) (t : ℤ) :
    Measurable[identifiableFactorPast i t] (fun w => biasVaryingVariance t w.2 i) := by
  let θ := trueMarginalQmlParam
  have he : (fun w : JointBiasPath => biasVaryingVariance t w.2 i) =
      fun w => ∑' k : ℕ, θ.val.2.2^k*(θ.val.1+θ.val.2.1*(identifiableFactor i (t-1-(k : ℤ)) w)^2) := by
    funext w
    simp_rw [identifiableFactor_sq]
    exact (biasMarginalQmlPrediction_true i t w.2).symm
  rw [he]
  let : MeasurableSpace JointBiasPath := identifiableFactorPast i t
  refine Measurable.tsum fun k => ?_
  have hm : Measurable (identifiableFactor i (t-1-(k : ℤ))) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le (t-1-(k : ℤ))
      (le_iSup_of_le (Set.mem_Iic.mpr (by omega)) le_rfl))
  exact measurable_const.mul (measurable_const.add (measurable_const.mul (hm.pow_const 2)))

theorem identifiableFactor_condMean (i : Fin 2) (t : ℤ) :
    jointBiasLaw[identifiableFactor i t | identifiableFactorPast i t] =ᵐ[jointBiasLaw] 0 := by
  let sign (w : JointBiasPath) := encodedObservedFactor (w.1 t)
  let y (w : JointBiasPath) := biasVaryingReturn t w.2 i
  have hsign : Measurable[factorUpper t] sign :=
    ((measurable_of_countable encodedObservedFactor).comp (measurable_pi_apply (X := fun _ : ℤ => Bool) t)).comp
      (@measurable_fst (ℤ → Bool) _ inferInstance (biasVaryingReturnPast t))
  have hInt := (jointTrueResidual_integrable t i).comp_snd observedSignPathLaw
  have hAll : Integrable (identifiableFactor i t) jointBiasLaw := by
    refine Integrable.of_bound (identifiableFactor_measurable i t).aestronglyMeasurable 2 (.of_forall fun w => ?_)
    change |identifiableFactor i t w| ≤ 2
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (identifiableFactor_sq_bounds i t w).2.trans (by norm_num)
  have hZero : jointBiasLaw[y | factorUpper t] =ᵐ[jointBiasLaw] (fun _ => 0) :=
    condExp_snd_pairedInformation observedSignPathLaw biasPathLaw le_rfl (jointReturnPast_le t)
      (jointTrueResidual_integrable t i) stronglyMeasurable_const (biasVaryingReturn_condMean t i)
  have hMul := condExp_mul_of_stronglyMeasurable_left (μ := jointBiasLaw) (m := factorUpper t)
    hsign.stronglyMeasurable (show Integrable (sign*y) jointBiasLaw from hAll) hInt
  have he : jointBiasLaw[identifiableFactor i t | factorUpper t] =ᵐ[jointBiasLaw] 0 := by
    filter_upwards [hMul, hZero] with w hw hz
    change jointBiasLaw[sign*y | factorUpper t] w = 0
    simpa only [Pi.mul_apply, show jointBiasLaw[y | factorUpper t] w = 0 from hz, mul_zero] using hw
  exact (condExp_condExp_of_le (factorPast_le_upper i t) (factorUpper_le t)).symm.trans
    ((condExp_congr_ae he).trans (by simp))

theorem identifiableFactor_condSecond (i : Fin 2) (t : ℤ) :
    jointBiasLaw[(fun w => (identifiableFactor i t w)^2) | identifiableFactorPast i t] =ᵐ[jointBiasLaw]
      fun w => biasVaryingVariance t w.2 i := by
  have hu : jointBiasLaw[(fun w => biasVaryingReturn t w.2 i * biasVaryingReturn t w.2 i) |
      factorUpper t] =ᵐ[jointBiasLaw] fun w => biasVaryingCovariance t w.2 i i :=
    condExp_snd_pairedInformation observedSignPathLaw biasPathLaw le_rfl (jointReturnPast_le t)
      (jointTrueResidual_pair_integrable t i i) (jointTrueCovariance_measurable t i i).stronglyMeasurable
      (biasVaryingReturn_condCovariance t i i)
  have he : jointBiasLaw[(fun w => (identifiableFactor i t w)^2) | factorUpper t] =ᵐ[jointBiasLaw]
      fun w => biasVaryingVariance t w.2 i := by
    simp_rw [identifiableFactor_sq, pow_two]
    simpa only [biasVaryingCovariance_diagonal] using hu
  have ht := condExp_condExp_of_le (μ := jointBiasLaw) (f := fun w => (identifiableFactor i t w)^2)
    (factorPast_le_upper i t) (factorUpper_le t)
  refine ht.symm.trans ((condExp_congr_ae he).trans ?_)
  rw [condExp_of_stronglyMeasurable ((factorPast_le_upper i t).trans (factorUpper_le t))
    (identifiableFactor_variance_measurable_past i t).stronglyMeasurable (integrable_condExp.congr he)]

theorem identifiableFactor_unconditional_second (i : Fin 2) (t : ℤ) :
    (∫ w, (identifiableFactor i t w)^2 ∂jointBiasLaw) = 4/5 := by
  let X (s : ℤ) (w : JointBiasPath) := (identifiableFactor i s w)^2
  let H (s : ℤ) (w : JointBiasPath) := biasVaryingVariance s w.2 i
  have hXI (s : ℤ) : Integrable (X s) jointBiasLaw :=
    Integrable.of_bound ((identifiableFactor_measurable i s).pow_const 2).aestronglyMeasurable 2
      (.of_forall fun w => by
        change ‖(identifiableFactor i s w)^2‖ ≤ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (identifiableFactor i s w))]
        exact (identifiableFactor_sq_bounds i s w).2)
  have hHI (s : ℤ) : Integrable (H s) jointBiasLaw :=
    integrable_condExp.congr (identifiableFactor_condSecond i s)
  have hEH (s : ℤ) : (∫ w, X s w ∂jointBiasLaw) = ∫ w, H s w ∂jointBiasLaw := by
    have h := integral_congr_ae (identifiableFactor_condSecond i s)
    rw [integral_condExp ((factorPast_le_upper i s).trans (factorUpper_le s))] at h
    exact h
  have hStation : (∫ w, X (t+1) w ∂jointBiasLaw) = ∫ w, X t w ∂jointBiasLaw := by
    have hproj : MeasurePreserving Prod.snd jointBiasLaw biasPathLaw := measurePreserving_snd
    let Y (s : ℤ) (z : SeedPath 3) := (biasVaryingReturn s z i)^2
    have hY (s : ℤ) : Measurable (Y s) := ((measurable_pi_apply i).comp (biasVaryingReturn_measurable s)).pow_const 2
    have hXY (s : ℤ) : (∫ w, X s w ∂jointBiasLaw) = ∫ z, Y s z ∂biasPathLaw := by
      simp_rw [X, identifiableFactor_sq]
      calc
        _ = ∫ z, Y s z ∂jointBiasLaw.map Prod.snd :=
          (integral_map hproj.measurable.aemeasurable (hY s).aestronglyMeasurable).symm
        _ = _ := by rw [hproj.map_eq]
    rw [hXY, hXY]
    let sh (z : SeedPath 3) (s : ℤ) := z (s+1)
    have hs : MeasurePreserving sh biasPathLaw biasPathLaw := ⟨by fun_prop, IIDSourceProcess.shift_law biasSeedLaw 1⟩
    have hShift : (fun z => Y t (sh z)) = Y (t+1) := by
      funext z
      simp only [Y, sh, biasVaryingReturn_shift]
    rw [← hShift]
    calc
      _ = ∫ z, Y t z ∂biasPathLaw.map sh :=
        (integral_map hs.measurable.aemeasurable (hY t).aestronglyMeasurable).symm
      _ = _ := by rw [hs.map_eq]
  have hr (w : JointBiasPath) : H (t+1) w = 1/2+(1/8)*X t w+(1/4)*H t w :=
    identifiableFactor_garch i t w
  have hRec := integral_congr_ae (μ := jointBiasLaw) (Eventually.of_forall hr)
  have hAdd : Integrable (fun w => 1/2+(1/8)*X t w) jointBiasLaw :=
    (integrable_const (1/2 : ℝ)).add ((hXI t).const_mul (1/8 : ℝ))
  rw [integral_add hAdd ((hHI t).const_mul (1/4 : ℝ)),
    integral_add (integrable_const (1/2 : ℝ)) ((hXI t).const_mul (1/8 : ℝ)), integral_const, integral_const_mul,
    integral_const_mul] at hRec
  simp only [probReal_univ, one_smul] at hRec
  change (∫ w, X t w ∂jointBiasLaw) = 4/5
  linarith only [hRec, hStation, hEH (t+1), hEH t]

/-- The latent factor must have unconditional second moment one in (2.3).
Its normalization changes the intercept to 5/8. -/
def identifiableLatentFactor (i : Fin 2) (t : ℤ) (w : JointBiasPath) : ℝ :=
  Real.sqrt (5/4 : ℝ)*identifiableFactor i t w

theorem identifiableLatentFactor_normalized (i : Fin 2) (t : ℤ) :
    (∫ w, (identifiableLatentFactor i t w)^2 ∂jointBiasLaw) = 1 := by
  simp only [identifiableLatentFactor, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5/4)]
  rw [integral_const_mul, identifiableFactor_unconditional_second]
  norm_num

theorem identifiableLatentFactor_garch (i : Fin 2) (t : ℤ) (w : JointBiasPath) :
    (5/4)*biasVaryingVariance (t+1) w.2 i = 5/8+(1/8)*(identifiableLatentFactor i t w)^2+
      (1/4)*((5/4)*biasVaryingVariance t w.2 i) := by
  rw [identifiableFactor_garch i t w]
  simp only [identifiableLatentFactor, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5/4)]
  ring

theorem identifiableLatentFactor_identified (i : Fin 2) (ω α β : ℝ)
    (h : ∀ t : ℤ, ∀ᵐ w ∂jointBiasLaw, (5/4)*biasVaryingVariance (t+1) w.2 i =
      ω + α*(identifiableLatentFactor i t w)^2 + β*((5/4)*biasVaryingVariance t w.2 i)) :
    ω = 5/8 ∧ α = 1/8 ∧ β = 1/4 := by
  have hScaled := identifiableFactor_parameters_identified i ((4/5)*ω) α β (by
    intro t
    filter_upwards [h t] with w hw
    simp only [identifiableLatentFactor, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5/4)] at hw
    linarith only [hw])
  exact ⟨by linarith only [hScaled.1], hScaled.2⟩

/-- A sample-based variance recursion, its initialized likelihood, and
their global minimizers only see the squared data. -/
theorem factorMarginalVariance_eq_of_sq (θ : MarginalQmlParam) (x y : ℕ → ℝ)
    (h : ∀ j, (x j)^2 = (y j)^2) (n : ℕ) :
    marginalQmlVariance θ x n = marginalQmlVariance θ y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [marginalQmlVariance, marginalQmlVariance, h n, ih]

theorem factorMarginalLoss_eq_of_sq (θ : MarginalQmlParam) (x y : ℕ → ℝ)
    (h : ∀ j, (x j)^2 = (y j)^2) (n : ℕ) :
    marginalQmlLoss θ x n = marginalQmlLoss θ y n := by
  unfold marginalQmlLoss marginalGaussianLoss
  simp_rw [factorMarginalVariance_eq_of_sq θ x y h, h]

def identifiableFactorQmlPath (i : Fin 2) (w : JointBiasPath) (k : ℕ) : ℝ :=
  identifiableFactor i ((k : ℤ)+1) w

/-- Any fit whose loss is at most the true parameter's loss is consistent
for the parameters and the forecast. This includes every global minimizer
over any compact feasible subset of the parameter box containing the truth. -/
theorem identifiableFactor_fitted_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (src : Ω → JointBiasPath)
    (hsrc : MeasurePreserving (fun z => (src z).2) μ biasPathLaw) (i : Fin 2)
    (est : ℕ → Ω → MarginalQmlParam)
    (hFit : ∀ n z, marginalQmlLoss (est n z) (identifiableFactorQmlPath i (src z)) n ≤
      marginalQmlLoss trueMarginalQmlParam (identifiableFactorQmlPath i (src z)) n) :
    TendstoInMeasure μ est atTop (fun _ => trueMarginalQmlParam) ∧
    TendstoInMeasure μ (fun n z => marginalQmlVariance (est n z) (identifiableFactorQmlPath i (src z)) n -
      biasVaryingVariance ((n : ℤ)+1) (src z).2 i) atTop (fun _ => 0) := by
  let x (z : Ω) (j : ℕ) := biasVaryingReturn ((j : ℤ)+1) (src z).2 i
  have hx (z : Ω) (j : ℕ) : (identifiableFactorQmlPath i (src z) j)^2 = (x z j)^2 :=
    identifiableFactor_sq _ _ _
  have hPar : TendstoInMeasure μ est atTop (fun _ => trueMarginalQmlParam) := by
    apply biasMarginalQmlApproximateEstimator_tendsto_under_map μ _ hsrc i est (fun _ _ => 0)
    · intro n z
      simpa only [factorMarginalLoss_eq_of_sq _ _ _ (hx z), add_zero] using hFit n z
    · exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => tendsto_const_nhds)
    · exact biasMarginalQmlStationaryAverage_tendsto i
  refine ⟨hPar, tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_⟩
  have hInit : Tendsto (fun n : ℕ => 3*(1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (tendstoInMeasure_iff_measureReal_dist.mp hPar (ε/28) (by positivity))
  filter_upwards [hInit (Iio_mem_nhds (half_pos hε))] with n hn
  refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
  have hE := biasMarginalQmlVariance_error i (est n z) (src z).2 n
  change ε ≤ ‖marginalQmlVariance (est n z) (identifiableFactorQmlPath i (src z)) n -
    biasVaryingVariance ((n : ℤ)+1) (src z).2 i - 0‖ at hz
  rw [sub_zero, Real.norm_eq_abs, factorMarginalVariance_eq_of_sq _ _ _ (hx z)] at hz
  change ε/28 ≤ dist (est n z) trueMarginalQmlParam
  change 3*(1/2 : ℝ)^n < ε/2 at hn
  change |marginalQmlVariance (est n z) (x z) n - _| ≤ _ at hE
  linarith only [hz, hE, hn]

end
end PoetFormal.DCC
