import PoetFormal.DCCJointResidualRefit

/-! The population principal block after conditioning on the history of
all returns and the observable factor, with independent extra coordinates. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MeasureTheory

namespace PoetFormal.DCC

noncomputable section

private theorem condExp_fst_mul_zero {α β : Type*}
    [ma : MeasurableSpace α] [mb : MeasurableSpace β]
    (ν : Measure α) (μ : Measure β) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {na : MeasurableSpace α} {nb : MeasurableSpace β} (ha : na ≤ ma) (hb : nb ≤ mb)
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f ν)
    (hInt : Integrable[@Prod.instMeasurableSpace α β ma mb]
      (fun w : α × β => f w.1 * g w.2) (@Measure.prod α β ma mb ν μ))
    (hZero : @condExp α ℝ na ma _ _ ν f =ᵐ[ν] fun _ => 0) :
    @condExp (α × β) ℝ (@Prod.instMeasurableSpace α β na nb)
      (@Prod.instMeasurableSpace α β ma mb) _ _ (@Measure.prod α β ma mb ν μ)
        (fun w : α × β => f w.1 * g w.2)
      =ᵐ[@Measure.prod α β ma mb ν μ] fun _ => 0 := by
  let : MeasurableSpace α := ma
  let : MeasurableSpace β := mb
  let m : MeasurableSpace (α × β) := @Prod.instMeasurableSpace α β na nb
  have hm : m ≤ @Prod.instMeasurableSpace α β ma mb :=
    sup_le_sup (MeasurableSpace.comap_mono ha) (MeasurableSpace.comap_mono hb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hInt
    (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs' := hm s hs
  rw [integral_zero, ← integral_indicator hs', integral_prod_symm _ (hInt.indicator hs')]
  symm
  refine (integral_congr_ae (g := fun _ : β => (0 : ℝ))
    (.of_forall fun y => ?_)).trans (integral_zero β ℝ)
  let slice := (fun x : α => (x, y)) ⁻¹' s
  have hSlice : MeasurableSet[na] slice := (@measurable_prodMk_right α β na nb y) hs
  have hInd : (fun x : α => s.indicator (fun w : α × β => f w.1 * g w.2) (x, y)) =
      fun x => slice.indicator f x * g y := by
    funext x
    by_cases hx : (x, y) ∈ s <;> simp [slice, Set.indicator, hx]
  rw [hInd, integral_mul_const, integral_indicator (ha _ hSlice)]
  have hz : ∫ x in slice, f x ∂ν = 0 := by
    rw [← setIntegral_condExp ha hf hSlice]
    exact (integral_congr_ae (hZero.filter_mono ae_restrict_le)).trans (integral_zero α ℝ)
  rw [hz, zero_mul]

private def signAt (t : ℤ) (v : ℤ → Bool) : ℝ := encodedObservedFactor (v t)

private theorem signAt_measurable (t : ℤ) : Measurable (signAt t) :=
  (measurable_of_countable encodedObservedFactor).comp (measurable_pi_apply t)

private theorem signAt_abs (t : ℤ) (v : ℤ → Bool) : |signAt t v| = 1 := by
  cases h : v t <;> norm_num [signAt, encodedObservedFactor, h]

private theorem signAt_condMean (t : ℤ) :
    observedSignPathLaw[signAt t | jointSignPast t] =ᵐ[observedSignPathLaw] fun _ => 0 := by
  let ν := uniformOn (Set.univ : Set Bool)
  let e : (ℤ → Bool) → Bool := fun ω => ω t
  have he : Measurable e := measurable_pi_apply t
  have hV : Measurable[MeasurableSpace.comap e inferInstance] (signAt t) :=
    (measurable_of_countable encodedObservedFactor).comp (Measurable.of_comap_le le_rfl)
  have hd : Disjoint ({t} : Set ℤ) (Set.Iic (t-1)) := by simp
  have hi := indep_iSup_of_disjoint (fun s : ℤ =>
    (measurable_pi_apply (X := fun _ : ℤ => Bool) s).comap_le)
    (IIDSourceProcess.independent ν) hd
  have hInd : Indep (MeasurableSpace.comap e inferInstance) (jointSignPast t) observedSignPathLaw := by
    simpa only [iSup_singleton, e, jointSignPast, Mixing.pastSigma, observedSignPathLaw,
      IIDSourceProcess.law, ν] using hi
  have h := condExp_indep_eq he.comap_le (jointSignPast_le t) hV.stronglyMeasurable hInd
  have hMean : ∫ v, signAt t v ∂observedSignPathLaw = 0 := by
    have hMap : observedSignPathLaw.map e = ν := IIDSourceProcess.eval_law ν t
    calc
      _ = ∫ b, encodedObservedFactor b ∂observedSignPathLaw.map e :=
        (integral_map he.aemeasurable
          (measurable_of_countable encodedObservedFactor).aestronglyMeasurable).symm
      _ = _ := by
        rw [hMap, show ν = uniformOn (Set.univ : Set Bool) from rfl, uniformOn_integral_real]
        norm_num [Fintype.sum_bool, encodedObservedFactor]
  simpa only [hMean] using h

theorem observedSignPath_condMean (t : ℤ) :
    observedSignPathLaw[fun w => encodedObservedFactor (w t) | jointSignPast t]
      =ᵐ[observedSignPathLaw] fun _ => (0 : ℝ) := signAt_condMean t

private theorem signAt_integrable (t : ℤ) : Integrable (signAt t) observedSignPathLaw :=
  (integrable_const (1 : ℝ)).mono' (signAt_measurable t).aestronglyMeasurable
    (.of_forall fun v => by rw [Real.norm_eq_abs, signAt_abs])

private theorem jointSign_mul_integrable (t : ℤ) {g : SeedPath 3 → ℝ} (hg : Integrable g biasPathLaw) :
    Integrable (fun w : JointBiasPath => signAt t w.1 * g w.2) jointBiasLaw := by
  refine (hg.abs.comp_snd observedSignPathLaw).mono' ?_ (.of_forall fun w => ?_)
  · exact (((signAt_measurable t).comp measurable_fst).aestronglyMeasurable.mul
      (hg.comp_snd observedSignPathLaw).aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, signAt_abs, one_mul]

private theorem jointSign_mul_condMean (t : ℤ) {g : SeedPath 3 → ℝ} (hg : Integrable g biasPathLaw) :
    jointBiasLaw[(fun w : JointBiasPath => signAt t w.1 * g w.2) | jointBiasPast t]
      =ᵐ[jointBiasLaw] fun _ => 0 :=
  condExp_fst_mul_zero observedSignPathLaw biasPathLaw (jointSignPast_le t) (jointReturnPast_le t)
    (signAt_integrable t) (jointSign_mul_integrable t hg) (signAt_condMean t)

def jointBiasResponse (a : Fin 2 → ℝ) (t : ℤ) (w : JointBiasPath) (i : Fin 2) : ℝ :=
  (jointBiasProtectedObservation a t w).2 i

private def factorReturn (a : Fin 2 → ℝ) (t : ℤ) (i : Fin 2) (w : JointBiasPath) : ℝ :=
  a i * signAt t w.1

private def residualReturn (t : ℤ) (i : Fin 2) (w : JointBiasPath) : ℝ :=
  biasVaryingReturn t w.2 i

private theorem response_eq_factor_add_residual (a : Fin 2 → ℝ) (t : ℤ) (i : Fin 2) :
    (fun w => jointBiasResponse a t w i) = factorReturn a t i + residualReturn t i := by
  funext w
  simp [jointBiasResponse, jointBiasProtectedObservation, factorReturn, residualReturn, signAt, mul_comm]

private theorem factorReturn_integrable (a : Fin 2 → ℝ) (t : ℤ) (i : Fin 2) :
    Integrable (factorReturn a t i) jointBiasLaw :=
  ((signAt_integrable t).comp_fst biasPathLaw).const_mul _

private theorem residualReturn_integrable (t : ℤ) (i : Fin 2) :
    Integrable (residualReturn t i) jointBiasLaw :=
  (jointTrueResidual_integrable t i).comp_snd observedSignPathLaw

private theorem jointFactor_condMean (a : Fin 2 → ℝ) (t : ℤ) (i : Fin 2) :
    jointBiasLaw[factorReturn a t i | jointBiasPast t] =ᵐ[jointBiasLaw] fun _ => 0 := by
  have hz := jointSign_mul_condMean t (integrable_const (1 : ℝ))
  simp only [mul_one] at hz
  change jointBiasLaw[(a i) • (fun w : JointBiasPath => signAt t w.1) | jointBiasPast t] =ᵐ[_] _
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [hz] with w hw
  simp [Pi.smul_apply, hw]

theorem jointBiasResponse_integrable (a : Fin 2 → ℝ) (t : ℤ) (i : Fin 2) :
    Integrable (fun w => jointBiasResponse a t w i) jointBiasLaw := by
  rw [response_eq_factor_add_residual]
  exact (factorReturn_integrable a t i).add (residualReturn_integrable t i)

theorem jointBiasResponse_condMean (a : Fin 2 → ℝ) (t : ℤ) (i : Fin 2) :
    jointBiasLaw[(fun w => jointBiasResponse a t w i) | jointBiasPast t] =ᵐ[jointBiasLaw] fun _ => 0 := by
  rw [response_eq_factor_add_residual]
  refine (condExp_add (factorReturn_integrable a t i) (residualReturn_integrable t i) _).trans ?_
  filter_upwards [jointFactor_condMean a t i, jointBiasResidual_condMean t i] with w hw he
  simpa only [Pi.add_apply, hw, he, zero_add]

private theorem jointFactorResidual_cross_integrable (a : Fin 2 → ℝ) (t : ℤ) (i j : Fin 2) :
    Integrable (factorReturn a t i * residualReturn t j) jointBiasLaw := by
  refine ((jointSign_mul_integrable t (jointTrueResidual_integrable t j)).const_mul (a i)).congr
    (.of_forall fun w => ?_)
  change _ = (a i * signAt t w.1) * biasVaryingReturn t w.2 j
  exact (mul_assoc _ _ _).symm

private theorem jointFactorResidual_cross_condMean (a : Fin 2 → ℝ) (t : ℤ) (i j : Fin 2) :
    jointBiasLaw[factorReturn a t i * residualReturn t j | jointBiasPast t] =ᵐ[jointBiasLaw] fun _ => 0 := by
  have hEq : factorReturn a t i * residualReturn t j =
      (a i) • (fun w : JointBiasPath => signAt t w.1 * biasVaryingReturn t w.2 j) := by
    funext w
    simp [factorReturn, residualReturn, mul_assoc]
  rw [hEq]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [jointSign_mul_condMean t (jointTrueResidual_integrable t j)] with w hw
  simp [Pi.smul_apply, hw]

private theorem response_pair_expansion (a : Fin 2 → ℝ) (t : ℤ) (i j : Fin 2) :
    (fun w => jointBiasResponse a t w i * jointBiasResponse a t w j) =
      ((fun _ => a i * a j) + factorReturn a t i * residualReturn t j) +
        (factorReturn a t j * residualReturn t i + residualReturn t i * residualReturn t j) := by
  rw [show (fun w => jointBiasResponse a t w i * jointBiasResponse a t w j) =
    (fun w => jointBiasResponse a t w i) * (fun w => jointBiasResponse a t w j) from rfl,
    response_eq_factor_add_residual a t i, response_eq_factor_add_residual a t j]
  funext w
  have hSq : (signAt t w.1)^2 = 1 := by rw [← sq_abs, signAt_abs]; norm_num
  simp only [Pi.add_apply, Pi.mul_apply, factorReturn]
  linear_combination (a i*a j) * hSq

theorem jointBiasResponse_pair_integrable (a : Fin 2 → ℝ) (t : ℤ) (i j : Fin 2) :
    Integrable (fun w => jointBiasResponse a t w i * jointBiasResponse a t w j) jointBiasLaw := by
  rw [response_pair_expansion]
  exact ((integrable_const _).add (jointFactorResidual_cross_integrable a t i j)).add
    ((jointFactorResidual_cross_integrable a t j i).add
      ((jointTrueResidual_pair_integrable t i j).comp_snd observedSignPathLaw))

theorem jointBiasResponse_condSecond (a : Fin 2 → ℝ) (t : ℤ) (i j : Fin 2) :
    jointBiasLaw[(fun w => jointBiasResponse a t w i * jointBiasResponse a t w j) | jointBiasPast t]
      =ᵐ[jointBiasLaw] fun w => a i * a j + biasVaryingCovariance t w.2 i j := by
  rw [response_pair_expansion]
  have hij := jointFactorResidual_cross_integrable a t i j
  have hji := jointFactorResidual_cross_integrable a t j i
  have he : Integrable (residualReturn t i * residualReturn t j) jointBiasLaw :=
    (jointTrueResidual_pair_integrable t i j).comp_snd observedSignPathLaw
  have hk : Integrable (fun _ : JointBiasPath => a i * a j) jointBiasLaw := integrable_const _
  refine (condExp_add (hk.add hij) (hji.add he) _).trans ?_
  have h1 := condExp_add hk hij (jointBiasPast t)
  have h2 := condExp_add hji he (jointBiasPast t)
  have hc := condExp_of_stronglyMeasurable (jointBiasPast_le t) stronglyMeasurable_const hk
  filter_upwards [h1, h2, jointFactorResidual_cross_condMean a t i j,
    jointFactorResidual_cross_condMean a t j i, jointBiasResidual_condSecond t i j] with
    w hleft hright hIJ hJI hE
  have hE' : jointBiasLaw[residualReturn t i * residualReturn t j | jointBiasPast t] w =
      biasVaryingCovariance t w.2 i j := hE
  simp only [Pi.add_apply, hleft, hright, hc, hIJ, hJI, hE', add_zero, zero_add]

section ExtraAssets

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

def extendedBiasLaw (ν : Measure Ω) : Measure (Ω × JointBiasPath) := ν.prod jointBiasLaw

instance (ν : Measure Ω) [IsProbabilityMeasure ν] : IsProbabilityMeasure (extendedBiasLaw ν) := by
  unfold extendedBiasLaw
  infer_instance

def extendedBiasObservation (a : Fin 2 → ℝ) (c : Fin d → ℝ)
    (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ) (s : ℤ) (w : Ω × JointBiasPath) :
    Bool × ((Fin 2 ⊕ Fin d) → ℝ) :=
  let p := jointBiasProtectedObservation a s w.2
  (p.1, Sum.elim p.2 (fun i => encodedObservedFactor p.1 * c i + z s w i))

abbrev extendedBiasObservedPast (a : Fin 2 → ℝ) (c : Fin d → ℝ)
    (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ) (t : ℤ) : MeasurableSpace (Ω × JointBiasPath) :=
  Mixing.pastSigma (extendedBiasObservation a c z) (t-1)

abbrev extendedBiasPast (Ω : Type*) [MeasurableSpace Ω] (t : ℤ) :
    MeasurableSpace (Ω × JointBiasPath) :=
  @Prod.instMeasurableSpace Ω JointBiasPath inferInstance (jointBiasPast t)

private theorem extendedBiasPast_le (t : ℤ) :
    extendedBiasPast Ω t ≤ (inferInstance : MeasurableSpace (Ω × JointBiasPath)) :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (jointBiasPast_le t))

private theorem extendedBiasObservedPast_le
    (a : Fin 2 → ℝ) (c : Fin d → ℝ) (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ)
    (t : ℤ) (hz : ∀ s < t, Measurable[extendedBiasPast Ω t] (z s)) :
    extendedBiasObservedPast a c z t ≤ extendedBiasPast Ω t := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hp : Measurable[jointBiasPast t] (jointBiasProtectedObservation a s) := by
    rw [← jointBiasObservedPast_eq a t]
    exact Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
      MeasurableSpace.comap (jointBiasProtectedObservation a k) inferInstance) s hs)
  let : MeasurableSpace (Ω × JointBiasPath) := extendedBiasPast Ω t
  have hp' := hp.comp (@measurable_snd Ω JointBiasPath inferInstance (jointBiasPast t))
  have hz' := hz s (by change s ≤ t-1 at hs; omega)
  have hSign : Measurable[extendedBiasPast Ω t]
      (fun w : Ω × JointBiasPath => encodedObservedFactor (jointBiasProtectedObservation a s w.2).1) :=
    (measurable_of_countable encodedObservedFactor).comp hp'.fst
  have hAll : Measurable[extendedBiasPast Ω t] (fun w : Ω × JointBiasPath =>
      (extendedBiasObservation a c z s w).2) := by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i => exact hp'.snd.eval (a := i)
    | inr i => exact (hSign.mul_const (c i)).add (hz'.eval (a := i))
  exact (hp'.fst.prodMk hAll).comap_le

omit [MeasurableSpace Ω] in
private theorem extendedBiasProtectedPast_le (a : Fin 2 → ℝ) (c : Fin d → ℝ)
    (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ) (t : ℤ) :
    MeasurableSpace.comap Prod.snd (jointBiasPast t) ≤ extendedBiasObservedPast a c z t := by
  rw [← jointBiasObservedPast_eq a t]
  unfold jointBiasObservedPast Mixing.pastSigma
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro s
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro hs
  rw [MeasurableSpace.comap_comp]
  let : MeasurableSpace (Ω × JointBiasPath) := extendedBiasObservedPast a c z t
  have hAll : Measurable[extendedBiasObservedPast a c z t] (extendedBiasObservation a c z s) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
      MeasurableSpace.comap (extendedBiasObservation a c z k) inferInstance) s hs)
  have hP : Measurable[extendedBiasObservedPast a c z t]
      (fun w : Ω × JointBiasPath => fun i : Fin 2 => (extendedBiasObservation a c z s w).2 (Sum.inl i)) :=
    Measurable.of_eval fun i => hAll.snd.eval (a := Sum.inl i)
  exact (hAll.fst.prodMk hP).comap_le

private theorem condExp_extendedBiasHistory (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : Fin 2 → ℝ) (c : Fin d → ℝ) (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ)
    (t : ℤ) (hz : ∀ s < t, Measurable[extendedBiasPast Ω t] (z s)) {f g : JointBiasPath → ℝ}
    (hf : Integrable f jointBiasLaw) (hg : StronglyMeasurable[jointBiasPast t] g)
    (hCond : jointBiasLaw[f | jointBiasPast t] =ᵐ[jointBiasLaw] g) :
    (extendedBiasLaw ν)[(fun w : Ω × JointBiasPath => f w.2) | extendedBiasObservedPast a c z t]
      =ᵐ[extendedBiasLaw ν] fun w => g w.2 := by
  let μ := extendedBiasLaw ν
  let M := extendedBiasObservedPast a c z t
  have hm := extendedBiasObservedPast_le a c z t hz
  have hmTop := extendedBiasPast_le (Ω := Ω) t
  have hLift : μ[(fun w : Ω × JointBiasPath => f w.2) | extendedBiasPast Ω t]
      =ᵐ[μ] fun w => g w.2 :=
    condExp_snd_pairedInformation ν jointBiasLaw le_rfl (jointBiasPast_le t) hf hg hCond
  have hMeas : StronglyMeasurable[M] (fun w : Ω × JointBiasPath => g w.2) :=
    hg.comp_measurable (Measurable.of_comap_le (extendedBiasProtectedPast_le a c z t))
  have hgi := (integrable_condExp.congr hCond).comp_snd ν
  have hTower := condExp_condExp_of_le (μ := μ) (f := fun w : Ω × JointBiasPath => f w.2) hm hmTop
  exact hTower.symm.trans ((condExp_congr_ae hLift).trans
    (Eventually.of_forall (fun w => congrFun (condExp_of_stronglyMeasurable
      (hm.trans hmTop) hMeas hgi) w)))

def extendedBiasConditionalCovariance (ν : Measure Ω) (a : Fin 2 → ℝ) (c : Fin d → ℝ)
    (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ) (t : ℤ) (w : Ω × JointBiasPath) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  let μ := extendedBiasLaw ν
  let H := extendedBiasObservedPast a c z t
  let Y := fun w => (extendedBiasObservation a c z t w).2
  Matrix.of fun i j =>
    μ[(fun w => Y w i * Y w j) | H] w - μ[(fun w => Y w i) | H] w * μ[(fun w => Y w j) | H] w

/-- The full return history leaves the protected covariance unchanged if
the other coordinates reveal only the protected past and independent noise.
The other returns may depend on the protected observations at past dates. -/
theorem extendedBiasConditionalCovariance_protected (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : Fin 2 → ℝ) (c : Fin d → ℝ) (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ)
    (t : ℤ) (hz : ∀ s < t, Measurable[extendedBiasPast Ω t] (z s)) :
    (fun w => (extendedBiasConditionalCovariance ν a c z t w).submatrix Sum.inl Sum.inl)
      =ᵐ[extendedBiasLaw ν] fun w => Matrix.vecMulVec a a + biasVaryingCovariance t w.2.2 := by
  have hMean (i : Fin 2) :=
    condExp_extendedBiasHistory ν a c z t hz (jointBiasResponse_integrable a t i)
      stronglyMeasurable_const (jointBiasResponse_condMean a t i)
  have hSec (i j : Fin 2) :
      (extendedBiasLaw ν)[(fun w : Ω × JointBiasPath =>
        jointBiasResponse a t w.2 i * jointBiasResponse a t w.2 j) | extendedBiasObservedPast a c z t]
      =ᵐ[extendedBiasLaw ν] fun w => a i * a j + biasVaryingCovariance t w.2.2 i j := by
    have hg : Measurable[jointBiasPast t] (fun w : JointBiasPath =>
        a i * a j + biasVaryingCovariance t w.2 i j) :=
      ((jointTrueCovariance_measurable t i j).comp
        (@measurable_snd (ℤ → Bool) (SeedPath 3) (jointSignPast t) (biasVaryingReturnPast t))).const_add _
    exact condExp_extendedBiasHistory ν a c z t hz (jointBiasResponse_pair_integrable a t i j)
      hg.stronglyMeasurable (jointBiasResponse_condSecond a t i j)
  filter_upwards [ae_all_iff.mpr hMean, ae_all_iff.mpr fun i => ae_all_iff.mpr (hSec i)] with w hm hs
  ext i j
  change (extendedBiasLaw ν)[(fun w : Ω × JointBiasPath =>
    jointBiasResponse a t w.2 i * jointBiasResponse a t w.2 j) | extendedBiasObservedPast a c z t] w -
    (extendedBiasLaw ν)[(fun w : Ω × JointBiasPath => jointBiasResponse a t w.2 i) |
      extendedBiasObservedPast a c z t] w *
    (extendedBiasLaw ν)[(fun w : Ω × JointBiasPath => jointBiasResponse a t w.2 j) |
      extendedBiasObservedPast a c z t] w = _
  simp [hs i j, hm i, hm j, Matrix.vecMulVec_apply]

/-- The conditional-covariance version used by the residual prediction
bound gives the same population block on the enlarged sample space. -/
theorem extendedBiasConditionalCovariance_protected_eq_residual (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : Fin 2 → ℝ) (c : Fin d → ℝ) (z : ℤ → (Ω × JointBiasPath) → Fin d → ℝ)
    (t : ℤ) (hz : ∀ s < t, Measurable[extendedBiasPast Ω t] (z s)) :
    (fun w => (extendedBiasConditionalCovariance ν a c z t w).submatrix Sum.inl Sum.inl)
      =ᵐ[extendedBiasLaw ν] fun w => Matrix.vecMulVec a a + jointBiasConditionalCovariance a t w.2 := by
  have hProj : MeasurePreserving Prod.snd (extendedBiasLaw ν) jointBiasLaw := measurePreserving_snd
  refine (extendedBiasConditionalCovariance_protected ν a c z t hz).trans ?_
  filter_upwards [hProj.quasiMeasurePreserving.ae_eq_comp (jointBiasConditionalCovariance_eq a t)] with w hw
  exact congrArg (Matrix.vecMulVec a a + ·) hw.symm

end ExtraAssets

/-- A block-diagonal population covariance cannot be augmented with
simultaneously active independent shocks and retain the same scalar
DCC recursion with a positive shock coefficient and zero cross target. -/
theorem dcc_zero_cross_requires_disjoint_shocks {n t : ℕ} (d : DCCInputs n)
    (i j : Fin n) (ha : 0 < d.a) (hTarget : d.target i j = 0)
    (hBefore : rawState d t i j = 0) (hAfter : rawState d (t+1) i j = 0) :
    d.shock t i = 0 ∨ d.shock t j = 0 := by
  simp only [rawState, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, hTarget, hBefore, mul_zero, zero_add, add_zero] at hAfter
  exact mul_eq_zero.mp ((mul_eq_zero.mp hAfter).resolve_left ha.ne')

end
end PoetFormal.DCC
