import PoetFormal.DCCJointObservedTruth
import PoetFormal.DCCFullObservedCovariance
import PoetFormal.DCCMixedCovariance
import PoetFormal.DCCRankSelectedSofar
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Extend the observable and latent finite sign samples to independent
paths. This defines the actual return at the forecast date, including the
first date after the sample, while preserving the law of the fitted panel. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix MeasureTheory

namespace PoetFormal.DCC

noncomputable section

private abbrev ScoredNoisePath (d : ℕ) := SeedPath 3 × (ℕ → FullBiasCompactState d)

abbrev FullBiasScoredPath (d : ℕ) := (ScoredNoisePath d × (ℤ → Bool)) × (ℤ → Bool)

def fullBiasScoredPathLaw (d : ℕ) : Measure (FullBiasScoredPath d) :=
  ((fullBiasCoupledPathLaw d).prod observedSignPathLaw).prod observedSignPathLaw

instance (d : ℕ) : IsProbabilityMeasure (fullBiasScoredPathLaw d) := by
  unfold fullBiasScoredPathLaw
  infer_instance

def fullBiasScoredTakeSample (d T : ℕ) : FullBiasScoredPath d → FullBiasRankSample d T :=
  Prod.map (Prod.map id (observedSignSample T)) (observedSignSample T)

theorem fullBiasScoredTakeSample_measurePreserving (d T : ℕ) :
    MeasurePreserving (fullBiasScoredTakeSample d T) (fullBiasScoredPathLaw d)
      (fullBiasRankSampleLaw d T) := by
  have hSign : MeasurePreserving (observedSignSample T) observedSignPathLaw
      (uniformOn (Set.univ : Set (SignState T))) :=
    ⟨observedSignSample_measurable T, observedSignSample_law T⟩
  exact ((MeasurePreserving.id (fullBiasCoupledPathLaw d)).prod hSign).prod hSign

abbrev fullBiasScoredObservedPast {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    MeasurableSpace (FullBiasScoredPath d) :=
  (fullBiasRankObservedPast (T := T) A B n).comap (fullBiasScoredTakeSample d T)

def fullBiasScoredReturn {d : ℕ} (A B : Fin (2+d) → ℝ) (t : ℕ)
    (w : FullBiasScoredPath d) (i : Fin (2+d)) : ℝ :=
  let e := match (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with
    | Sum.inl j => biasVaryingReturn (t : ℤ) w.1.1.1 j
    | Sum.inr j => fullBiasCompactShock (w.1.1.2 t) (Sum.inr j)
  e + encodedObservedFactor (w.1.2 (t : ℤ))*B i + encodedObservedFactor (w.2 (t : ℤ))*A i

theorem fullBiasScoredReturn_eq_sample {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (w : FullBiasScoredPath d) (j : Fin T) (i : Fin (2+d)) :
    fullBiasScoredReturn A B (j.val+1) w i =
      fullBiasRankObservation A B (fullBiasScoredTakeSample d T w) j i := by
  simp only [fullBiasScoredReturn, fullBiasRankObservation, Matrix.add_apply,
    Matrix.vecMulVec_apply, fullBiasMixedNoisePanel, Matrix.of_apply, fullBiasScoredTakeSample,
    Prod.map, id_eq, observedSignSample, signVector, encodedObservedFactor, Nat.cast_add, Nat.cast_one]
  rfl

private abbrev fullBiasScoredUpperPast (d : ℕ) (n : ℕ) : MeasurableSpace (FullBiasScoredPath d) :=
  @Prod.instMeasurableSpace _ _ (inferInstance : MeasurableSpace (ScoredNoisePath d × (ℤ → Bool)))
    (jointSignPast ((n : ℤ)+1))

private theorem fullBiasScoredUpperPast_le (d n : ℕ) : fullBiasScoredUpperPast d n ≤
    (inferInstance : MeasurableSpace (FullBiasScoredPath d)) :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (jointSignPast_le _))

private theorem fullBiasScoredNoise_at_sample {d T : ℕ} (j : Fin T) (i : Fin (2+d)) :
    Measurable (fun p : ScoredNoisePath d => fullBiasMixedNoisePanel T p j i) := by
  simp only [fullBiasMixedNoisePanel, Matrix.of_apply]
  cases (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with
  | inl k => exact ((measurable_pi_apply k).comp (biasVaryingReturn_measurable _)).comp measurable_fst
  | inr k =>
    exact (fullBiasCompactShock_continuous (Sum.inr k)).measurable.comp
      ((measurable_pi_apply (j.val+1)).comp measurable_snd)

private theorem fullBiasScoredPast_le_upper {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    fullBiasScoredObservedPast (T := T) A B n ≤ fullBiasScoredUpperPast d n := by
  let Ω := FullBiasScoredPath d
  let m := fullBiasScoredUpperPast d n
  let Z := ScoredNoisePath d
  let S := ℤ → Bool
  have hLeft := @measurable_fst (Z × S) S inferInstance (jointSignPast ((n : ℤ)+1))
  have hRight := @measurable_snd (Z × S) S inferInstance (jointSignPast ((n : ℤ)+1))
  have hNoisePath : Measurable[m] (fun w : Ω => w.1.1) := measurable_fst.comp hLeft
  have hSeed : Measurable[m] (fun w : Ω => w.1.1.1) := measurable_fst.comp hNoisePath
  unfold fullBiasScoredObservedPast fullBiasRankObservedPast
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  apply sup_le
  · change (biasVaryingReturnPast 1).comap (fun w : Ω => w.1.1.1) ≤ m
    rw [biasVaryingReturnPast_eq]
    exact (MeasurableSpace.comap_mono ((biasShockPast_le 1).trans (seedPast_le 3 1))).trans
      hSeed.comap_le
  · apply measurable_iff_comap_le.mp
    let : MeasurableSpace Ω := m
    apply Measurable.of_eval
    intro j
    let t : ℤ := (j.val.val : ℤ)+1
    have ht : t ≤ (n : ℤ) := by
      have hj := j.property
      dsimp only [t]
      exact_mod_cast (show j.val.val+1 ≤ n by omega)
    have hObs : Measurable[jointSignPast ((n : ℤ)+1)] (fun w : S => w t) := by
      unfold jointSignPast Mixing.pastSigma
      exact Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le (show t ∈ Set.Iic (((n : ℤ)+1)-1)
        from by simpa using ht) le_rfl))
    have hObserved : Measurable (fun w : Ω => w.2 t) := hObs.comp hRight
    have hLatent : Measurable (fun w : Ω => w.1.2 t) :=
      (measurable_pi_apply t).comp (measurable_snd.comp hLeft)
    have he : Measurable (encodedObservedFactor : Bool → ℝ) := measurable_of_countable _
    refine hObserved.prodMk (Measurable.of_eval fun i => ?_)
    exact (((fullBiasScoredNoise_at_sample j.val i).comp hNoisePath).add
      ((he.comp hLatent).mul_const _)).add ((he.comp hObserved).mul_const _)

theorem condExp_comp_comap {Ω X : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Ω → X} (hP : MeasurePreserving P μ ν) {m : MeasurableSpace X} (hm : m ≤ mX)
    {u : X → ℝ} (hu : Integrable u ν) :
    μ[u ∘ P | m.comap P] =ᵐ[μ] (ν[u | m]) ∘ P := by
  letI : MeasurableSpace X := mX
  have hM : m.comap P ≤ mΩ := fun _ hs => by
    obtain ⟨s,hSet,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact hP.measurable (hm _ hSet)
  have hPred : Measurable[m.comap P] ((ν[u | m]) ∘ P) :=
    (stronglyMeasurable_condExp : StronglyMeasurable[m] (ν[u | m])).measurable.comp
      (Measurable.of_comap_le le_rfl)
  have huP := hP.integrable_comp_of_integrable hu
  have hcP := hP.integrable_comp_of_integrable (integrable_condExp (μ := ν) (f := u) (m := m))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hM huP
    (fun _ _ _ => hcP.integrableOn) (fun s hs _ => ?_) hPred.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hPull {v : X → ℝ} (hv : Integrable v ν) :
      ∫ w in P ⁻¹' S, v (P w) ∂μ = ∫ z in S, v z ∂ν := by
    have hI : (P ⁻¹' S).indicator (v ∘ P) = (S.indicator v) ∘ P := by
      funext w
      by_cases hw : P w ∈ S <;> simp [Set.indicator, hw]
    change ∫ w in P ⁻¹' S, (v ∘ P) w ∂μ = _
    rw [← integral_indicator (hP.measurable (hm _ hS)), hI, ← integral_indicator (hm _ hS)]
    have hv' := (hv.indicator (hm _ hS)).aestronglyMeasurable
    have hMap := hP.map_eq
    rw [← hMap] at hv'
    have hComp := integral_map hP.measurable.aemeasurable hv'
    rw [hMap] at hComp
    exact hComp.symm
  exact (hPull integrable_condExp).trans ((setIntegral_condExp hm hu hS).trans (hPull hu).symm)

private def scoredObservable (d n : ℕ) (w : FullBiasScoredPath d) : ℝ :=
  encodedObservedFactor (w.2 ((n : ℤ)+1))

private theorem scoredObservable_abs (d n : ℕ) (w : FullBiasScoredPath d) :
    |scoredObservable d n w| = 1 := by
  cases hw : w.2 ((n : ℤ)+1) <;> norm_num [scoredObservable, encodedObservedFactor, hw]

private def scoredResidual (d n : ℕ) (i : Fin 2) (w : FullBiasScoredPath d) : ℝ :=
  biasVaryingReturn ((n : ℤ)+1) w.1.1.1 i

private theorem scoredResidual_seed (d : ℕ) :
    MeasurePreserving (fun w : FullBiasScoredPath d => w.1.1.1) (fullBiasScoredPathLaw d) biasPathLaw :=
  (fullBiasRankSampleLaw_protectedPath d 1).comp (fullBiasScoredTakeSample_measurePreserving d 1)

private theorem scoredResidual_integrable (d n : ℕ) (i : Fin 2) :
    Integrable (scoredResidual d n i) (fullBiasScoredPathLaw d) :=
  (scoredResidual_seed d).integrable_comp_of_integrable (jointTrueResidual_integrable _ i)

private theorem scoredResidual_pair_integrable (d n : ℕ) (i j : Fin 2) :
    Integrable (scoredResidual d n i * scoredResidual d n j) (fullBiasScoredPathLaw d) :=
  (scoredResidual_seed d).integrable_comp_of_integrable (jointTrueResidual_pair_integrable _ i j)

private theorem scoredResidual_condMean {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (n : ℕ) (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) (i : Fin 2) :
    (fullBiasScoredPathLaw d)[scoredResidual d n i | fullBiasScoredObservedPast (T := T) A B n]
      =ᵐ[fullBiasScoredPathLaw d] 0 := by
  let P := fullBiasScoredTakeSample_measurePreserving d T
  have hi := (fullBiasRankSampleLaw_protectedPath d T).integrable_comp_of_integrable
    (jointTrueResidual_integrable ((n : ℤ)+1) i)
  exact (condExp_comp_comap P (fullBiasRankObservedPast_le_ambient (T := T) A B n) hi).trans
    (P.quasiMeasurePreserving.ae_eq_comp (fullBiasRankObservedPast_condMean_protected A B n hn hB i))

private theorem scoredResidual_condSecond {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (n : ℕ) (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) (i j : Fin 2) :
    (fullBiasScoredPathLaw d)[scoredResidual d n i * scoredResidual d n j |
      fullBiasScoredObservedPast (T := T) A B n] =ᵐ[fullBiasScoredPathLaw d]
        fun w => biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 i j := by
  let P := fullBiasScoredTakeSample_measurePreserving d T
  have hi := (fullBiasRankSampleLaw_protectedPath d T).integrable_comp_of_integrable
    (jointTrueResidual_pair_integrable ((n : ℤ)+1) i j)
  exact (condExp_comp_comap P (fullBiasRankObservedPast_le_ambient (T := T) A B n) hi).trans
    (P.quasiMeasurePreserving.ae_eq_comp
      (fullBiasRankObservedPast_condCovariance_protected A B n hn hB i j))

private theorem scoredObservable_integrable_mul (d n : ℕ) {u : ScoredNoisePath d × (ℤ → Bool) → ℝ}
    (hu : Integrable u ((fullBiasCoupledPathLaw d).prod observedSignPathLaw)) :
    Integrable ((fun w : FullBiasScoredPath d => u w.1) * scoredObservable d n) (fullBiasScoredPathLaw d) := by
  have hs : Measurable (scoredObservable d n) :=
    ((measurable_of_countable encodedObservedFactor).comp
      (measurable_pi_apply (X := fun _ : ℤ => Bool) ((n : ℤ)+1))).comp measurable_snd
  exact (hu.abs.comp_fst observedSignPathLaw).mono'
    ((hu.comp_fst observedSignPathLaw).aestronglyMeasurable.mul hs.aestronglyMeasurable)
    (.of_forall fun w => by rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, scoredObservable_abs, mul_one])

private theorem scoredObservable_mul_condMean {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ)
    {u : ScoredNoisePath d × (ℤ → Bool) → ℝ} (huM : Measurable u)
    (hu : Integrable u ((fullBiasCoupledPathLaw d).prod observedSignPathLaw)) :
    (fullBiasScoredPathLaw d)[(fun w : FullBiasScoredPath d => u w.1) * scoredObservable d n |
      fullBiasScoredObservedPast (T := T) A B n] =ᵐ[fullBiasScoredPathLaw d] 0 := by
  let μ := fullBiasScoredPathLaw d
  let ν := (fullBiasCoupledPathLaw d).prod observedSignPathLaw
  let t := (n : ℤ)+1
  have hsInt : Integrable (fun v : ℤ → Bool => encodedObservedFactor (v t)) observedSignPathLaw := by
    apply Integrable.of_bound
      (((measurable_of_countable encodedObservedFactor).comp (measurable_pi_apply t)).aestronglyMeasurable) 1
    exact .of_forall fun v => by cases hv : v t <;> norm_num [Real.norm_eq_abs, encodedObservedFactor, hv]
  have hs := condExp_snd_pairedInformation ν observedSignPathLaw le_rfl (jointSignPast_le t)
    hsInt stronglyMeasurable_const (observedSignPath_condMean t)
  have hLeft := @measurable_fst (ScoredNoisePath d × (ℤ → Bool)) (ℤ → Bool) inferInstance (jointSignPast t)
  have hProd := condExp_mul_of_stronglyMeasurable_left (m := fullBiasScoredUpperPast d n) (μ := μ)
    (huM.comp hLeft).stronglyMeasurable (scoredObservable_integrable_mul d n hu) (hsInt.comp_snd ν)
  have hZero : μ[(fun w : FullBiasScoredPath d => u w.1) * scoredObservable d n |
      fullBiasScoredUpperPast d n] =ᵐ[μ] 0 := by
    refine hProd.trans ?_
    filter_upwards [hs] with w hw
    change _ = (0 : ℝ)
    rw [Pi.mul_apply, show μ[scoredObservable d n | fullBiasScoredUpperPast d n] w = 0 from hw, mul_zero]
  have hm := fullBiasScoredPast_le_upper (T := T) A B n
  refine (condExp_condExp_of_le hm (fullBiasScoredUpperPast_le d n)).symm.trans
    ((condExp_congr_ae hZero).trans ?_)
  simp only [condExp_zero]
  rfl

private def scoredFactorReturn {d : ℕ} (A : Fin (2+d) → ℝ) (n : ℕ) (i : Fin 2)
    (w : FullBiasScoredPath d) : ℝ :=
  A (finSumFinEquiv (Sum.inl i)) * scoredObservable d n w

private theorem scoredProtectedReturn_eq {d : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ)
    (i : Fin 2) (hB : B (finSumFinEquiv (Sum.inl i)) = 0) :
    (fun w => fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl i))) =
      scoredFactorReturn A n i + scoredResidual d n i := by
  funext w
  simp only [fullBiasScoredReturn, Equiv.symm_apply_apply, hB, mul_zero, add_zero,
    Nat.cast_add, Nat.cast_one, Pi.add_apply, scoredFactorReturn, scoredResidual, scoredObservable]
  ring

private theorem scoredFactorReturn_integrable {d : ℕ} (A : Fin (2+d) → ℝ) (n : ℕ) (i : Fin 2) :
    Integrable (scoredFactorReturn A n i) (fullBiasScoredPathLaw d) :=
  scoredObservable_integrable_mul d n (u := fun _ => A (finSumFinEquiv (Sum.inl i))) (integrable_const _)

private theorem scoredFactorResidual_input {d : ℕ} (A : Fin (2+d) → ℝ) (n : ℕ)
    (i j : Fin 2) :
    let u (w : ScoredNoisePath d × (ℤ → Bool)) :=
      A (finSumFinEquiv (Sum.inl i)) * biasVaryingReturn ((n : ℤ)+1) w.1.1 j
    Measurable u ∧ Integrable u ((fullBiasCoupledPathLaw d).prod observedSignPathLaw) := by
  let t := (n : ℤ)+1
  let e (ω : SeedPath 3) := biasVaryingReturn t ω j
  have he : Measurable e := (measurable_pi_apply j).comp (biasVaryingReturn_measurable t)
  exact ⟨(he.comp (measurable_fst.comp measurable_fst)).const_mul _,
    (((fullBiasCoupledPathLaw_fst d).integrable_comp_of_integrable
      (jointTrueResidual_integrable t j)).comp_fst observedSignPathLaw).const_mul _⟩

private theorem scoredFactorResidual_eq {d : ℕ} (A : Fin (2+d) → ℝ) (n : ℕ) (i j : Fin 2) :
    scoredFactorReturn A n i * scoredResidual d n j =
      (fun w : FullBiasScoredPath d => A (finSumFinEquiv (Sum.inl i)) *
        biasVaryingReturn ((n : ℤ)+1) w.1.1.1 j) * scoredObservable d n := by
  funext w
  simp only [Pi.mul_apply, scoredFactorReturn, scoredResidual]
  ring

private theorem scoredProtectedReturn_condMean {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (n : ℕ) (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) (i : Fin 2) :
    (fullBiasScoredPathLaw d)[fun w => fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl i)) |
      fullBiasScoredObservedPast (T := T) A B n] =ᵐ[fullBiasScoredPathLaw d] 0 := by
  rw [scoredProtectedReturn_eq A B n i (hB i)]
  have hx := scoredObservable_mul_condMean (T := T) A B n (u := fun _ => A (finSumFinEquiv (Sum.inl i)))
    measurable_const (integrable_const _)
  refine (condExp_add (scoredFactorReturn_integrable A n i) (scoredResidual_integrable d n i) _).trans ?_
  filter_upwards [hx,scoredResidual_condMean (T := T) A B n hn hB i] with w hz he
  change (fullBiasScoredPathLaw d)[scoredFactorReturn A n i | fullBiasScoredObservedPast (T := T) A B n] w =
    0 at hz
  simp only [Pi.add_apply, hz, he, Pi.zero_apply, add_zero]

private theorem scoredProtectedReturn_condSecond {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (n : ℕ) (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) (i j : Fin 2) :
    (fullBiasScoredPathLaw d)[fun w => fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl i)) *
      fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl j)) |
      fullBiasScoredObservedPast (T := T) A B n] =ᵐ[fullBiasScoredPathLaw d]
        fun w => A (finSumFinEquiv (Sum.inl i)) * A (finSumFinEquiv (Sum.inl j)) +
          biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 i j := by
  let μ := fullBiasScoredPathLaw d
  let m := fullBiasScoredObservedPast (T := T) A B n
  let c := A (finSumFinEquiv (Sum.inl i)) * A (finSumFinEquiv (Sum.inl j))
  let F (k : Fin 2) := scoredFactorReturn A n k
  let E (k : Fin 2) := scoredResidual d n k
  have hExp : (fun w => fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl i)) *
      fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl j))) =
      ((fun _ => c) + F i*E j) + (F j*E i + E i*E j) := by
    change ((fun w => fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl i))) *
      (fun w => fullBiasScoredReturn A B (n+1) w (finSumFinEquiv (Sum.inl j)))) = _
    rw [scoredProtectedReturn_eq A B n i (hB i), scoredProtectedReturn_eq A B n j (hB j)]
    funext w
    have hSq : (scoredObservable d n w)^2 = 1 := by rw [← sq_abs, scoredObservable_abs]; norm_num
    simp only [Pi.mul_apply, Pi.add_apply, F, scoredFactorReturn, c]
    linear_combination (A (finSumFinEquiv (Sum.inl i)) * A (finSumFinEquiv (Sum.inl j))) * hSq
  have hCross (k l : Fin 2) : Integrable (F k*E l) μ ∧ μ[F k*E l | m] =ᵐ[μ] 0 := by
    change Integrable (scoredFactorReturn A n k * scoredResidual d n l) μ ∧
      μ[scoredFactorReturn A n k * scoredResidual d n l | m] =ᵐ[μ] 0
    rw [scoredFactorResidual_eq]
    obtain ⟨hMeas,hInt⟩ := scoredFactorResidual_input A n k l
    exact ⟨scoredObservable_integrable_mul d n hInt, scoredObservable_mul_condMean A B n hMeas hInt⟩
  rw [hExp]
  have hc : Integrable (fun _ : FullBiasScoredPath d => c) μ := integrable_const _
  have he : Integrable (E i*E j) μ := scoredResidual_pair_integrable d n i j
  refine (condExp_add (hc.add (hCross i j).1) ((hCross j i).1.add he) m).trans ?_
  have hLeft := condExp_add hc (hCross i j).1 m
  have hRight := condExp_add (hCross j i).1 he m
  have hm := (fullBiasScoredPast_le_upper (T := T) A B n).trans (fullBiasScoredUpperPast_le d n)
  have hConst : μ[fun _ => c | m] = fun _ => c :=
    condExp_of_stronglyMeasurable hm stronglyMeasurable_const hc
  filter_upwards [hLeft,hRight,(hCross i j).2,(hCross j i).2,
    scoredResidual_condSecond (T := T) A B n hn hB i j] with w hL hR hIJ hJI hE
  change μ[E i*E j | m] w = biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 i j at hE
  simp only [Pi.add_apply, hL, hR]
  change (μ[fun _ => c | m] w + μ[F i*E j | m] w) +
    (μ[F j*E i | m] w + μ[E i*E j | m] w) =
    c + biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 i j
  simp only [hConst, hIJ, hJI, hE, Pi.zero_apply, add_zero, zero_add]

def fullBiasScoredConditionalCovariance {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ)
    (w : FullBiasScoredPath d) : Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  let μ := fullBiasScoredPathLaw d
  let m := fullBiasScoredObservedPast (T := T) A B n
  let Y (i : Fin (2+d)) (z : FullBiasScoredPath d) := fullBiasScoredReturn A B (n+1) z i
  Matrix.of fun i j => μ[Y i*Y j | m] w - μ[Y i | m] w * μ[Y j | m] w

/-- The true principal block includes observable factor volatility and is
conditioned on the actual observed history in the mixed panel. -/
theorem fullBiasScoredConditionalCovariance_principal {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (n : ℕ) (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) :
    let rows : Fin 2 → Fin (2+d) := fun i => finSumFinEquiv (Sum.inl i)
    (fun w => (fullBiasScoredConditionalCovariance (T := T) A B n w).submatrix rows rows)
      =ᵐ[fullBiasScoredPathLaw d] fun w => Matrix.vecMulVec (A ∘ rows) (A ∘ rows) +
        biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 := by
  intro rows
  have hMean (i : Fin 2) := scoredProtectedReturn_condMean (T := T) A B n hn hB i
  have hSecond (i j : Fin 2) := scoredProtectedReturn_condSecond (T := T) A B n hn hB i j
  filter_upwards [ae_all_iff.mpr hMean,ae_all_iff.mpr fun i => ae_all_iff.mpr (hSecond i)] with w hM hS
  ext i j
  change ((fullBiasScoredPathLaw d)[fun z => fullBiasScoredReturn A B (n+1) z (rows i) *
    fullBiasScoredReturn A B (n+1) z (rows j) | fullBiasScoredObservedPast (T := T) A B n] w) -
    (fullBiasScoredPathLaw d)[fun z => fullBiasScoredReturn A B (n+1) z (rows i) |
      fullBiasScoredObservedPast (T := T) A B n] w *
    (fullBiasScoredPathLaw d)[fun z => fullBiasScoredReturn A B (n+1) z (rows j) |
      fullBiasScoredObservedPast (T := T) A B n] w = _
  simpa only [rows, fullBiasScoredConditionalCovariance, Matrix.submatrix_apply, Matrix.of_apply,
    hM i,hM j,Pi.zero_apply,mul_zero,sub_zero,Matrix.add_apply, Matrix.vecMulVec_apply, Function.comp_apply]
    using hS i j

private theorem fullBiasScoredConditionalCovariance_measurable {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) :
    Measurable[fullBiasScoredObservedPast (T := T) A B n]
      (fullBiasScoredConditionalCovariance (T := T) A B n) := by
  let μ := fullBiasScoredPathLaw d
  let m := fullBiasScoredObservedPast (T := T) A B n
  let Y (i : Fin (2+d)) (w : FullBiasScoredPath d) := fullBiasScoredReturn A B (n+1) w i
  have hCE (u : FullBiasScoredPath d → ℝ) : Measurable[m] (μ[u | m]) :=
    stronglyMeasurable_condExp.measurable
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (hCE (Y i*Y j)).sub ((hCE (Y i)).mul (hCE (Y j)))

theorem fullBiasScoredConditionalCovariance_factors {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) :
    ∃ V : FullBiasRankSample d T → Matrix (Fin (2+d)) (Fin (2+d)) ℝ,
      Measurable[fullBiasRankObservedPast (T := T) A B n] V ∧
      fullBiasScoredConditionalCovariance (T := T) A B n = V ∘ fullBiasScoredTakeSample d T := by
  have hM := fullBiasScoredConditionalCovariance_measurable (T := T) A B n
  have hEntry (i j : Fin (2+d)) : ∃ u : FullBiasRankSample d T → ℝ,
      Measurable[fullBiasRankObservedPast (T := T) A B n] u ∧
      (fun w => fullBiasScoredConditionalCovariance (T := T) A B n w i j) =
        u ∘ fullBiasScoredTakeSample d T := by
    have hEntryM : Measurable[fullBiasScoredObservedPast (T := T) A B n]
        (fun w => fullBiasScoredConditionalCovariance (T := T) A B n w i j) := by
      letI : MeasurableSpace (FullBiasScoredPath d) := fullBiasScoredObservedPast (T := T) A B n
      exact (hM.eval (a := i)).eval (a := j)
    exact Measurable.exists_eq_measurable_comp (mY := fullBiasRankObservedPast (T := T) A B n)
      (f := fullBiasScoredTakeSample d T) hEntryM
  choose entry hEntryM hEntryEq using hEntry
  refine ⟨fun w => Matrix.of fun i j => entry i j w, ?_,?_⟩
  · letI : MeasurableSpace (FullBiasRankSample d T) := fullBiasRankObservedPast (T := T) A B n
    exact Measurable.of_eval fun i => Measurable.of_eval fun j => hEntryM i j
  · funext w
    ext i j
    exact congrFun (hEntryEq i j) w

/-- A version of the conditional covariance of the next mixed return on
the finite sample space. It pulls back to the process conditional covariance. -/
def fullBiasRankReturnConditionalCovariance {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    FullBiasRankSample d T → Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  (fullBiasScoredConditionalCovariance_factors A B n).choose

theorem fullBiasRankReturnConditionalCovariance_pullback {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    fullBiasScoredConditionalCovariance (T := T) A B n =
      fullBiasRankReturnConditionalCovariance (T := T) A B n ∘ fullBiasScoredTakeSample d T :=
  (fullBiasScoredConditionalCovariance_factors A B n).choose_spec.2

theorem fullBiasRankReturnConditionalCovariance_principal {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (n : ℕ) (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) :
    let rows : Fin 2 → Fin (2+d) := fun i => finSumFinEquiv (Sum.inl i)
    (fun w => (fullBiasRankReturnConditionalCovariance (T := T) A B n w).submatrix rows rows)
      =ᵐ[fullBiasRankSampleLaw d T] fun w => Matrix.vecMulVec (A ∘ rows) (A ∘ rows) +
        biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 := by
  intro rows
  let V := fullBiasRankReturnConditionalCovariance (T := T) A B n
  let C := Matrix.vecMulVec (A ∘ rows) (A ∘ rows)
  have hV : Measurable V := (fullBiasScoredConditionalCovariance_factors (T := T) A B n).choose_spec.1.mono
    (fullBiasRankObservedPast_le_ambient (T := T) A B n) le_rfl
  have hL : Measurable (fun w => (V w).submatrix rows rows) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => (hV.eval (a := rows i)).eval (a := rows j)
  have hR : Measurable (fun w : FullBiasRankSample d T =>
      C + biasVaryingCovariance ((n : ℤ)+1) w.1.1.1) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [Matrix.add_apply, biasVaryingCovariance_apply]
    have hSeed : Measurable (fun w : FullBiasRankSample d T => w.1.1.1) :=
      (fullBiasRankSampleLaw_protectedPath d T).measurable
    let t := (n : ℤ)+1
    have hm := biasShockPast_le t |>.trans (seedPast_le 3 t)
    exact (((((biasVaryingVariance_measurable_past t i).mono hm le_rfl).sqrt.comp hSeed).mul
      (((biasVaryingVariance_measurable_past t j).mono hm le_rfl).sqrt.comp hSeed)).mul
      (((biasTrueCovariance_measurable_past t i j).mono hm le_rfl).comp hSeed)).const_add _
  have hMap := fullBiasScoredTakeSample_measurePreserving d T
  have h := fullBiasScoredConditionalCovariance_principal (T := T) A B n hn hB
  rw [fullBiasRankReturnConditionalCovariance_pullback] at h
  have hEntry (i j : Fin 2) : ∀ᵐ w ∂fullBiasRankSampleLaw d T, (V w).submatrix rows rows i j =
      (C + biasVaryingCovariance ((n : ℤ)+1) w.1.1.1) i j := by
    rw [← hMap.map_eq, ae_map_iff hMap.measurable.aemeasurable
      (measurableSet_eq_fun ((hL.eval (a := i)).eval (a := j)) ((hR.eval (a := i)).eval (a := j)))]
    filter_upwards [h] with w hw
    exact congrArg (fun S : Matrix (Fin 2) (Fin 2) ℝ => S i j) hw
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with w hw
  ext i j
  exact hw i j

end
end PoetFormal.DCC
