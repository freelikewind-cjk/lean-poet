import PoetFormal.DCCStochasticRank

/-! The protected conditional covariance after conditioning on the actual
joint return observations and the observed factor in the selected-rank model. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace PoetFormal.DCC

noncomputable section

theorem condExp_fst_with_independent_source {α β : Type*} [ma : MeasurableSpace α]
    [mb : MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {m : MeasurableSpace α} (hm : m ≤ ma) {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Measurable[m] g) (h : @condExp α ℝ m ma _ _ μ f =ᵐ[μ] g) :
    @condExp (α × β) ℝ (@Prod.instMeasurableSpace α β m mb) (@Prod.instMeasurableSpace α β ma mb) _ _
        (@Measure.prod α β ma mb μ ν) (fun z => f z.1) =ᵐ[@Measure.prod α β ma mb μ ν]
      fun z => g z.1 := by
  let : MeasurableSpace α := ma
  let : MeasurableSpace β := mb
  let M := @Prod.instMeasurableSpace α β m mb
  let : MeasurableSpace (α × β) := @Prod.instMeasurableSpace α β ma mb
  have hM : M ≤ @Prod.instMeasurableSpace α β ma mb := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hf' : Integrable (fun z : α × β => f z.1) (μ.prod ν) := hf.comp_fst ν
  have hg' : Integrable (fun z : α × β => g z.1) (μ.prod ν) := (integrable_condExp.congr h).comp_fst ν
  have hG : Measurable[M] (fun z : α × β => g z.1) := hg.comp (@measurable_fst α β m mb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hM hf'
    (fun _ _ _ => hg'.integrableOn) (fun S hS _ => ?_) hG.stronglyMeasurable.aestronglyMeasurable).symm
  have hSm := hM S hS
  rw [← integral_indicator hSm, ← integral_indicator hSm,
    integral_prod_symm _ (hg'.indicator hSm), integral_prod_symm _ (hf'.indicator hSm)]
  apply integral_congr_ae
  filter_upwards with y
  let A := (fun x : α => (x,y)) ⁻¹' S
  have hA : MeasurableSet[m] A := (@measurable_prodMk_right α β m mb y) hS
  have hEq (u : α → ℝ) : (fun x => S.indicator (fun z : α × β => u z.1) (x,y)) = A.indicator u := by
    funext x
    by_cases hx : (x,y) ∈ S <;> simp [A, Set.indicator, hx]
  rw [hEq g,hEq f,integral_indicator (hm _ hA), integral_indicator (hm _ hA)]
  exact (integral_congr_ae (ae_restrict_of_ae h.symm)).trans (setIntegral_condExp hm hf hA)

private abbrev ResidualPath (d : ℕ) := SeedPath 3 × (ℕ → FullBiasCompactState d)

private abbrev fullBiasRankAugmentedPast (d T n : ℕ) : MeasurableSpace (FullBiasRankSample d T) :=
  @Prod.instMeasurableSpace _ _
    (@Prod.instMeasurableSpace _ _ (fullBiasCoupledResidualPast d n) (inferInstance : MeasurableSpace (SignState T)))
    (inferInstance : MeasurableSpace (SignState T))

private theorem fullBiasRankAugmentedPast_le (d T n : ℕ) : fullBiasRankAugmentedPast d T n ≤
    (inferInstance : MeasurableSpace (FullBiasRankSample d T)) := by
  apply sup_le_sup (MeasurableSpace.comap_mono _) le_rfl
  apply sup_le_sup (MeasurableSpace.comap_mono _) le_rfl
  exact (fullBiasCoupledResidualPast_le d n).trans (fullBiasCoupledPast_le d n)

/-- Sample dates with a return available by date `n`. Index zero is date one. -/
abbrev FullBiasObservedDates (T n : ℕ) := {j : Fin T // j.val < n}

def fullBiasRankObservedHistory {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ)
    (w : FullBiasRankSample d T) (j : FullBiasObservedDates T n) : Bool × (Fin (2+d) → ℝ) :=
  (w.2 j.val, fun i => fullBiasRankObservation A B w j.val i)

/-- Information from presample protected returns, followed by the actual
full asset observations and the observable factor through `n`. -/
abbrev fullBiasRankObservedPast {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    MeasurableSpace (FullBiasRankSample d T) :=
  MeasurableSpace.comap (fun w : FullBiasRankSample d T => w.1.1.1) (biasVaryingReturnPast 1) ⊔
    MeasurableSpace.comap (fullBiasRankObservedHistory (T := T) A B n) inferInstance

private theorem protectedReturnPast_of_date (t s : ℤ) (hs : s < t) :
    Measurable[biasVaryingReturnPast t] (biasVaryingReturn s) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le s (le_iSup_of_le (show s ∈ Set.Iic (t-1) from (by change s ≤ t-1; omega)) le_rfl)

theorem fullBiasRankObservedPast_le {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    fullBiasRankObservedPast (T := T) A B n ≤ fullBiasRankAugmentedPast d T n := by
  let Z := ResidualPath d
  let S := SignState T
  let X := FullBiasRankSample d T
  let m := fullBiasCoupledResidualPast d n
  have hFirst := @measurable_fst (Z × S) S (@Prod.instMeasurableSpace Z S m inferInstance) inferInstance
  have hBase := (@measurable_fst Z S m inferInstance).comp hFirst
  have hObserved := @measurable_snd (Z × S) S (@Prod.instMeasurableSpace Z S m inferInstance) inferInstance
  have hLatent := (@measurable_snd Z S m inferInstance).comp hFirst
  apply sup_le
  · unfold biasVaryingReturnPast Mixing.pastSigma
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro s
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro hs
    rw [MeasurableSpace.comap_comp]
    change s ≤ 1-1 at hs
    exact ((fullBiasCoupledResidualPast_measurable_protected d n (show s ≤ (n : ℤ) by omega)).comp hBase).comap_le
  · apply measurable_iff_comap_le.mp
    let : MeasurableSpace X := fullBiasRankAugmentedPast d T n
    apply Measurable.of_eval
    intro j
    have hTime : j.val.val+1 ≤ n := by have := j.property; omega
    have hObsSign : Measurable (fun w : X => signVector w.2 j.val) :=
      (Measurable.of_discrete : Measurable (fun z : S => signVector z j.val)).comp hObserved
    have hLatSign : Measurable (fun w : X => signVector w.1.2 j.val) :=
      (Measurable.of_discrete : Measurable (fun z : S => signVector z j.val)).comp hLatent
    have hNoise (i : Fin (2+d)) : Measurable (fun w : X => fullBiasMixedNoisePanel T w.1.1 j.val i) := by
      simp only [fullBiasMixedNoisePanel,Matrix.of_apply]
      cases (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with
      | inl i => exact (((measurable_pi_apply i).comp (fullBiasCoupledResidualPast_measurable_protected d n
          (show (j.val.val : ℤ)+1 ≤ (n : ℤ) by exact_mod_cast hTime))).comp hBase)
      | inr i => exact (fullBiasCoupledResidualPast_measurable_aux d n hTime i).comp hBase
    have hResponse : Measurable (fun w : X => fun i => fullBiasRankObservation A B w j.val i) := by
      apply Measurable.of_eval
      intro i
      simp only [fullBiasRankObservation,Matrix.add_apply,Matrix.vecMulVec_apply]
      exact ((hNoise i).add (hLatSign.mul_const _)).add (hObsSign.mul_const _)
    exact ((measurable_pi_apply j.val).comp hObserved).prodMk hResponse

theorem fullBiasRankObservedPast_le_ambient {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ) :
    fullBiasRankObservedPast (T := T) A B n ≤ (inferInstance : MeasurableSpace (FullBiasRankSample d T)) :=
  (fullBiasRankObservedPast_le A B n).trans (fullBiasRankAugmentedPast_le d T n)

set_option maxHeartbeats 850000 in
theorem fullBiasRankObservedPast_protected_le {d T : ℕ} (A B : Fin (2+d) → ℝ) (n : ℕ)
    (hn : n ≤ T) (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) :
    MeasurableSpace.comap (fun w : FullBiasRankSample d T => w.1.1.1)
      (biasVaryingReturnPast ((n : ℤ)+1)) ≤ fullBiasRankObservedPast (T := T) A B n := by
  unfold biasVaryingReturnPast Mixing.pastSigma
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro s
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro hs
  rw [MeasurableSpace.comap_comp]
  let X := FullBiasRankSample d T
  let M := fullBiasRankObservedPast (T := T) A B n
  let m := biasVaryingReturnPast 1
  let P (w : X) := w.1.1.1
  let : MeasurableSpace X := M
  change s ≤ ((n : ℤ)+1)-1 at hs
  by_cases hs₀ : s ≤ 0
  · exact ((protectedReturnPast_of_date 1 s (by omega)).comp
      (Measurable.of_comap_le (show m.comap P ≤ M from le_sup_left))).comap_le
  · let k := (s-1).toNat
    have hks : (k : ℤ)+1 = s := by dsimp [k]; rw [Int.toNat_of_nonneg (by omega)]; omega
    have hkn : k < n := by omega
    let j : FullBiasObservedDates T n := ⟨⟨k,hkn.trans_le hn⟩,hkn⟩
    have hHistory : Measurable[M] (fullBiasRankObservedHistory (T := T) A B n) :=
      Measurable.of_comap_le le_sup_right
    have hObs : Measurable[M] (fun w : X => fullBiasRankObservedHistory A B n w j) :=
      (measurable_pi_apply j).comp hHistory
    have hScore : Measurable[M] (fun w : X => signVector w.2 j.val) :=
      (Measurable.of_discrete : Measurable (fun b : Bool => if b then (1 : ℝ) else -1)).comp hObs.fst
    apply measurable_iff_comap_le.mp
    apply Measurable.of_eval
    intro i
    let r : Fin (2+d) := finSumFinEquiv (Sum.inl i)
    have hM := ((measurable_pi_apply r).comp hObs.snd).sub (hScore.mul_const (A r))
    have he : (fun w : X => (fullBiasRankObservedHistory A B n w j).2 r-signVector w.2 j.val*A r) =
        fun w => biasVaryingReturn s (P w) i := by
      funext w
      change fullBiasRankObservation A B w j.val r-signVector w.2 j.val*A r = _
      rw [fullBiasRankObservation_protected A B w j.val i (hB i), add_sub_cancel_left]
      exact congrArg (fun t : ℤ => biasVaryingReturn t (P w) i) hks
    exact he ▸ hM

set_option maxHeartbeats 900000 in
private theorem fullBiasRankObservedPast_condExp_protected {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) (hn : n ≤ T)
    (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) {f g : SeedPath 3 → ℝ}
    (hf : Integrable f biasPathLaw) (hg : Measurable[biasVaryingReturnPast ((n : ℤ)+1)] g)
    (h : (fullBiasCoupledPathLaw d)[fun w => f w.1 | fullBiasCoupledResidualPast d n]
      =ᵐ[fullBiasCoupledPathLaw d] fun w => g w.1) :
    (fullBiasRankSampleLaw d T)[fun w => f w.1.1.1 | fullBiasRankObservedPast A B n]
      =ᵐ[fullBiasRankSampleLaw d T] fun w => g w.1.1.1 := by
  let X := FullBiasRankSample d T
  let S := SignState T
  let Q := fullBiasCoupledPathLaw d
  let ν := uniformOn (Set.univ : Set S)
  let μ := fullBiasRankSampleLaw d T
  let P (w : X) := w.1.1.1
  have hBase := (fullBiasCoupledResidualPast_le d n).trans (fullBiasCoupledPast_le d n)
  have hBase' : @Prod.instMeasurableSpace (ResidualPath d) S (fullBiasCoupledResidualPast d n) inferInstance ≤
      (inferInstance : MeasurableSpace (ResidualPath d × S)) :=
    sup_le_sup (MeasurableSpace.comap_mono hBase) le_rfl
  have hFirst : Measurable[@Prod.instMeasurableSpace (ResidualPath d) S (fullBiasCoupledResidualPast d n) inferInstance]
      (fun w : ResidualPath d × S => g w.1.1) :=
    (hg.comp (@measurable_fst _ _ (biasVaryingReturnPast ((n : ℤ)+1)) _)).comp
      (@measurable_fst _ _ (fullBiasCoupledResidualPast d n) (inferInstance : MeasurableSpace S))
  have hgBase : Measurable[fullBiasCoupledResidualPast d n] (fun w : ResidualPath d => g w.1) :=
    hg.comp (@measurable_fst _ _ (biasVaryingReturnPast ((n : ℤ)+1)) _)
  have hfBase : Integrable (fun w : ResidualPath d => f w.1) Q :=
    (fullBiasCoupledPathLaw_fst d).integrable_comp_of_integrable hf
  have h1 := condExp_fst_with_independent_source Q ν hBase hfBase hgBase h
  have h2 : μ[fun w => f (P w) | fullBiasRankAugmentedPast d T n] =ᵐ[μ] fun w => g (P w) :=
    condExp_fst_with_independent_source (Q.prod ν) ν hBase' (hfBase.comp_fst ν) hFirst h1
  have hSmall := fullBiasRankObservedPast_le (T := T) A B n
  have hBig := fullBiasRankAugmentedPast_le d T n
  have hPred : Measurable[fullBiasRankObservedPast A B n] (fun w => g (P w)) := hg.comp
    (Measurable.of_comap_le (fullBiasRankObservedPast_protected_le A B n hn hB))
  have hTower := condExp_condExp_of_le (μ := μ) (f := fun w => f (P w)) hSmall hBig
  refine hTower.symm.trans ((condExp_congr_ae h2).trans ?_)
  rw [condExp_of_stronglyMeasurable (hSmall.trans hBig) hPred.stronglyMeasurable (integrable_condExp.congr h2)]

theorem fullBiasRankObservedPast_condMean_protected {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) (hn : n ≤ T)
    (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) (i : Fin 2) :
    (fullBiasRankSampleLaw d T)[fun w => biasVaryingReturn ((n : ℤ)+1) w.1.1.1 i |
      fullBiasRankObservedPast A B n] =ᵐ[fullBiasRankSampleLaw d T] 0 := by
  let t := (n : ℤ)+1
  have hf : Integrable (fun ω => biasVaryingReturn t ω i) biasPathLaw :=
    Integrable.of_bound (((measurable_pi_apply i).comp (biasVaryingReturn_measurable t)).aestronglyMeasurable) 2
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
        rw [sq_abs]
        exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num))
  exact fullBiasRankObservedPast_condExp_protected A B n hn hB hf measurable_const
    (fullBiasCoupledResidualPast_condMean_protected_return d n i)

/-- The protected residual covariance is the actual one given the mixed
observation history used in the full panel. -/
theorem fullBiasRankObservedPast_condCovariance_protected {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) (hn : n ≤ T)
    (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) (i j : Fin 2) :
    (fullBiasRankSampleLaw d T)[fun w => biasVaryingReturn ((n : ℤ)+1) w.1.1.1 i*
      biasVaryingReturn ((n : ℤ)+1) w.1.1.1 j | fullBiasRankObservedPast A B n]
      =ᵐ[fullBiasRankSampleLaw d T] fun w => biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 i j := by
  let t := (n : ℤ)+1
  have hi (k : Fin 2) : Measurable (fun ω => biasVaryingReturn t ω k) :=
    (measurable_pi_apply k).comp (biasVaryingReturn_measurable t)
  have hBound (k : Fin 2) (ω : SeedPath 3) : |biasVaryingReturn t ω k| ≤ 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (biasVaryingReturn_sq_le_two k ω t).trans (by norm_num)
  have hF : Integrable (fun ω => biasVaryingReturn t ω i*biasVaryingReturn t ω j) biasPathLaw :=
    Integrable.of_bound ((hi i).mul (hi j)).aestronglyMeasurable 4
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul (hBound i ω) (hBound j ω) (abs_nonneg _) (by norm_num)).trans_eq (by ring))
  have hG : Measurable[biasVaryingReturnPast t] (fun ω => biasVaryingCovariance t ω i j) := by
    rw [biasVaryingReturnPast_eq]
    simp_rw [biasVaryingCovariance_apply]
    exact (((biasVaryingVariance_measurable_past t i).sqrt).mul
      (biasVaryingVariance_measurable_past t j).sqrt).mul (biasTrueCovariance_measurable_past t i j)
  exact fullBiasRankObservedPast_condExp_protected A B n hn hB hF hG
    (fullBiasCoupledResidualPast_condCovariance_protected_return d n i j)

def fullBiasRankProtectedConditionalCovariance {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) (w : FullBiasRankSample d T) : Matrix (Fin 2) (Fin 2) ℝ :=
  let μ := fullBiasRankSampleLaw d T
  let e (i : Fin 2) (z : FullBiasRankSample d T) := biasVaryingReturn ((n : ℤ)+1) z.1.1.1 i
  Matrix.of fun i j =>
    (μ[fun z => e i z*e j z | fullBiasRankObservedPast A B n]) w -
      (μ[e i | fullBiasRankObservedPast A B n]) w * (μ[e j | fullBiasRankObservedPast A B n]) w

theorem fullBiasRankProtectedConditionalCovariance_eq {d T : ℕ}
    (A B : Fin (2+d) → ℝ) (n : ℕ) (hn : n ≤ T)
    (hB : ∀ i : Fin 2, B (finSumFinEquiv (Sum.inl i)) = 0) :
    fullBiasRankProtectedConditionalCovariance (T := T) A B n =ᵐ[fullBiasRankSampleLaw d T]
      fun w => biasVaryingCovariance ((n : ℤ)+1) w.1.1.1 := by
  have hMean (i : Fin 2) := fullBiasRankObservedPast_condMean_protected (T := T) A B n hn hB i
  have hSecond (i j : Fin 2) := fullBiasRankObservedPast_condCovariance_protected (T := T) A B n hn hB i j
  filter_upwards [ae_all_iff.mpr hMean,ae_all_iff.mpr fun i => ae_all_iff.mpr (hSecond i)] with w hw hs
  ext i j
  simpa only [fullBiasRankProtectedConditionalCovariance,Matrix.of_apply,hw i,hw j,Pi.zero_apply,mul_zero,sub_zero]
    using hs i j

end
end PoetFormal.DCC
