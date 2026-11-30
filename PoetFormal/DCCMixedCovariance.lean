import PoetFormal.DCCMixedForecast

/-! Conditional covariance of the protected asset block, using the full
observable history of responses and the observable factor. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

private abbrev pairedInformation {α β : Type*} (ma : MeasurableSpace α) (mb : MeasurableSpace β) :
    MeasurableSpace (α × β) :=
  @Prod.instMeasurableSpace α β ma mb

private theorem pairedInformation_mono {α β : Type*} {ma na : MeasurableSpace α}
    {mb nb : MeasurableSpace β} (ha : ma ≤ na) (hb : mb ≤ nb) :
    pairedInformation ma mb ≤ pairedInformation na nb :=
  sup_le_sup (MeasurableSpace.comap_mono ha) (MeasurableSpace.comap_mono hb)

theorem condExp_snd_pairedInformation {α β : Type*}
    [ma : MeasurableSpace α] [mb : MeasurableSpace β] (ν : Measure α) (μ : Measure β)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {na : MeasurableSpace α}
    {nb : MeasurableSpace β} (ha : na ≤ ma) (hb : nb ≤ mb)
    {f g : β → ℝ} (hf : Integrable f μ) (hg : StronglyMeasurable[nb] g)
    (hcond : @condExp β ℝ nb mb _ _ μ f =ᵐ[μ] g) :
    @condExp (α × β) ℝ (pairedInformation na nb) (pairedInformation ma mb) _ _
        (@Measure.prod α β ma mb ν μ) (fun w => f w.2) =ᵐ[@Measure.prod α β ma mb ν μ]
      (fun w : α × β => g w.2) := by
  let : MeasurableSpace α := ma
  let : MeasurableSpace β := mb
  let joint : @Measure (α × β) (pairedInformation ma mb) := @Measure.prod α β ma mb ν μ
  have hmono : pairedInformation na nb ≤ pairedInformation ma mb :=
    pairedInformation_mono ha hb
  have hgi : Integrable g μ := integrable_condExp.congr hcond
  have hGM : StronglyMeasurable[pairedInformation na nb] (fun w : α × β => g w.2) :=
    hg.comp_measurable (@measurable_snd α β na nb)
  have hf' : Integrable (fun w : α × β => f w.2) joint := hf.comp_snd ν
  have hg' : Integrable (fun w : α × β => g w.2) joint := hgi.comp_snd ν
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmono hf'
    (fun _ _ _ => hg'.integrableOn) (fun s hs _ => ?_) hGM.aestronglyMeasurable).symm
  have hS := hmono s hs
  rw [← integral_indicator hS,← integral_indicator hS,
    integral_prod _ (hg'.indicator hS),integral_prod _ (hf'.indicator hS)]
  apply integral_congr_ae
  filter_upwards with x
  have hSlice : MeasurableSet[nb] (Prod.mk x ⁻¹' s) :=
    (@measurable_prodMk_left α β na nb x) hs
  have hIndicator (h : β → ℝ) :
      (fun y => s.indicator (fun w : α × β => h w.2) (x,y)) =
        (Prod.mk x ⁻¹' s).indicator h := by
    funext y
    by_cases hy : (x,y) ∈ s <;> simp [Set.indicator,hy]
  rw [hIndicator g,hIndicator f,integral_indicator (hb _ hSlice),integral_indicator (hb _ hSlice)]
  calc
    _ = ∫ y in Prod.mk x ⁻¹' s, μ[f | nb] y ∂μ :=
      integral_congr_ae (hcond.symm.filter_mono ae_restrict_le)
    _ = _ := setIntegral_condExp hb hf hSlice

abbrev MixedPath (M : ℕ) := FactorPath × SeedPath (M+M)

def mixedLaw (M : ℕ) (a : CopyParameter) : Measure (MixedPath M) :=
  mixedFactorLaw.prod (stationaryCopyLaw (M+M) a)

instance (M : ℕ) (a : CopyParameter) : IsProbabilityMeasure (mixedLaw M a) := by
  unfold mixedLaw
  infer_instance

def mixedResponse {M : ℕ} (t : ℤ) (i : Fin (M+M)) (w : MixedPath M) : ℝ :=
  observedFactorLoading M i * signVector (w.1 t) 0 +
    latentFactorLoading M i * signVector (w.1 t) 1 + copyCoordinate t i w.2

def mixedObservedAt {M : ℕ} (t : ℤ) (w : MixedPath M) : ℝ × (Fin (M+M) → ℝ) :=
  (signVector (w.1 t) 0,fun i => mixedResponse t i w)

abbrev mixedObservedPast (M : ℕ) (t : ℤ) : MeasurableSpace (MixedPath M) :=
  Mixing.pastSigma (fun s (w : MixedPath M) => mixedObservedAt s w) (t-1)

private abbrev factorPast (t : ℤ) : MeasurableSpace FactorPath :=
  Mixing.pastSigma (fun s (u : FactorPath) => u s) (t-1)

private abbrev mixedFullPast (M : ℕ) (t : ℤ) : MeasurableSpace (MixedPath M) :=
  pairedInformation (factorPast t) (copyPast (M+M) t)

private theorem factorPast_le (t : ℤ) : factorPast t ≤ (inferInstance : MeasurableSpace FactorPath) :=
  iSup_le fun s => iSup_le fun _ => (measurable_pi_apply s).comap_le

private theorem copyPast_ambient (N : ℕ) (t : ℤ) :
    copyPast N t ≤ (inferInstance : MeasurableSpace (SeedPath N)) :=
  (copyPast_le_seedPast N t).trans (seedPast_le N t)

private theorem mixedFullPast_ambient (M : ℕ) (t : ℤ) :
    mixedFullPast M t ≤ (inferInstance : MeasurableSpace (MixedPath M)) :=
  pairedInformation_mono (factorPast_le t) (copyPast_ambient _ t)

private theorem factorPast_value_measurable (t s : ℤ) (hs : s < t) (i : Fin 2) :
    Measurable[factorPast t] (fun u : FactorPath => signVector (u s) i) := by
  have hMap : Measurable[factorPast t] (fun u : FactorPath => u s) :=
    Measurable.of_comap_le ((le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
      MeasurableSpace.comap (fun u : FactorPath => u k) inferInstance) s (by omega)))
  exact (measurable_of_countable (fun z : SignState 2 => signVector z i)).comp hMap

private theorem mixedObservedPast_le_full (M : ℕ) (t : ℤ) :
    mixedObservedPast M t ≤ mixedFullPast M t := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  change s ≤ t-1 at hs
  let : MeasurableSpace (MixedPath M) := mixedFullPast M t
  have hf (i : Fin 2) : Measurable[mixedFullPast M t] (fun w : MixedPath M => signVector (w.1 s) i) :=
    (factorPast_value_measurable t s (by omega) i).comp (@measurable_fst _ _ (factorPast t) (copyPast _ t))
  have he (i : Fin (M+M)) : Measurable[mixedFullPast M t] (fun w : MixedPath M => copyCoordinate s i w.2) :=
    (copyCoordinate_measurable_copyPast t s (by omega) i).comp
      (@measurable_snd _ _ (factorPast t) (copyPast _ t))
  have hy : Measurable[mixedFullPast M t] (fun w : MixedPath M => fun i => mixedResponse s i w) :=
    Measurable.of_eval fun i => (((hf 0).const_mul _).add ((hf 1).const_mul _)).add (he i)
  exact ((hf 0).prodMk hy).comap_le

private theorem mixedResponse_residualBlock {M : ℕ} (t : ℤ) (i : Fin M) (w : MixedPath M) :
    mixedResponse t (residualBlockIndex M i) w = copyCoordinate t (residualBlockIndex M i) w.2 := by
  simp only [mixedResponse,(loadings_zero_on_residualBlock i).1,(loadings_zero_on_residualBlock i).2,
    zero_mul,zero_add]

private theorem protectedLag_measurable {M : ℕ} (t s : ℤ) (hs : s < t) (i : Fin M) :
    Measurable[mixedObservedPast M t] (fun w : MixedPath M => copyCoordinate s (residualBlockIndex M i) w.2) := by
  let : MeasurableSpace (MixedPath M) := mixedObservedPast M t
  have hMap : Measurable[mixedObservedPast M t] (mixedObservedAt (M := M) s) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
      MeasurableSpace.comap (mixedObservedAt (M := M) k) inferInstance) s (by omega))
  have h := (hMap.snd).eval (a := residualBlockIndex M i)
  change Measurable[mixedObservedPast M t] (fun w : MixedPath M => mixedResponse s (residualBlockIndex M i) w) at h
  simpa only [mixedResponse_residualBlock] using h

private theorem protectedForecast_entry_measurable {M : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin M) :
    Measurable[mixedObservedPast M t] (fun w : MixedPath M =>
      stationaryCopyForecast a t w.2 (residualBlockIndex M i) (residualBlockIndex M j)) := by
  let : MeasurableSpace (MixedPath M) := mixedObservedPast M t
  let r := residualBlockIndex M i
  let s := residualBlockIndex M j
  let c := (1 : Matrix (Fin (M+M)) (Fin (M+M)) ℝ) r s
  have hs (w : MixedPath M) (k : ℕ) (i : Fin (M+M)) : (copyHistory t w.2 k i)^2 = 1 :=
    signVector_sq _ _
  have he : (fun w : MixedPath M => stationaryCopyForecast a t w.2 r s) =
      fun w => c + (a : ℝ) * ∑' k, (1/4 : ℝ)^k * (copyHistory t w.2 k r*copyHistory t w.2 k s-c) :=
    funext fun w => fullHistoryForecast_apply _ _ (hs w) _ _
  change Measurable (fun w : MixedPath M => stationaryCopyForecast a t w.2 r s)
  rw [he]
  apply Measurable.const_add
  apply Measurable.const_mul
  apply Measurable.tsum
  intro k
  have ht : t-((k+1 : ℕ) : ℤ) < t := by omega
  exact (((protectedLag_measurable t _ ht i).mul (protectedLag_measurable t _ ht j)).sub_const c).const_mul _

def mixedConditionalCovariance {M : ℕ} (a : CopyParameter) (t : ℤ) (w : MixedPath M) :
    Matrix (Fin (M+M)) (Fin (M+M)) ℝ :=
  Matrix.of fun i j =>
    (mixedLaw M a)[(fun u => mixedResponse t i u * mixedResponse t j u) | mixedObservedPast M t] w -
    (mixedLaw M a)[mixedResponse t i | mixedObservedPast M t] w *
    (mixedLaw M a)[mixedResponse t j | mixedObservedPast M t] w

private theorem condExp_protected_mean {M : ℕ} (a : CopyParameter) (t : ℤ) (i : Fin M) :
    (mixedLaw M a)[mixedResponse t (residualBlockIndex M i) | mixedObservedPast M t] =ᵐ[mixedLaw M a]
      fun _ => 0 := by
  let e := residualBlockIndex M i
  let μ := mixedLaw M a
  have hi : Integrable (copyCoordinate t e) (stationaryCopyLaw (M+M) a) :=
    (integrable_const (1 : ℝ)).mono' (copyCoordinate_measurable t e).aestronglyMeasurable
      (.of_forall fun ω => by simp [Real.norm_eq_abs,copyCoordinate,signVector_abs])
  have hLift := condExp_snd_pairedInformation mixedFactorLaw (stationaryCopyLaw (M+M) a)
    (factorPast_le t) (copyPast_ambient _ t) hi stronglyMeasurable_const
    (stationaryCopy_condMean a t e)
  have hTower := condExp_condExp_of_le (μ := μ) (f := fun w : MixedPath M => copyCoordinate t e w.2)
    (mixedObservedPast_le_full M t) (mixedFullPast_ambient M t)
  rw [funext (mixedResponse_residualBlock t i)]
  refine hTower.symm.trans ((condExp_congr_ae hLift).trans ?_)
  rw [condExp_of_stronglyMeasurable ((mixedObservedPast_le_full M t).trans (mixedFullPast_ambient M t))
    stronglyMeasurable_const (integrable_const (0 : ℝ))]

private theorem condExp_protected_second {M : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin M) :
    (mixedLaw M a)[(fun w => mixedResponse t (residualBlockIndex M i) w *
      mixedResponse t (residualBlockIndex M j) w) | mixedObservedPast M t] =ᵐ[mixedLaw M a]
      fun w => stationaryCopyForecast a t w.2 (residualBlockIndex M i) (residualBlockIndex M j) := by
  let r := residualBlockIndex M i
  let s := residualBlockIndex M j
  let μ := mixedLaw M a
  let g (ω : SeedPath (M+M)) := stationaryCopyForecast a t ω r s
  have hg : StronglyMeasurable[copyPast (M+M) t] g := by
    simp_rw [g,stationaryCopyForecast_apply]
    exact (copyMomentEntry_measurable a t r s).stronglyMeasurable
  have hCond := stationaryCopy_condCovariance a t r s
  have hLift := condExp_snd_pairedInformation mixedFactorLaw (stationaryCopyLaw (M+M) a)
    (factorPast_le t) (copyPast_ambient _ t) (copyPair_integrable a t r s) hg hCond
  have hgi : Integrable g (stationaryCopyLaw (M+M) a) := integrable_condExp.congr hCond
  have hTower := condExp_condExp_of_le (μ := μ)
    (f := fun w : MixedPath M => copyCoordinate t r w.2*copyCoordinate t s w.2)
    (mixedObservedPast_le_full M t) (mixedFullPast_ambient M t)
  simp_rw [mixedResponse_residualBlock]
  exact hTower.symm.trans ((condExp_congr_ae hLift).trans
    (Filter.Eventually.of_forall fun w => congrFun
      (condExp_of_stronglyMeasurable ((mixedObservedPast_le_full M t).trans (mixedFullPast_ambient M t))
        (protectedForecast_entry_measurable a t i j).stronglyMeasurable (hgi.comp_snd mixedFactorLaw)) w))

/-- The principal block is the true conditional covariance given exactly the
available observation history, with neither latent factors nor extra residuals revealed. -/
theorem mixedConditionalCovariance_residualBlock {M : ℕ} (a : CopyParameter) (t : ℤ) :
    (fun w => (mixedConditionalCovariance a t w).submatrix (residualBlockIndex M) (residualBlockIndex M))
      =ᵐ[mixedLaw M a] fun w => (stationaryCopyForecast a t w.2).submatrix (residualBlockIndex M)
        (residualBlockIndex M) := by
  have hMean := ae_all_iff.mpr (fun i : Fin M => condExp_protected_mean a t i)
  have hSecond := ae_all_iff.mpr (fun i : Fin M => ae_all_iff.mpr (fun j : Fin M => condExp_protected_second a t i j))
  filter_upwards [hMean,hSecond] with w hm hs
  ext i j
  simp only [Matrix.submatrix_apply,mixedConditionalCovariance,Matrix.of_apply,hm i,hm j,hs i j,zero_mul,sub_zero]

/-- On the protected block the observed-history target also agrees with the
factor covariance decomposition in equation (2.5). -/
theorem mixedConditionalCovariance_formula_residualBlock {M : ℕ} (a : CopyParameter) (t : ℤ) :
    (fun w => (mixedConditionalCovariance a t w).submatrix (residualBlockIndex M) (residualBlockIndex M))
      =ᵐ[mixedLaw M a] fun w => (mixedForecast a t w.2).submatrix (residualBlockIndex M)
        (residualBlockIndex M) :=
  (mixedConditionalCovariance_residualBlock a t).trans
    (.of_forall fun w => (mixedForecast_submatrix a t w.2).symm)

/-- Lower bound for the full true conditional covariance given the observed
past. It applies to any measurable predictor from the T available observations. -/
theorem mixedConditionalForecast_twoPoint_lower {M T : ℕ} (hM : 2 ≤ M) (hT : 400 ≤ T)
    (est : MixedObservation M T → Matrix (Fin (M+M)) (Fin (M+M)) ℝ) (hest : Measurable est) :
    ∃ a : CopyParameter, ENNReal.ofReal (1/4 : ℝ) ≤ (mixedLaw M a)
      {w | ((M+M : ℕ) : ℝ)/(24576*Real.sqrt T) ≤
        ‖est (mixedObservation (mixedFactorSample T w.1) (copySample T w.2)) -
          mixedConditionalCovariance a ((T : ℤ)+1) w‖} := by
  obtain ⟨a,ha⟩ := mixedForecast_projected_twoPoint_lower hM hT est hest
  refine ⟨a,ha.trans (measure_mono_ae ?_)⟩
  have hblock := mixedConditionalCovariance_residualBlock (M := M) a ((T : ℤ)+1)
  filter_upwards [hblock] with w hw
  intro hLower
  let L := est (mixedObservation (mixedFactorSample T w.1) (copySample T w.2))
  let Q := mixedConditionalCovariance a ((T : ℤ)+1) w
  let P := residualBlockIndex M
  have hc := principalBlock_opNorm_le P (residualBlockIndex_injective M) (L-Q)
  rw [Matrix.submatrix_sub] at hc
  change ‖L.submatrix P P-Q.submatrix P P‖ ≤ ‖L-Q‖ at hc
  have hProj : Q.submatrix P P = (stationaryCopyForecast a ((T : ℤ)+1) w.2).submatrix P P := hw
  rw [hProj] at hc
  change ((M+M : ℕ) : ℝ)/(24576*Real.sqrt T) ≤ ‖L-Q‖
  have he : ((M+M : ℕ) : ℝ)/(24576*Real.sqrt T) = (M : ℝ)/(12288*Real.sqrt T) := by
    push_cast
    ring
  rw [he]
  exact hLower.trans hc

/-- The full mixed model also has a minimax lower bound in expected
unnormalized operator norm. -/
theorem mixedConditionalForecast_expected_error_lower {M T : ℕ} (hM : 2 ≤ M) (hT : 400 ≤ T)
    (est : MixedObservation M T → Matrix (Fin (M+M)) (Fin (M+M)) ℝ) (hest : Measurable est) :
    ∃ a : CopyParameter, ENNReal.ofReal (((M+M : ℕ) : ℝ)/(98304*Real.sqrt T)) ≤
      ∫⁻ w, ENNReal.ofReal
        ‖est (mixedObservation (mixedFactorSample T w.1) (copySample T w.2)) -
          mixedConditionalCovariance a ((T : ℤ)+1) w‖ ∂mixedLaw M a := by
  obtain ⟨a,ha⟩ := mixedConditionalForecast_twoPoint_lower hM hT est hest
  let μ := mixedLaw M a
  let t := (T : ℤ)+1
  let c : ℝ := ((M+M : ℕ) : ℝ)/(24576*Real.sqrt T)
  let obs (w : MixedPath M) := mixedObservation (mixedFactorSample T w.1) (copySample T w.2)
  let loss (w : MixedPath M) := ‖est (obs w)-mixedConditionalCovariance a t w‖
  let failure : Set (MixedPath M) := {w | c ≤ loss w}
  have hObs : Measurable obs := (mixedObservation_measurable M T).comp
    (((mixedFactorSample_measurable T).comp measurable_fst).prodMk ((copySample_measurable T).comp measurable_snd))
  have hPast := (mixedObservedPast_le_full M t).trans (mixedFullPast_ambient M t)
  have hConditional (f : MixedPath M → ℝ) : Measurable (μ[f | mixedObservedPast M t]) :=
    (stronglyMeasurable_condExp.mono hPast).measurable
  have hCov : Measurable (mixedConditionalCovariance (M := M) a t) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    change Measurable (μ[(fun w => mixedResponse t i w * mixedResponse t j w) | mixedObservedPast M t] -
      μ[mixedResponse t i | mixedObservedPast M t] * μ[mixedResponse t j | mixedObservedPast M t])
    exact (hConditional (fun w => mixedResponse t i w * mixedResponse t j w)).sub
      ((hConditional (mixedResponse t i)).mul (hConditional (mixedResponse t j)))
  have hFailure : MeasurableSet failure := measurableSet_le measurable_const ((hest.comp hObs).sub hCov).norm
  have hC : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨a,?_⟩
  change ENNReal.ofReal (((M+M : ℕ) : ℝ)/(98304*Real.sqrt T)) ≤ ∫⁻ w, ENNReal.ofReal (loss w) ∂μ
  calc
    _ = ENNReal.ofReal c * ENNReal.ofReal (1/4 : ℝ) := by
      rw [← ENNReal.ofReal_mul hC]
      congr 1
      dsimp [c]
      ring
    _ ≤ ENNReal.ofReal c * μ failure := by gcongr
    _ = ∫⁻ w, failure.indicator (fun _ => ENNReal.ofReal c) w ∂μ :=
      (lintegral_indicator_const hFailure _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ failure
      · rw [Set.indicator_of_mem hw]
        exact ENNReal.ofReal_le_ofReal hw
      · simp [Set.indicator_of_notMem hw]

end
end PoetFormal.DCC
