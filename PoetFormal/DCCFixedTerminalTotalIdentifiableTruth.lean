import PoetFormal.DCCFixedTerminalTotalTruth
import PoetFormal.DCCIdentifiableFactorFullPanel

/-! Conditional covariance with two independent identifiable GARCH factors. The
conditioning field contains the whole two-sided observed-factor and protected
asset history, and all available mixed panel returns from dates one through T.
The auxiliary asset is included in the full panel on its actual return scale. -/

open MeasureTheory Filter
open scoped Matrix MeasureTheory BigOperators

namespace PoetFormal.DCC
noncomputable section

def identifiableTerminalObservable {d : ℕ} (t : ℤ) (w : IdentifiableFullPanelPath d) : ℝ :=
  identifiableFactor 0 t (w.2,w.1.1.2)

private def identifiableTerminalLatent {d : ℕ} (t : ℤ) (w : IdentifiableFullPanelPath d) : ℝ :=
  identifiableLatentFactor 0 t w.1.2

def identifiableTerminalProtected {d : ℕ} (A B : Fin (2+d) → ℝ) (t : ℤ)
    (w : IdentifiableFullPanelPath d) (k : Fin 2) : ℝ :=
  let j : Fin (2+d) := finSumFinEquiv (Sum.inl k)
  biasVaryingReturn t w.1.1.1.1 k + identifiableTerminalLatent t w * B j + identifiableTerminalObservable t w * A j

/-- Return on each individual traded asset, including dates after training. -/
def identifiableTerminalReturn {d : ℕ} (A B : Fin (2+d) → ℝ) (t : ℕ)
    (w : IdentifiableFullPanelPath d) (j : Fin (2+d)) : ℝ :=
  let noise := match (finSumFinEquiv.symm j : Fin 2 ⊕ Fin d) with
    | .inl k => biasVaryingReturn (t : ℤ) w.1.1.1.1 k
    | .inr k => fullBiasCompactShock (w.1.1.1.2 t) (Sum.inr k)
  noise + identifiableTerminalLatent t w * B j + identifiableTerminalObservable t w * A j

theorem identifiableTerminalReturn_sample {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (w : IdentifiableFullPanelPath d) (t : Fin T) (j : Fin (2+d)) :
    identifiableTerminalReturn A B (t.val+1) w j = identifiableMixedPanel (fullBiasMixedNoisePanel T) A B w t j := by
  simp only [identifiableTerminalReturn,identifiableMixedPanel,fullBiasMixedNoisePanel,Matrix.add_apply,
    Matrix.vecMulVec_apply,Matrix.of_apply,Nat.cast_add,Nat.cast_one,identifiablePanelLatent,identifiablePanelObserved,
    identifiableTerminalLatent,identifiableTerminalObservable]
  cases finSumFinEquiv.symm j <;> rfl

/-- The two protected assets and observed factor have a two-sided prehistory.
The remaining assets enter through the entire actually fitted panel. -/
abbrev identifiableTerminalObservedPast {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    MeasurableSpace (IdentifiableFullPanelPath d) :=
  Mixing.pastSigma (fun t (w : IdentifiableFullPanelPath d) =>
    (identifiableTerminalObservable t w,identifiableTerminalProtected A B t w)) (T : ℤ) ⊔
    ⨆ t ∈ Set.Icc 1 T, MeasurableSpace.comap (identifiableTerminalReturn A B t) inferInstance

private abbrev identUpper₁ (d T : ℕ) := @Prod.instMeasurableSpace _ _
  (fullBiasCoupledPast d T) (inferInstance : MeasurableSpace (SeedPath 3))
private abbrev identUpper₂ (d T : ℕ) := @Prod.instMeasurableSpace _ _
  (identUpper₁ d T) (inferInstance : MeasurableSpace JointBiasPath)
private abbrev identUpper (d T : ℕ) := @Prod.instMeasurableSpace _ _
  (identUpper₂ d T) (inferInstance : MeasurableSpace (ℤ → Bool))

private theorem identUpper_noise (d T : ℕ) :
    @Measurable _ _ (identUpper d T) (fullBiasCoupledPast d T) (fun w : IdentifiableFullPanelPath d => w.1.1.1) :=
  (@measurable_fst _ _ (fullBiasCoupledPast d T) (inferInstance : MeasurableSpace (SeedPath 3))).comp
    ((@measurable_fst _ _ (identUpper₁ d T) (inferInstance : MeasurableSpace JointBiasPath)).comp
      (@measurable_fst _ _ (identUpper₂ d T) (inferInstance : MeasurableSpace (ℤ → Bool))))

private theorem identUpper_ambient (d T : ℕ) : identUpper d T ≤ (inferInstance : MeasurableSpace (IdentifiableFullPanelPath d)) :=
  sup_le_sup (MeasurableSpace.comap_mono (sup_le_sup (MeasurableSpace.comap_mono
    (sup_le_sup (MeasurableSpace.comap_mono (fullBiasCoupledPast_le d T)) le_rfl)) le_rfl)) le_rfl

private theorem identObserved_le_upper {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    identifiableTerminalObservedPast A B T ≤ identUpper d T := by
  let Ω := IdentifiableFullPanelPath d
  have hBase := identUpper_noise d T
  have hAug := fullBiasCoupledResidualPast_le d T
  have hUpperF := @measurable_fst _ _ (identUpper₂ d T) (inferInstance : MeasurableSpace (ℤ → Bool))
  have hUpperFF := (@measurable_fst _ _ (identUpper₁ d T) (inferInstance : MeasurableSpace JointBiasPath)).comp hUpperF
  have hObsAmplitude := (@measurable_snd _ _ (fullBiasCoupledPast d T)
    (inferInstance : MeasurableSpace (SeedPath 3))).comp hUpperFF
  have hLatentPath := (@measurable_snd _ _ (identUpper₁ d T) (inferInstance : MeasurableSpace JointBiasPath)).comp hUpperF
  have hSign := @measurable_snd _ _ (identUpper₂ d T) (inferInstance : MeasurableSpace (ℤ → Bool))
  have hObs (s : ℤ) : Measurable[identUpper d T] (identifiableTerminalObservable (d := d) s) :=
    (identifiableFactor_measurable 0 s).comp (hSign.prodMk hObsAmplitude)
  have hLat (s : ℤ) : Measurable[identUpper d T] (identifiableTerminalLatent (d := d) s) :=
    (measurable_const.mul (identifiableFactor_measurable 0 s)).comp hLatentPath
  have hR (s : ℤ) (hs : s ≤ T) (k : Fin 2) : Measurable[identUpper d T]
      (fun w : Ω => biasVaryingReturn s w.1.1.1.1 k) :=
    ((measurable_pi_apply k).comp ((fullBiasCoupledResidualPast_measurable_protected d T hs).mono hAug le_rfl)).comp hBase
  let : MeasurableSpace (IdentifiableFullPanelPath d) := identUpper d T
  apply sup_le
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    apply measurable_iff_comap_le.mp
    exact (hObs s).prodMk (Measurable.of_eval fun k =>
      ((hR s hs k).add ((hLat s).mul_const _)).add ((hObs s).mul_const _))
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    apply measurable_iff_comap_le.mp
    apply Measurable.of_eval
    intro j
    unfold identifiableTerminalReturn
    cases (finSumFinEquiv.symm j : Fin 2 ⊕ Fin d) with
    | inl k => exact ((hR s (by exact_mod_cast hs.2) k).add ((hLat s).mul_const _)).add ((hObs s).mul_const _)
    | inr k =>
      have hX := ((fullBiasCoupledResidualPast_measurable_aux d T hs.2 k).mono hAug le_rfl).comp hBase
      exact (hX.add ((hLat s).mul_const _)).add ((hObs s).mul_const _)

theorem identifiableTerminalObservedPast_le {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    identifiableTerminalObservedPast A B T ≤ (inferInstance : MeasurableSpace (IdentifiableFullPanelPath d)) :=
  (identObserved_le_upper A B T).trans (identUpper_ambient d T)

private theorem identPairZero {d : ℕ} {A : Fin (2+d) → ℝ} {i : Fin d}
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (k : Fin 2) : A (finSumFinEquiv (Sum.inl k)) = 0 := by
  fin_cases k
  · exact hA 0
  · exact hA 1

private theorem identProtected_past {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    @Measurable _ _ (identifiableTerminalObservedPast A B T) (biasVaryingReturnPast ((T : ℤ)+1))
      (fun w : IdentifiableFullPanelPath d => w.1.1.1.1) := by
  apply Measurable.of_comap_le
  unfold biasVaryingReturnPast Mixing.pastSigma
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro s
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro hs
  rw [MeasurableSpace.comap_comp]
  have hs' : s ∈ Set.Iic (T : ℤ) := by simpa using hs
  have hFull : Measurable[identifiableTerminalObservedPast A B T] (fun w : IdentifiableFullPanelPath d =>
      (identifiableTerminalObservable s w,identifiableTerminalProtected A B s w)) := by
    apply Measurable.of_comap_le
    apply le_trans _ (le_sup_left : Mixing.pastSigma (fun t (w : IdentifiableFullPanelPath d) =>
      (identifiableTerminalObservable t w,identifiableTerminalProtected A B t w)) (T : ℤ) ≤ identifiableTerminalObservedPast A B T)
    apply le_iSup_of_le s
    exact le_iSup_of_le hs' le_rfl
  apply measurable_iff_comap_le.mp
  let : MeasurableSpace (IdentifiableFullPanelPath d) := identifiableTerminalObservedPast A B T
  apply Measurable.of_eval
  intro k
  have h := (measurable_pi_apply k).comp hFull.snd
  simpa only [Function.comp_apply,Function.comp_def,identifiableTerminalProtected,identPairZero hA,identPairZero hB,mul_zero,add_zero]
    using h

private theorem identScale_pred {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (j : Fin 3) :
    Measurable[identifiableTerminalObservedPast A B T]
      (fun w : IdentifiableFullPanelPath d => fullBiasTerminalScale T w.1.1.1.1 j) := by
  have hp := identProtected_past (T := T) A B i hA hB
  have h (k : Fin 2) := (biasVaryingVariance_measurable_returnPast ((T : ℤ)+1) _ le_rfl k).sqrt.comp hp
  fin_cases j
  · exact h 0
  · exact h 1
  · exact measurable_const

private theorem identLastShock_pred {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d) (hT : 0 < T)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (j : Fin 3) :
    AEStronglyMeasurable[identifiableTerminalObservedPast A B T]
      (fun w : IdentifiableFullPanelPath d => fullBiasCompactShock (w.1.1.1.2 T) (biasTerminalThreeIndex i j))
      (identifiableFullPanelLaw d) := by
  have hp := identProtected_past (T := T) A B i hA hB
  have hPair (k : Fin 2) : AEStronglyMeasurable[identifiableTerminalObservedPast A B T]
      (fun w : IdentifiableFullPanelPath d => fullBiasCompactShock (w.1.1.1.2 T) (Sum.inl k)) (identifiableFullPanelLaw d) := by
    have h : Measurable[biasVaryingReturnPast ((T : ℤ)+1)] (biasShockPath (T : ℤ)) := by
      rw [biasVaryingReturnPast_eq]
      exact Measurable.of_comap_le (le_iSup_of_le (T : ℤ) (le_iSup_of_le
        (show (T : ℤ) ∈ Set.Iic (((T : ℤ)+1)-1) from by simp) le_rfl))
    apply (((measurable_pi_apply k).comp h).comp hp).stronglyMeasurable.aestronglyMeasurable.congr
    filter_upwards [identifiableFullPanel_pairShocks d] with w hw
    exact (hw T k).symm
  have hAux : Measurable[identifiableTerminalObservedPast A B T]
      (fun w : IdentifiableFullPanelPath d => fullBiasCompactShock (w.1.1.1.2 T) (Sum.inr i)) := by
    have hR : Measurable[identifiableTerminalObservedPast A B T] (identifiableTerminalReturn A B T) := by
      apply Measurable.of_comap_le
      apply le_trans _ (le_sup_right : (⨆ t ∈ Set.Icc 1 T,
        MeasurableSpace.comap (identifiableTerminalReturn A B t) inferInstance) ≤ identifiableTerminalObservedPast A B T)
      apply le_iSup_of_le T
      exact le_iSup_of_le (show T ∈ Set.Icc 1 T from ⟨hT,le_rfl⟩) le_rfl
    have hRow := (measurable_pi_apply (finSumFinEquiv (Sum.inr i) : Fin (2+d))).comp hR
    have ha : A (finSumFinEquiv (Sum.inr i)) = 0 := hA 2
    have hb : B (finSumFinEquiv (Sum.inr i)) = 0 := hB 2
    simpa only [Function.comp_def,identifiableTerminalReturn,Equiv.symm_apply_apply,ha,hb,mul_zero,add_zero] using hRow
  fin_cases j
  · exact hPair 0
  · exact hPair 1
  · exact hAux.stronglyMeasurable.aestronglyMeasurable

private theorem ident_condExp_upper {d T : ℕ} {f g : (ℕ → FullBiasCompactState d) → ℝ}
    (hfM : Measurable f) (hf : Integrable f (fullBiasPathLaw d)) (hg : Measurable[fullBiasHistorySigma d T] g)
    (hCond : (fullBiasPathLaw d)[f | fullBiasHistorySigma d T] =ᵐ[fullBiasPathLaw d] g) :
    (identifiableFullPanelLaw d)[fun w => f w.1.1.1.2 | identUpper d T] =ᵐ[identifiableFullPanelLaw d] fun w => g w.1.1.1.2 := by
  let Z := IdentifiableNoiseSource d
  let ν := fullBiasCoupledPathLaw d
  have hN := fullBiasCoupledPast_le d T
  have h₁ : (identUpper₁ d T) ≤ (inferInstance : MeasurableSpace (Z × SeedPath 3)) := sup_le_sup (MeasurableSpace.comap_mono hN) le_rfl
  have h₂ : (identUpper₂ d T) ≤ (inferInstance : MeasurableSpace (IdentifiableMixedBase Z)) := sup_le_sup (MeasurableSpace.comap_mono h₁) le_rfl
  have hI := (fullBiasCoupledPathLaw_snd d).integrable_comp_of_integrable hf
  have h₀ := fullBiasCoupledPast_condExp_snd d T hfM hf hg hCond
  have hG : Measurable[fullBiasCoupledPast d T] (fun w : Z => g w.2) :=
    hg.comp (@measurable_snd _ _ (seedPast 3 ((T : ℤ)+1)) (fullBiasHistorySigma d T))
  have hG₁ := hG.comp (@measurable_fst _ _ (fullBiasCoupledPast d T) (inferInstance : MeasurableSpace (SeedPath 3)))
  have hG₂ := hG₁.comp (@measurable_fst _ _ (identUpper₁ d T) (inferInstance : MeasurableSpace JointBiasPath))
  have ha := condExp_fst_with_independent_source ν biasPathLaw hN hI hG h₀
  have hb := condExp_fst_with_independent_source (ν.prod biasPathLaw) jointBiasLaw h₁ (hI.comp_fst biasPathLaw) hG₁ ha
  exact condExp_fst_with_independent_source (identifiableMixedBaseLaw ν) observedSignPathLaw h₂
    ((hI.comp_fst biasPathLaw).comp_fst jointBiasLaw) hG₂ hb

private theorem ident_condExp_smaller {d T : ℕ} (A B : Fin (2+d) → ℝ)
    {f g : (ℕ → FullBiasCompactState d) → ℝ}
    (hfM : Measurable f) (hf : Integrable f (fullBiasPathLaw d)) (hg : Measurable[fullBiasHistorySigma d T] g)
    (hCond : (fullBiasPathLaw d)[f | fullBiasHistorySigma d T] =ᵐ[fullBiasPathLaw d] g)
    (hPred : AEStronglyMeasurable[identifiableTerminalObservedPast A B T] (fun w : IdentifiableFullPanelPath d => g w.1.1.1.2)
      (identifiableFullPanelLaw d)) :
    (identifiableFullPanelLaw d)[fun w => f w.1.1.1.2 | identifiableTerminalObservedPast A B T]
      =ᵐ[identifiableFullPanelLaw d] fun w => g w.1.1.1.2 := by
  have hBig := identUpper_ambient d T
  have hSmall := identObserved_le_upper A B T
  have h := ident_condExp_upper hfM hf hg hCond
  exact (condExp_condExp_of_le hSmall hBig).symm.trans ((condExp_congr_ae h).trans
    (condExp_of_aestronglyMeasurable' (hSmall.trans hBig) hPred (integrable_condExp.congr h)))

private theorem identCorrelation_pred {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d) (hT : 0 < T)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (j k : Fin 3) :
    AEStronglyMeasurable[identifiableTerminalObservedPast A B T]
      (fun w : IdentifiableFullPanelPath d => fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T) j k) (identifiableFullPanelLaw d) := by
  let J := biasTerminalThreeIndex i
  let Q (w : IdentifiableFullPanelPath d) := fullBiasRawState (w.1.1.1.2 T).1 (fun l => ((w.1.1.1.2 T).2 l : ℝ))
  let z (j : Fin 3) (w : IdentifiableFullPanelPath d) := fullBiasCompactShock (w.1.1.1.2 T) (J j)
  have hz := identLastShock_pred A B i hT hA hB
  have hQ (a b : Fin 3) : AEStronglyMeasurable[identifiableTerminalObservedPast A B T]
      (fun w => Q w (J a) (J b)) (identifiableFullPanelLaw d) := by
    change AEStronglyMeasurable[identifiableTerminalObservedPast A B T]
      (fun w => (17/24 : ℝ)*fullBiasTarget d (J a) (J b)+(7/24 : ℝ)*(z a w*z b w)) (identifiableFullPanelLaw d)
    exact aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul ((hz a).mul (hz b)))
  simp_rw [fullBiasTerminalTrueCorrelation_entry]
  exact (hQ j k).div₀ ((Real.continuous_sqrt.comp_aestronglyMeasurable (hQ j j)).mul
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hQ k k)))

private theorem identScaledReturn_agreement {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    ∀ᵐ w ∂identifiableFullPanelLaw d, ∀ j, identifiableTerminalReturn A B (T+1) w (fullBiasTerminalRows i j) =
      fullBiasTerminalScale T w.1.1.1.1 j * fullBiasCompactShock (w.1.1.1.2 (T+1)) (biasTerminalThreeIndex i j) := by
  filter_upwards [identifiableFullPanel_pairShocks d] with w hw
  intro j
  have hs (a : Fin 2) : fullBiasCompactShock (w.1.1.1.2 (T+1)) (Sum.inl a) =
      biasShockPath ((T : ℤ)+1) w.1.1.1.1 a := by simpa only [Nat.cast_add,Nat.cast_one] using hw (T+1) a
  simp only [identifiableTerminalReturn]
  rw [hA j,hB j,mul_zero,mul_zero,add_zero,add_zero,
    show finSumFinEquiv.symm (fullBiasTerminalRows i j) = biasTerminalThreeIndex i j from finSumFinEquiv.symm_apply_apply _]
  fin_cases j
  · change biasVaryingReturn (↑(T+1 : ℕ)) w.1.1.1.1 0 =
      Real.sqrt (biasVaryingVariance ((T : ℤ)+1) w.1.1.1.1 0) * fullBiasCompactShock (w.1.1.1.2 (T+1)) (Sum.inl 0)
    rw [hs,Nat.cast_add,Nat.cast_one,biasVaryingReturn]
  · change biasVaryingReturn (↑(T+1 : ℕ)) w.1.1.1.1 1 =
      Real.sqrt (biasVaryingVariance ((T : ℤ)+1) w.1.1.1.1 1) * fullBiasCompactShock (w.1.1.1.2 (T+1)) (Sum.inl 1)
    rw [hs,Nat.cast_add,Nat.cast_one,biasVaryingReturn]
  · exact (one_mul _).symm

/-- Full next-return conditional covariance given the observed factor and
all observed asset returns, on the probability space with identifiable factors. -/
def identifiableTerminalConditionalCovariance {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ)
    (w : IdentifiableFullPanelPath d) : Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  let μ := identifiableFullPanelLaw d
  let Y (j : Fin (2+d)) (w : IdentifiableFullPanelPath d) := identifiableTerminalReturn A B (T+1) w j
  Matrix.of fun j k => μ[Y j*Y k | identifiableTerminalObservedPast A B T] w -
    μ[Y j | identifiableTerminalObservedPast A B T] w * μ[Y k | identifiableTerminalObservedPast A B T] w

set_option maxHeartbeats 1000000 in
theorem identifiableTerminalReturn_conditionalMoments_three {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hT : 0 < T) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    let rows := fullBiasTerminalRows i
    ∀ᵐ w ∂identifiableFullPanelLaw d,
      (∀ j, (identifiableFullPanelLaw d)[fun z => identifiableTerminalReturn A B (T+1) z (rows j) |
        identifiableTerminalObservedPast A B T] w = 0) ∧
      (∀ j k, (identifiableFullPanelLaw d)[(fun z => identifiableTerminalReturn A B (T+1) z (rows j)) *
        (fun z => identifiableTerminalReturn A B (T+1) z (rows k)) | identifiableTerminalObservedPast A B T] w =
        (fullBiasTerminalScale T w.1.1.1.1 j * fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T) j k) *
          fullBiasTerminalScale T w.1.1.1.1 k) := by
  intro rows
  let Ω := IdentifiableFullPanelPath d
  let μ := identifiableFullPanelLaw d
  let Z (j : Fin 3) (x : ℕ → FullBiasCompactState d) := fullBiasCompactShock (x (T+1)) (biasTerminalThreeIndex i j)
  let z (j : Fin 3) (w : Ω) := Z j w.1.1.1.2
  let v (j : Fin 3) (w : Ω) := fullBiasTerminalScale T w.1.1.1.1 j
  let R (j : Fin 3) := v j*z j
  let Y (j : Fin 3) (w : Ω) := identifiableTerminalReturn A B (T+1) w (rows j)
  let C (j k : Fin 3) (w : Ω) := fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T) j k
  have hm := (identObserved_le_upper A B T).trans (identUpper_ambient d T)
  have hP := identifiableFullPanel_stateLaw d
  have hZM (j : Fin 3) : Measurable (Z j) := (fullBiasCompactShock_continuous _).measurable.comp (measurable_pi_apply _)
  have hZB (j : Fin 3) (w : ℕ → FullBiasCompactState d) : |Z j w| ≤ fullBiasShockRadius := fullBiasCompactShock_abs_le _ _
  have hZI (j : Fin 3) : Integrable (Z j) (fullBiasPathLaw d) := Integrable.of_bound (hZM j).aestronglyMeasurable _
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hZB j w)
  have hV (j : Fin 3) : Measurable[identifiableTerminalObservedPast A B T] (v j) := identScale_pred A B i hA hB j
  have hRM (j : Fin 3) : Measurable (R j) := ((hV j).mono hm le_rfl).mul ((hZM j).comp hP.measurable)
  have hRB (j : Fin 3) (w : Ω) : |R j w| ≤ fullBiasShockRadius := by
    have hh := fullBiasTerminalScale_bounds T w.1.1.1.1 j
    change |v j w*z j w| ≤ _
    rw [abs_mul,abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/2).trans hh.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans (hZB j _)
  have hRI (j : Fin 3) : Integrable (R j) μ := Integrable.of_bound (hRM j).aestronglyMeasurable _
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hRB j w)
  have hBoundProd {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
      (u s : X → ℝ) (hu : Measurable u) (hs : Measurable s)
      (hu' : ∀ w, |u w| ≤ fullBiasShockRadius) (hs' : ∀ w, |s w| ≤ fullBiasShockRadius) :
      Integrable (u*s) ν := Integrable.of_bound (hu.mul hs).aestronglyMeasurable _ (.of_forall fun w => by
        rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hu' w) (hs' w) (abs_nonneg _) fullBiasShockRadius_nonneg)
  have hY (j : Fin 3) : Y j =ᵐ[μ] R j := (identScaledReturn_agreement (T := T) A B i hA hB).mono fun w hw => hw j
  have hMean (j : Fin 3) : μ[Y j | identifiableTerminalObservedPast A B T] =ᵐ[μ] 0 := by
    have hZ : μ[z j | identifiableTerminalObservedPast A B T] =ᵐ[μ] 0 :=
      ident_condExp_smaller A B (hZM j) (hZI j) measurable_const (fullBiasPathLaw_condExp_shock _) aestronglyMeasurable_const
    refine (condExp_congr_ae (hY j)).trans ((condExp_mul_of_stronglyMeasurable_left
      (hV j).stronglyMeasurable (hRI j) (hP.integrable_comp_of_integrable (hZI j))).trans ?_)
    filter_upwards [hZ] with w hw
    change v j w*μ[z j | identifiableTerminalObservedPast A B T] w = 0
    rw [show μ[z j | identifiableTerminalObservedPast A B T] w = 0 from hw,mul_zero]
  have hSecond (j k : Fin 3) : μ[Y j*Y k | identifiableTerminalObservedPast A B T] =ᵐ[μ]
      fun w => (v j w*v k w)*C j k w := by
    have hZZI := hBoundProd (fullBiasPathLaw d) (Z j) (Z k) (hZM j) (hZM k) (hZB j) (hZB k)
    have hBase : (fullBiasPathLaw d)[Z j*Z k | fullBiasHistorySigma d T] =ᵐ[fullBiasPathLaw d] fun x =>
        fullBiasTerminalTrueCorrelation i (x T) j k := by
      simp_rw [fullBiasTerminalTrueCorrelation_entry]
      exact fullBiasPathLaw_condExp_shock_mul _ _
    have hZZ : μ[z j*z k | identifiableTerminalObservedPast A B T] =ᵐ[μ] C j k :=
      ident_condExp_smaller A B ((hZM j).mul (hZM k)) hZZI
        ((fullBiasTerminalTrueCorrelation_state_measurable i j k).comp (fullBiasHistorySigma_eval d T)) hBase
        (identCorrelation_pred A B i hT hA hB j k)
    have hrI := hBoundProd μ (R j) (R k) (hRM j) (hRM k) (hRB j) (hRB k)
    have heq : R j*R k = (v j*v k)*(z j*z k) := by funext w; simp only [R,Pi.mul_apply]; ring
    refine (condExp_congr_ae ((hY j).mul (hY k))).trans ?_
    rw [heq] at hrI ⊢
    refine (condExp_mul_of_stronglyMeasurable_left ((hV j).mul (hV k)).stronglyMeasurable hrI
      (hP.integrable_comp_of_integrable hZZI)).trans ?_
    filter_upwards [hZZ] with w hw
    change (v j w*v k w)*μ[z j*z k | identifiableTerminalObservedPast A B T] w = _
    rw [hw]
  filter_upwards [ae_all_iff.mpr hMean,ae_all_iff.mpr fun j => ae_all_iff.mpr (hSecond j)] with w hM hS
  refine ⟨fun j => hM j, fun j k => ?_⟩
  change μ[Y j*Y k | identifiableTerminalObservedPast A B T] w = (v j w*C j k w)*v k w
  rw [hS j k]
  ring

theorem identifiableTerminalConditionalCovariance_three {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hT : 0 < T) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    let rows := fullBiasTerminalRows i
    (fun w : IdentifiableFullPanelPath d => (identifiableTerminalConditionalCovariance A B T w).submatrix rows rows)
      =ᵐ[identifiableFullPanelLaw d] fun w =>
        Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1)*fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T)*
          Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1) := by
  intro rows
  filter_upwards [identifiableTerminalReturn_conditionalMoments_three A B i hT hA hB] with w h
  ext j k
  rw [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [identifiableTerminalConditionalCovariance,Matrix.of_apply]
  rw [h.1 j,h.1 k,h.2 j k,zero_mul,sub_zero]

end
end PoetFormal.DCC

