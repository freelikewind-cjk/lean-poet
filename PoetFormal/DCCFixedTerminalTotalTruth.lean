import PoetFormal.DCCFixedTerminalTotalCoupling
import PoetFormal.DCCFixedTerminalReference
import PoetFormal.DCCSelectedReturnTruth

/-! The population covariance on three traded assets after conditioning on
the complete observed sample. The auxiliary asset and both original assets
have zero true loadings on each factor. The two original volatility forecasts
are recovered from their own return history. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators Matrix.Norms.L2Operator MeasureTheory

namespace PoetFormal.DCC

noncomputable section

/-- Rows used for the joint pair and auxiliary terminal comparison. -/
def fullBiasTerminalRows {d : ℕ} (i : Fin d) : Fin 3 ↪ Fin (2+d) where
  toFun := finSumFinEquiv ∘ biasTerminalThreeIndex i
  inj' := by
    intro j k h
    have hh := finSumFinEquiv.injective h
    fin_cases j <;> fin_cases k <;> first | rfl | norm_num [biasTerminalThreeIndex] at hh

/-- The original marginal standard deviations at the one-step forecast date;
the auxiliary return has unit conditional variance. -/
def fullBiasTerminalScale (T : ℕ) (ω : SeedPath 3) : Fin 3 → ℝ :=
  ![Real.sqrt (biasVaryingVariance ((T : ℤ)+1) ω 0),
    Real.sqrt (biasVaryingVariance ((T : ℤ)+1) ω 1),1]

theorem fullBiasTerminalScale_bounds (T : ℕ) (ω : SeedPath 3) (j : Fin 3) :
    (1/2 : ℝ) ≤ fullBiasTerminalScale T ω j ∧ fullBiasTerminalScale T ω j ≤ 1 := by
  have h (k : Fin 2) : (1/2 : ℝ) ≤ Real.sqrt (biasVaryingVariance ((T : ℤ)+1) ω k) ∧
      Real.sqrt (biasVaryingVariance ((T : ℤ)+1) ω k) ≤ 1 := by
    have hV := biasVaryingVariance_bounds ((T : ℤ)+1) ω k
    constructor
    · apply (Real.le_sqrt (by norm_num) (by linarith only [hV.1])).2
      linarith only [hV.1]
    · exact (Real.sqrt_le_sqrt hV.2).trans_eq Real.sqrt_one
  fin_cases j
  · exact h 0
  · exact h 1
  · norm_num [fullBiasTerminalScale]

theorem fullBiasRankSampleLaw_coupledNoise (d T : ℕ) :
    MeasurePreserving (fun w : FullBiasRankSample d T => w.1.1)
      (fullBiasRankSampleLaw d T) (fullBiasCoupledPathLaw d) := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let Z := SeedPath 3 × (ℕ → FullBiasCompactState d)
  let μ := fullBiasCoupledPathLaw d
  have h₁ : MeasurePreserving (Prod.fst : FullBiasRankSample d T → Z × SignState T)
      (fullBiasRankSampleLaw d T) (μ.prod ν) := ⟨measurable_fst,Measure.fst_prod⟩
  have h₂ : MeasurePreserving (Prod.fst : Z × SignState T → Z) (μ.prod ν) μ :=
    ⟨measurable_fst,Measure.fst_prod⟩
  exact h₂.comp h₁

private theorem terminalPairZero {d : ℕ} {A : Fin (2+d) → ℝ} {i : Fin d}
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (k : Fin 2) : A (finSumFinEquiv (Sum.inl k)) = 0 := by
  fin_cases k
  · exact hA 0
  · exact hA 1

private theorem terminalScale_pred {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (j : Fin 3) :
    Measurable[fullBiasRankObservedPast (T := T) A B T]
      (fun w : FullBiasRankSample d T => fullBiasTerminalScale T w.1.1.1 j) := by
  have hP := Measurable.of_comap_le (fullBiasRankObservedPast_protected_le (T := T) A B T le_rfl
    (terminalPairZero hB))
  have h (k : Fin 2) := (biasVaryingVariance_measurable_returnPast ((T : ℤ)+1) ((T : ℤ)+1) le_rfl k).sqrt.comp hP
  fin_cases j
  · exact h 0
  · exact h 1
  · exact measurable_const

private theorem terminalLastShock_pred {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d) (hT : 0 < T)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (j : Fin 3) :
    AEStronglyMeasurable[fullBiasRankObservedPast (T := T) A B T]
      (fun w : FullBiasRankSample d T => fullBiasCompactShock (w.1.1.2 T) (biasTerminalThreeIndex i j))
      (fullBiasRankSampleLaw d T) := by
  let μ := fullBiasRankSampleLaw d T
  let Ω := FullBiasRankSample d T
  have hP := Measurable.of_comap_le (fullBiasRankObservedPast_protected_le (T := T) A B T le_rfl
    (terminalPairZero hB))
  have hObs (k : Fin 2) : Measurable[fullBiasRankObservedPast (T := T) A B T] (fun w : Ω => biasShockPath (T : ℤ) w.1.1.1 k) := by
    have h : Measurable[biasVaryingReturnPast ((T : ℤ)+1)] (biasShockPath (T : ℤ)) := by
      rw [biasVaryingReturnPast_eq]
      exact Measurable.of_comap_le (le_iSup_of_le (T : ℤ) (le_iSup_of_le
        (show (T : ℤ) ∈ Set.Iic (((T : ℤ)+1)-1) from by simp) le_rfl))
    exact ((measurable_pi_apply k).comp h).comp hP
  have hPair (k : Fin 2) : AEStronglyMeasurable[fullBiasRankObservedPast (T := T) A B T] (fun w : Ω => fullBiasCompactShock (w.1.1.2 T) (Sum.inl k)) μ := by
    apply (hObs k).stronglyMeasurable.aestronglyMeasurable.congr
    filter_upwards [(fullBiasRankSampleLaw_coupledNoise d T).quasiMeasurePreserving.ae
      (fullBiasCoupledPathLaw_pairShocks d)] with w hw
    exact (hw T k).symm
  have hAux : Measurable[fullBiasRankObservedPast (T := T) A B T] (fun w : Ω => fullBiasCompactShock (w.1.1.2 T) (Sum.inr i)) := by
    let k : Fin T := ⟨T-1,by omega⟩
    let j : FullBiasObservedDates T T := ⟨k,k.isLt⟩
    let r : Fin (2+d) := finSumFinEquiv (Sum.inr i)
    have hk : k.val+1=T := by dsimp [k]; omega
    have hHistory : Measurable[fullBiasRankObservedPast (T := T) A B T] (fullBiasRankObservedHistory (T := T) A B T) :=
      Measurable.of_comap_le le_sup_right
    have hR := (measurable_pi_apply r).comp ((measurable_pi_apply j).comp hHistory).snd
    have ha : A r = 0 := hA 2
    have hb : B r = 0 := hB 2
    have he : (fun w : Ω => (fullBiasRankObservedHistory A B T w j).2 r) =
        fun w => fullBiasCompactShock (w.1.1.2 T) (Sum.inr i) := by
      funext w
      change fullBiasRankObservation A B w k r = _
      simp only [fullBiasRankObservation,Matrix.add_apply,Matrix.vecMulVec_apply,ha,hb,mul_zero,add_zero,
        fullBiasMixedNoisePanel,Matrix.of_apply,r,Equiv.symm_apply_apply,hk]
    exact he ▸ hR
  fin_cases j
  · exact hPair 0
  · exact hPair 1
  · exact hAux.stronglyMeasurable.aestronglyMeasurable

theorem fullBiasTerminalTrueCorrelation_entry {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) (j k : Fin 3) :
    let q := fullBiasRawState x.1 (fun l => (x.2 l : ℝ))
    let J := biasTerminalThreeIndex i
    fullBiasTerminalTrueCorrelation i x j k =
      q (J j) (J k) / (Real.sqrt (q (J j) (J j)) * Real.sqrt (q (J k) (J k))) := by
  dsimp only
  simp only [fullBiasTerminalTrueCorrelation,conditionalCovariance,diagonalScale,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Matrix.submatrix_apply,div_eq_mul_inv,mul_inv]
  ring

private theorem terminalTrueCorrelation_pred {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d) (hT : 0 < T)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (j k : Fin 3) :
    AEStronglyMeasurable[fullBiasRankObservedPast (T := T) A B T]
      (fun w : FullBiasRankSample d T => fullBiasTerminalTrueCorrelation i (w.1.1.2 T) j k)
      (fullBiasRankSampleLaw d T) := by
  let J := biasTerminalThreeIndex i
  let Q (w : FullBiasRankSample d T) := fullBiasRawState (w.1.1.2 T).1 (fun l => ((w.1.1.2 T).2 l : ℝ))
  let z (j : Fin 3) (w : FullBiasRankSample d T) := fullBiasCompactShock (w.1.1.2 T) (J j)
  have hz := terminalLastShock_pred A B i hT hA hB
  have hQ (a b : Fin 3) : AEStronglyMeasurable[fullBiasRankObservedPast (T := T) A B T]
      (fun w => Q w (J a) (J b)) (fullBiasRankSampleLaw d T) := by
    change AEStronglyMeasurable[fullBiasRankObservedPast (T := T) A B T]
      (fun w => (17/24 : ℝ)*fullBiasTarget d (J a) (J b)+(7/24 : ℝ)*(z a w*z b w)) (fullBiasRankSampleLaw d T)
    exact aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul ((hz a).mul (hz b)))
  simp_rw [fullBiasTerminalTrueCorrelation_entry]
  exact (hQ j k).div₀ ((Real.continuous_sqrt.comp_aestronglyMeasurable (hQ j j)).mul
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hQ k k)))

private abbrev terminalAugmentedOne (d T : ℕ) := @Prod.instMeasurableSpace _ _
  (fullBiasCoupledPast d T) (inferInstance : MeasurableSpace (SignState T))

private abbrev terminalAugmented (d T : ℕ) := @Prod.instMeasurableSpace _ _
  (terminalAugmentedOne d T) (inferInstance : MeasurableSpace (SignState T))

private theorem terminal_rank_condExp {d T : ℕ} (A B : Fin (2+d) → ℝ)
    {f g : (ℕ → FullBiasCompactState d) → ℝ} (hfM : Measurable f) (hf : Integrable f (fullBiasPathLaw d))
    (hg : Measurable[fullBiasHistorySigma d T] g)
    (hCond : (fullBiasPathLaw d)[f | fullBiasHistorySigma d T] =ᵐ[fullBiasPathLaw d] g)
    (hPred : AEStronglyMeasurable[fullBiasRankObservedPast (T := T) A B T]
      (fun w : FullBiasRankSample d T => g w.1.1.2) (fullBiasRankSampleLaw d T)) :
    (fullBiasRankSampleLaw d T)[fun w => f w.1.1.2 | fullBiasRankObservedPast A B T]
      =ᵐ[fullBiasRankSampleLaw d T] fun w => g w.1.1.2 := by
  let Z := SeedPath 3 × (ℕ → FullBiasCompactState d)
  let S := SignState T
  let Q := fullBiasCoupledPathLaw d
  let ν := uniformOn (Set.univ : Set S)
  let μ := fullBiasRankSampleLaw d T
  have hZ := fullBiasCoupledPast_le d T
  have hx : Measurable[(fullBiasCoupledPast d T)] (fun w : Z => g w.2) :=
    hg.comp (@measurable_snd _ _ (seedPast 3 ((T : ℤ)+1)) (fullBiasHistorySigma d T))
  have hI := (fullBiasCoupledPathLaw_snd d).integrable_comp_of_integrable hf
  have h₀ := fullBiasCoupledPast_condExp_snd d T hfM hf hg hCond
  have h₁ := condExp_fst_with_independent_source Q ν hZ hI hx h₀
  have hZS : (terminalAugmentedOne d T) ≤ (inferInstance : MeasurableSpace (Z × S)) :=
    sup_le_sup (MeasurableSpace.comap_mono hZ) le_rfl
  have hx' : Measurable[(terminalAugmentedOne d T)] (fun w : Z × S => g w.1.2) := hx.comp (@measurable_fst Z S (fullBiasCoupledPast d T) inferInstance)
  have h₂ : μ[fun w => f w.1.1.2 | (terminalAugmented d T)] =ᵐ[μ] fun w => g w.1.1.2 :=
    condExp_fst_with_independent_source (Q.prod ν) ν hZS (hI.comp_fst ν) hx' h₁
  have hBig : (terminalAugmented d T) ≤ (inferInstance : MeasurableSpace (FullBiasRankSample d T)) :=
    sup_le_sup (MeasurableSpace.comap_mono hZS) le_rfl
  have hSmall : fullBiasRankObservedPast (T := T) A B T ≤ (terminalAugmented d T) := (fullBiasRankObservedPast_le A B T).trans
    (sup_le_sup (MeasurableSpace.comap_mono (sup_le_sup (MeasurableSpace.comap_mono
      (fullBiasCoupledResidualPast_le d T)) le_rfl)) le_rfl)
  refine (condExp_condExp_of_le hSmall hBig).symm.trans ((condExp_congr_ae h₂).trans ?_)
  exact condExp_of_aestronglyMeasurable' (hSmall.trans hBig) hPred (integrable_condExp.congr h₂)

theorem fullBiasTerminalTrueCorrelation_state_measurable {d : ℕ} (i : Fin d) (j k : Fin 3) :
    Measurable (fun x : FullBiasCompactState d => fullBiasTerminalTrueCorrelation i x j k) := by
  let J := biasTerminalThreeIndex i
  let Q (x : FullBiasCompactState d) := fullBiasRawState x.1 (fun l => (x.2 l : ℝ))
  have h (a b : Fin 3) : Measurable (fun x => Q x (J a) (J b)) := by
    change Measurable (fun x : FullBiasCompactState d => (17/24 : ℝ)*fullBiasTarget d (J a) (J b) +
      (7/24 : ℝ)*(fullBiasCompactShock x (J a)*fullBiasCompactShock x (J b)))
    exact measurable_const.add (measurable_const.mul
      ((fullBiasCompactShock_continuous _).measurable.mul (fullBiasCompactShock_continuous _).measurable))
  simp_rw [fullBiasTerminalTrueCorrelation_entry]
  exact (h j k).div ((h j j).sqrt.mul (h k k).sqrt)

private def terminalRankShock {d T : ℕ} (i : Fin d) (j : Fin 3) (w : FullBiasRankSample d T) : ℝ :=
  fullBiasCompactShock (w.1.1.2 (T+1)) (biasTerminalThreeIndex i j)

/-- Standardized moments on all three rows, conditional on the observed
factor and every asset return through the last sample date. -/
theorem fullBiasRankObservedPast_terminal_shock_moments {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hT : 0 < T) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0)
    (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    let μ := fullBiasRankSampleLaw d T
    let m := fullBiasRankObservedPast (T := T) A B T
    let z (j : Fin 3) (w : FullBiasRankSample d T) :=
      fullBiasCompactShock (w.1.1.2 (T+1)) (biasTerminalThreeIndex i j)
    (∀ j, μ[z j | m] =ᵐ[μ] 0) ∧ ∀ j k, μ[z j*z k | m] =ᵐ[μ] fun w =>
      fullBiasTerminalTrueCorrelation i (w.1.1.2 T) j k := by
  intro μ m z
  let Z (j : Fin 3) (x : ℕ → FullBiasCompactState d) := fullBiasCompactShock (x (T+1)) (biasTerminalThreeIndex i j)
  have hZ (j : Fin 3) : Measurable (Z j) := (fullBiasCompactShock_continuous _).measurable.comp (measurable_pi_apply _)
  have hBound (j : Fin 3) (x : ℕ → FullBiasCompactState d) : |Z j x| ≤ fullBiasShockRadius :=
    fullBiasCompactShock_abs_le _ _
  constructor
  · intro j
    have hI := Integrable.of_bound (μ := fullBiasPathLaw d) (hZ j).aestronglyMeasurable fullBiasShockRadius
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBound j x)
    exact terminal_rank_condExp A B (hZ j) hI measurable_const (fullBiasPathLaw_condExp_shock _)
      aestronglyMeasurable_const
  · intro j k
    have hI := Integrable.of_bound (μ := fullBiasPathLaw d) ((hZ j).mul (hZ k)).aestronglyMeasurable
      (fullBiasShockRadius*fullBiasShockRadius) (Eventually.of_forall fun x => by
        rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hBound j x) (hBound k x) (abs_nonneg _) fullBiasShockRadius_nonneg)
    have hC : (fullBiasPathLaw d)[Z j*Z k | fullBiasHistorySigma d T] =ᵐ[fullBiasPathLaw d] fun x =>
        fullBiasTerminalTrueCorrelation i (x T) j k := by
      simp_rw [fullBiasTerminalTrueCorrelation_entry]
      exact fullBiasPathLaw_condExp_shock_mul _ _
    exact terminal_rank_condExp A B ((hZ j).mul (hZ k)) hI
      ((fullBiasTerminalTrueCorrelation_state_measurable i j k).comp (fullBiasHistorySigma_eval d T)) hC
      (terminalTrueCorrelation_pred A B i hT hA hB j k)

private theorem terminalScaledReturn_agreement {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    ∀ᵐ w ∂fullBiasScoredPathLaw d, ∀ j, fullBiasScoredReturn A B (T+1) w (fullBiasTerminalRows i j) =
      fullBiasTerminalScale T w.1.1.1 j * terminalRankShock i j (fullBiasScoredTakeSample d T w) := by
  have hπ := (fullBiasRankSampleLaw_coupledNoise d T).comp (fullBiasScoredTakeSample_measurePreserving d T)
  filter_upwards [hπ.quasiMeasurePreserving.ae (fullBiasCoupledPathLaw_pairShocks d)] with w hw
  intro j
  change ∀ (n : ℕ) (k : Fin 2), fullBiasCompactShock (w.1.1.2 n) (Sum.inl k) = biasShockPath (n : ℤ) w.1.1.1 k at hw
  have hs (a : Fin 2) : fullBiasCompactShock (w.1.1.2 (T+1)) (Sum.inl a) =
      biasShockPath ((T : ℤ)+1) w.1.1.1 a := by simpa only [Nat.cast_add,Nat.cast_one] using hw (T+1) a
  simp only [fullBiasScoredReturn]
  rw [hA j,hB j,mul_zero,mul_zero,add_zero,add_zero,
    show finSumFinEquiv.symm (fullBiasTerminalRows i j) = biasTerminalThreeIndex i j from finSumFinEquiv.symm_apply_apply _]
  fin_cases j
  · change biasVaryingReturn (↑(T+1 : ℕ)) w.1.1.1 0 =
      Real.sqrt (biasVaryingVariance ((T : ℤ)+1) w.1.1.1 0) * fullBiasCompactShock (w.1.1.2 (T+1)) (Sum.inl 0)
    rw [hs,Nat.cast_add,Nat.cast_one,biasVaryingReturn]
  · change biasVaryingReturn (↑(T+1 : ℕ)) w.1.1.1 1 =
      Real.sqrt (biasVaryingVariance ((T : ℤ)+1) w.1.1.1 1) * fullBiasCompactShock (w.1.1.2 (T+1)) (Sum.inl 1)
    rw [hs,Nat.cast_add,Nat.cast_one,biasVaryingReturn]
  · change fullBiasCompactShock (w.1.1.2 (T+1)) (Sum.inr i) = 1*fullBiasCompactShock (w.1.1.2 (T+1)) (Sum.inr i)
    exact (one_mul _).symm

set_option maxHeartbeats 1100000 in
/-- Actual equation (3.15) population target on a pair and an unfactored
auxiliary asset. Both factors may load on every other part of the panel.
The forecast date is exactly the first date following the fitted sample. -/
theorem fullBiasRankReturnConditionalCovariance_terminal_three {d T : ℕ} (A B : Fin (2+d) → ℝ)
    (i : Fin d) (hT : 0 < T) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0)
    (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    let rows := fullBiasTerminalRows i
    (fun w : FullBiasRankSample d T => (fullBiasRankReturnConditionalCovariance (T := T) A B T w).submatrix rows rows)
      =ᵐ[fullBiasRankSampleLaw d T] fun w =>
        Matrix.diagonal (fullBiasTerminalScale T w.1.1.1) * fullBiasTerminalTrueCorrelation i (w.1.1.2 T) *
          Matrix.diagonal (fullBiasTerminalScale T w.1.1.1) := by
  intro rows
  let Ω := FullBiasRankSample d T
  let μ := fullBiasRankSampleLaw d T
  let P := fullBiasScoredPathLaw d
  let π := fullBiasScoredTakeSample d T
  let z := terminalRankShock (T := T) i
  let v (j : Fin 3) (w : Ω) := fullBiasTerminalScale T w.1.1.1 j
  let r (j : Fin 3) := v j*z j
  let C (j k : Fin 3) (w : Ω) := fullBiasTerminalTrueCorrelation i (w.1.1.2 T) j k
  let Y (j : Fin 3) (w : FullBiasScoredPath d) := fullBiasScoredReturn A B (T+1) w (rows j)
  have hπ := fullBiasScoredTakeSample_measurePreserving d T
  have hm : (fullBiasRankObservedPast (T := T) A B T) ≤ (inferInstance : MeasurableSpace Ω) := fullBiasRankObservedPast_le_ambient _ _ _
  have hvM (j : Fin 3) : Measurable[(fullBiasRankObservedPast (T := T) A B T)] (v j) := terminalScale_pred A B i hB j
  have hzM (j : Fin 3) : Measurable (z j) := (fullBiasCompactShock_continuous _).measurable.comp
    ((measurable_pi_apply (T+1)).comp (fullBiasRankSampleLaw_path d T).measurable)
  have hrM (j : Fin 3) : Measurable (r j) := ((hvM j).mono hm le_rfl).mul (hzM j)
  have hrB (j : Fin 3) (w : Ω) : |r j w| ≤ fullBiasShockRadius := by
    have hh := fullBiasTerminalScale_bounds T w.1.1.1 j
    change |v j w*z j w| ≤ _
    rw [abs_mul,abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/2).trans hh.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans (fullBiasCompactShock_abs_le _ _)
  have hZI (j : Fin 3) : Integrable (z j) μ := Integrable.of_bound (hzM j).aestronglyMeasurable fullBiasShockRadius
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact fullBiasCompactShock_abs_le (w.1.1.2 (T+1)) (biasTerminalThreeIndex i j))
  have hRI (j : Fin 3) : Integrable (r j) μ := Integrable.of_bound (hrM j).aestronglyMeasurable _
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hrB j w)
  have hPairI (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
      (ha' : ∀ w, |a w| ≤ fullBiasShockRadius) (hb' : ∀ w, |b w| ≤ fullBiasShockRadius) :
      Integrable (a*b) μ := Integrable.of_bound (ha.mul hb).aestronglyMeasurable _
        (Eventually.of_forall fun w => by
          rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
          exact mul_le_mul (ha' w) (hb' w) (abs_nonneg _) fullBiasShockRadius_nonneg)
  obtain ⟨hZ,hZZ⟩ := fullBiasRankObservedPast_terminal_shock_moments A B i hT hA hB
  have hY (j : Fin 3) : Y j =ᵐ[P] r j ∘ π :=
    (terminalScaledReturn_agreement (T := T) A B i hA hB).mono fun w hw => hw j
  have hFirst (j : Fin 3) : P[Y j | (fullBiasRankObservedPast (T := T) A B T).comap π] =ᵐ[P] 0 := by
    have hR : μ[r j | (fullBiasRankObservedPast (T := T) A B T)] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left (hvM j).stronglyMeasurable (hRI j) (hZI j)).trans ?_
      filter_upwards [hZ j] with w hw
      change v j w*μ[z j | (fullBiasRankObservedPast (T := T) A B T)] w = 0
      rw [show μ[z j | (fullBiasRankObservedPast (T := T) A B T)] w = 0 from hw,mul_zero]
    exact (condExp_congr_ae (hY j)).trans ((condExp_comp_comap hπ hm (hRI j)).trans
      (hπ.quasiMeasurePreserving.ae_eq_comp hR))
  have hSecond (j k : Fin 3) : P[Y j*Y k | (fullBiasRankObservedPast (T := T) A B T).comap π] =ᵐ[P]
      fun w => (v j (π w)*v k (π w))*C j k (π w) := by
    have hrI := hPairI _ _ (hrM j) (hrM k) (hrB j) (hrB k)
    have hzI := hPairI _ _ (hzM j) (hzM k) (fun w => fullBiasCompactShock_abs_le _ _)
      (fun w => fullBiasCompactShock_abs_le _ _)
    have heq : r j*r k = (v j*v k)*(z j*z k) := by
      funext w
      simp only [r,Pi.mul_apply]
      ring
    have hRank : μ[r j*r k | (fullBiasRankObservedPast (T := T) A B T)] =ᵐ[μ] fun w => (v j w*v k w)*C j k w := by
      rw [heq] at hrI ⊢
      refine (condExp_mul_of_stronglyMeasurable_left ((hvM j).mul (hvM k)).stronglyMeasurable hrI hzI).trans ?_
      filter_upwards [hZZ j k] with w hw
      change (v j w*v k w)*μ[z j*z k | (fullBiasRankObservedPast (T := T) A B T)] w = _
      rw [show μ[z j*z k | (fullBiasRankObservedPast (T := T) A B T)] w = C j k w from hw]
    exact (condExp_congr_ae ((hY j).mul (hY k))).trans ((condExp_comp_comap hπ hm hrI).trans
      (hπ.quasiMeasurePreserving.ae_eq_comp hRank))
  let V := fullBiasRankReturnConditionalCovariance (T := T) A B T
  have hV : Measurable V := (fullBiasScoredConditionalCovariance_factors (T := T) A B T).choose_spec.1.mono hm le_rfl
  have hOnScore (j k : Fin 3) : ∀ᵐ w ∂P, V (π w) (rows j) (rows k) = (v j (π w)*v k (π w))*C j k (π w) := by
    filter_upwards [hFirst j,hFirst k,hSecond j k] with w hj hk hjk
    change (fullBiasRankReturnConditionalCovariance (T := T) A B T ∘ π) w (rows j) (rows k) = _
    rw [← fullBiasRankReturnConditionalCovariance_pullback]
    change P[Y j*Y k | (fullBiasRankObservedPast (T := T) A B T).comap π] w - P[Y j | (fullBiasRankObservedPast (T := T) A B T).comap π] w * P[Y k | (fullBiasRankObservedPast (T := T) A B T).comap π] w = _
    rw [hj,hk,hjk]
    simp
  have hEntries (j k : Fin 3) : ∀ᵐ w ∂μ, V w (rows j) (rows k) = (v j w*v k w)*C j k w := by
    have hC := (fullBiasTerminalTrueCorrelation_state_measurable i j k).comp
      ((measurable_pi_apply T).comp (fullBiasRankSampleLaw_path d T).measurable)
    have hMeas : MeasurableSet {w : Ω | V w (rows j) (rows k) = (v j w*v k w)*C j k w} :=
      measurableSet_eq_fun ((hV.eval (a := rows j)).eval (a := rows k))
      (((hvM j).mono hm le_rfl).mul ((hvM k).mono hm le_rfl) |>.mul hC)
    rw [show μ = P.map π from hπ.map_eq.symm]
    exact (ae_map_iff (μ := P) (p := fun w : Ω => V w (rows j) (rows k) = (v j w*v k w)*C j k w)
      hπ.measurable.aemeasurable hMeas).2 (hOnScore j k)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hEntries j)] with w hw
  ext j k
  rw [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change V w (rows j) (rows k) = (v j w*C j k w)*v k w
  rw [hw]
  ring

end
end PoetFormal.DCC

