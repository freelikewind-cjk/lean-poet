import PoetFormal.DCCTerminalHistory
import PoetFormal.DCCThreeCoordinateTerminal

/-! Fixed-date error for the reference DCC filter on the actual
three-coordinate projection of the model's stationary shock path. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology MeasureTheory

namespace PoetFormal.DCC

noncomputable section

def terminalRows {d : ℕ} (i : Fin d) : Fin 3 → Fin (2+d) :=
  finSumFinEquiv ∘ biasTerminalThreeIndex i

def terminalTarget : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,425/3208,0; 425/3208,1,0; 0,0,1]

theorem terminalTarget_eq_population {d : ℕ} (i : Fin d) :
    (fullBiasPopulationGram d).submatrix (terminalRows i) (terminalRows i) = terminalTarget := by
  ext j k
  simp only [terminalRows,Matrix.submatrix_apply,Function.comp_apply,fullBiasPopulationGram_apply_sum]
  fin_cases j <;> fin_cases k <;>
    norm_num [terminalTarget,biasTerminalThreeIndex,biasDccTarget]

/-- The reference filter uses the population second-moment target,
the true standardized shocks, and identity initialization. -/
def fullBiasTerminalReferenceInputs {d : ℕ} (i : Fin d)
    (w : ℕ → FullBiasCompactState d) (a b : ℝ) : DCCInputs 3 where
  a := a
  b := b
  target := terminalTarget
  shock := fun t j => fullBiasCompactShock (w (t+1)) (biasTerminalThreeIndex i j)
  initial := 1

def fullBiasTerminalTrueCorrelation {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  conditionalCovariance (fun _ => 1)
    ((fullBiasRawState x.1 (fun j => (x.2 j : ℝ))).submatrix
      (biasTerminalThreeIndex i) (biasTerminalThreeIndex i))

/-- The comparator is the true conditional covariance of the three
standardized shocks given the entire observed standardized-shock history. -/
theorem fullBiasTerminalTrueCorrelation_condCovariance {d : ℕ} (i : Fin d) (T : ℕ) :
    let μ := fullBiasPathLaw d
    let m := fullBiasShockHistorySigma d T
    let z (j : Fin 3) (w : ℕ → FullBiasCompactState d) :=
      fullBiasCompactShock (w (T+1)) (biasTerminalThreeIndex i j)
    (fun w => Matrix.of fun j k => μ[fun x => z j x*z k x | m] w - μ[z j | m] w*μ[z k | m] w)
      =ᵐ[μ] fun w => fullBiasTerminalTrueCorrelation i (w T) := by
  intro μ m z
  have hMean (j : Fin 3) := fullBiasPathLaw_condExp_observed_shock (n := T) (biasTerminalThreeIndex i j)
  have hCov (j k : Fin 3) := fullBiasPathLaw_condExp_observed_shock_mul (n := T)
    (biasTerminalThreeIndex i j) (biasTerminalThreeIndex i k)
  filter_upwards [ae_all_iff.mpr hMean,ae_all_iff.mpr fun j => ae_all_iff.mpr (hCov j)] with w hM hS
  ext j k
  change μ[fun x => z j x*z k x | m] w - μ[z j | m] w*μ[z k | m] w = _
  rw [show μ[z j | m] w = 0 from hM j,zero_mul,sub_zero]
  calc
    _ = _ := hS j k
    _ = _ := by
      let Q := fullBiasRawState (w T).1 (fun j => ((w T).2 j : ℝ))
      let ix := biasTerminalThreeIndex i
      change Q (ix j) (ix k) / (Real.sqrt (Q (ix j) (ix j))*Real.sqrt (Q (ix k) (ix k))) =
        conditionalCovariance (fun _ => 1) (Q.submatrix ix ix) j k
      simp only [conditionalCovariance,
        diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.submatrix_apply,div_eq_mul_inv,mul_inv]
      ring

private theorem terminalCenteredShock_eq {d : ℕ} (i : Fin d)
    (w : ℕ → FullBiasCompactState d) (a b : ℝ) (t : ℕ) :
    Matrix.vecMulVec ((fullBiasTerminalReferenceInputs i w a b).shock t)
      ((fullBiasTerminalReferenceInputs i w a b).shock t) -
      (fullBiasTerminalReferenceInputs i w a b).target =
    fullBiasTerminalCenteredShock (terminalRows i) (w (t+1)) := by
  unfold fullBiasTerminalCenteredShock fullBiasTerminalReferenceInputs terminalRows
  rw [← terminalTarget_eq_population i]
  simp only [terminalRows,Function.comp_apply,Equiv.symm_apply_apply]

private theorem terminalReference_shock_eq {d : ℕ} (i : Fin d) (w : ℕ → FullBiasCompactState d)
    (a b : ℝ) (t : ℕ) (h : (w (t+1)).1 = (true,true,false)) :
    (fullBiasTerminalReferenceInputs i w a b).shock t = ![1/5,7/5,((w (t+1)).2 i : ℝ)] := by
  funext j
  fin_cases j <;> norm_num [fullBiasTerminalReferenceInputs,biasTerminalThreeIndex,
    fullBiasCompactShock,h,biasInnovation,biasAmplitude,biasSign]

theorem matrixThree_opNorm_le (A : Matrix (Fin 3) (Fin 3) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C) : ‖A‖ ≤ 3*C := by
  apply matrix_opNorm_le_of_row_col_bounds A (by positivity)
  · intro i
    exact (Finset.sum_le_sum (fun j _ => h i j)).trans_eq (by simp [nsmul_eq_mul])
  · intro j
    exact (Finset.sum_le_sum (fun i _ => h i j)).trans_eq (by simp [nsmul_eq_mul])

theorem terminalOuter_three_diff (x y : Fin 3 → ℝ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hx : ∀ i, |x i| ≤ C) (hy : ∀ i, |y i| ≤ C)
    (hd : ∀ i, |x i-y i| ≤ ε) :
    ‖Matrix.vecMulVec x x - Matrix.vecMulVec y y‖ ≤ 6*C*ε := by
  refine (matrixThree_opNorm_le _ (by positivity : 0 ≤ 2*C*ε) ?_).trans_eq (by ring)
  intro i j
  rw [Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,
    show x i*x j-y i*y j = (x i-y i)*x j+y i*(x j-y j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (hd i) (hx j) (abs_nonneg _) hε,
    mul_le_mul (hy i) (hd j) (abs_nonneg _) hC]

private theorem terminalRadius_ge_two : (2 : ℝ) ≤ fullBiasShockRadius :=
  le_add_of_nonneg_left fullBiasStateRadius_nonneg

private theorem terminalVector_abs_le {x : ℝ} (hx : |x| ≤ fullBiasStateRadius) (j : Fin 3) :
    |(![1/5,7/5,x] : Fin 3 → ℝ) j| ≤ fullBiasShockRadius := by
  fin_cases j
  · norm_num
    linarith only [terminalRadius_ge_two]
  · norm_num
    linarith only [terminalRadius_ge_two]
  · exact hx.trans (le_add_of_nonneg_right (by norm_num))

private theorem terminalReference_eq_mixture (w x init : ℝ) :
    biasTerminalThreeRawWithInit w (425/3208) x init =
      (1-w) • terminalTarget + w • Matrix.vecMulVec (![1/5,7/5,x] : Fin 3 → ℝ) ![1/5,7/5,x] +
        init • ((1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget) := by
  have hc : (1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget = !![0,-(425/3208),0; -(425/3208),0,0; 0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [terminalTarget,Matrix.sub_apply,Matrix.one_apply]
  rw [hc]
  rfl

private theorem terminalReference_norm_le (w x init : ℝ)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hi : init ∈ Set.Icc (0 : ℝ) 1)
    (hx : |x| ≤ fullBiasStateRadius) :
    ‖biasTerminalThreeRawWithInit w (425/3208) x init‖ ≤ 3*(fullBiasShockRadius^2+2) := by
  let R := fullBiasShockRadius
  let z : Fin 3 → ℝ := ![1/5,7/5,x]
  have hS : ‖terminalTarget‖ ≤ 3 := by
    refine (matrixThree_opNorm_le _ (by norm_num : (0 : ℝ) ≤ 1) ?_).trans_eq (by norm_num)
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [terminalTarget]
  have hI : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget‖ ≤ 3 := by
    refine (matrixThree_opNorm_le _ (by norm_num : (0 : ℝ) ≤ 1) ?_).trans_eq (by norm_num)
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [terminalTarget,Matrix.sub_apply,Matrix.one_apply]
  have hP : ‖Matrix.vecMulVec z z‖ ≤ 3*R^2 := by
    apply matrixThree_opNorm_le _ (sq_nonneg R)
    intro i j
    rw [Matrix.vecMulVec_apply,abs_mul,pow_two]
    exact mul_le_mul (terminalVector_abs_le hx i) (terminalVector_abs_le hx j)
      (abs_nonneg _) (by linarith only [terminalRadius_ge_two])
  rw [terminalReference_eq_mixture]
  change ‖(1-w) • terminalTarget + w • Matrix.vecMulVec z z + init • (1-terminalTarget)‖ ≤ _
  let A : Matrix (Fin 3) (Fin 3) ℝ := (1-w) • terminalTarget
  let V := w • Matrix.vecMulVec z z
  let D : Matrix (Fin 3) (Fin 3) ℝ := init • (1-terminalTarget)
  have h := (norm_add_le (A+V) D).trans (add_le_add (norm_add_le A V) le_rfl)
  simp only [A,V,D,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw.2),
    abs_of_nonneg hw.1,abs_of_nonneg hi.1] at h
  have hA : (1-w)*‖terminalTarget‖ ≤ 3 :=
    (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hw.2)).trans (by linarith only [hw.1])
  have hV : w*‖Matrix.vecMulVec z z‖ ≤ 3*R^2 :=
    (mul_le_mul_of_nonneg_left hP hw.1).trans (mul_le_of_le_one_left (by positivity) hw.2)
  have hD : init*‖(1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget‖ ≤ 3 :=
    (mul_le_mul_of_nonneg_left hI hi.1).trans (by linarith only [hi.2])
  exact h.trans ((add_le_add (add_le_add hA hV) hD).trans_eq (by unfold R; ring))

private theorem terminalReference_diagonal_floor (w x init : ℝ)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hx : 1/4 ≤ |x|) (i : Fin 3) :
    (1/25 : ℝ) ≤ biasTerminalThreeRawWithInit w (425/3208) x init i i := by
  have hq {z : ℝ} (hz : 1/25 ≤ z^2) : (1/25 : ℝ) ≤ 1-w+w*z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hz hw.1,hw.2]
  have hX : (1/25 : ℝ) ≤ x^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hx 2
    rw [sq_abs] at hh
    linarith
  fin_cases i
  · change (1/25 : ℝ) ≤ (1-w)*1+w*((1/5)*(1/5))+init*0
    simpa only [mul_one,mul_zero,add_zero,pow_two] using hq (z := 1/5) (by norm_num)
  · change (1/25 : ℝ) ≤ (1-w)*1+w*((7/5)*(7/5))+init*0
    simpa only [mul_one,mul_zero,add_zero,pow_two] using hq (z := 7/5) (by norm_num)
  · change (1/25 : ℝ) ≤ (1-w)*1+w*(x*x)+init*0
    simpa only [mul_one,mul_zero,add_zero,pow_two] using hq hX

private theorem terminalUnitVector_norm : ‖(1 : Fin 3 → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 (fun i => by norm_num))
    ?_
  have hh := norm_le_pi_norm (1 : Fin 3 → ℝ) (0 : Fin 3)
  change ‖(1 : ℝ)‖ ≤ ‖(1 : Fin 3 → ℝ)‖ at hh
  simpa using hh

private theorem terminalReference_normalized_error {Q : Matrix (Fin 3) (Fin 3) ℝ} {w x init e : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hi : init ∈ Set.Icc (0 : ℝ) 1)
    (hx₀ : 1/4 ≤ |x|) (hx₁ : |x| ≤ fullBiasStateRadius)
    (he : e ≤ 1/100) (hRaw : ‖Q-biasTerminalThreeRawWithInit w (425/3208) x init‖ ≤ e) :
    ‖conditionalCovariance (fun _ => 1) Q -
      conditionalCovariance (fun _ => 1) (biasTerminalThreeRawWithInit w (425/3208) x init)‖ ≤
      (100+10000*(3*(fullBiasShockRadius^2+2)))*e := by
  let V := biasTerminalThreeRawWithInit w (425/3208) x init
  have he₀ : 0 ≤ e := (norm_nonneg _).trans hRaw
  have hRef i := terminalReference_diagonal_floor w x init hw hx₀ i
  have hFloor (i : Fin 3) : (1/100 : ℝ) ≤ Q i i := by
    have h := (matrix_entry_abs_le_operator_norm (Q-V) i i).trans hRaw
    rw [Matrix.sub_apply] at h
    have hR := hRef i
    change (1/25 : ℝ) ≤ V i i at hR
    linarith only [hR,(abs_le.mp h).1,he]
  have h := conditionalCovariance_error_le (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) Q V
    (by norm_num : (0 : ℝ) < 1/100) hFloor (fun i => (by norm_num : (1/100 : ℝ) ≤ 1/25).trans (hRef i)) hRaw
  have hs : Real.sqrt (1/100 : ℝ) = 1/10 := by
    rw [show (1/100 : ℝ) = (1/10)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  simp only [terminalUnitVector_norm,sub_self,norm_zero,zero_div,zero_add,one_mul] at h
  refine h.trans ?_
  have hN := terminalReference_norm_le w x init hw hi hx₁
  change ‖V‖ ≤ _ at hN
  norm_num at h ⊢
  nlinarith only [mul_le_mul_of_nonneg_right hN he₀]

set_option maxHeartbeats 1200000 in
/-- At the single date T+1 the three-coordinate reference filter has a
nonvanishing correlation error on the actual stationary model, uniformly
over every legal pair, including pairs selected after observing the sample. -/
theorem fullBiasTerminalReference_fixed_date_event :
    ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ T : ℕ in atTop, ∀ (d : ℕ) (i : Fin d),
      ∃ G : Set (ℕ → FullBiasCompactState d), MeasurableSet G ∧ p ≤ (fullBiasPathLaw d).real G ∧
        ∀ w ∈ G, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → b < 1 →
          let Q := rawState (fullBiasTerminalReferenceInputs i w a b) T
          (η ≤ ‖conditionalCovariance (fun _ => 1) Q - fullBiasTerminalTrueCorrelation i (w T)‖) ∧
          (∀ j : Fin 3, (1/100 : ℝ) ≤ Q j j) ∧
          ‖Q‖ ≤ 3*(fullBiasShockRadius^2+2)+1 := by
  let R := fullBiasShockRadius
  let M := 3*(R^2+1)
  let C := 100+10000*(3*(R^2+2))
  have hR : 0 < R := by linarith only [terminalRadius_ge_two]
  have hM : 0 ≤ M := by unfold M; positivity
  have hC : 0 < C := by unfold C; positivity
  have hR₂ : (1/4 : ℝ) ≤ fullBiasStateRadius := by
    unfold fullBiasStateRadius
    exact (by norm_num : (1/4 : ℝ) ≤ 1).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨η,hη,hSeparated⟩ := biasTerminalThreeCoordinate_initialized_late_risk
    (by norm_num : (0 : ℝ) < 1/4) hR₂
  let ε := min (1/100 : ℝ) (η/(2*C))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε₁ : ε ≤ 1/100 := min_le_left _ _
  have hεC : C*ε ≤ η/2 := by
    have h := (le_div_iff₀ (show 0 < 2*C by positivity)).1 (min_le_right (1/100 : ℝ) (η/(2*C)))
    change ε*(2*C) ≤ η at h
    nlinarith only [h]
  let δ := min (1/4 : ℝ) (ε/(48*R))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1/4 := min_le_left _ _
  have hδR : 6*R*(2*δ) ≤ ε/4 := by
    have h := (le_div_iff₀ (show 0 < 48*R by positivity)).1 (min_le_right (1/4 : ℝ) (ε/(48*R)))
    change δ*(48*R) ≤ ε at h
    nlinarith only [h]
  obtain ⟨B,hB,hOldState⟩ := fullBiasTerminalOldState_uniform 3 (show 0 < ε/4 by positivity)
    (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨xStar,hStar,_,hStable⟩ := fullBiasPathLaw_stable_auxiliary_run
  obtain ⟨burn,hBurn⟩ := hStable δ hδ
  have hDecay : Tendsto (fun L : ℕ => B^L*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hB.1 hB.2).mul_const M
  have hAge := tendsto_const_div_atTop_nhds_zero_nat (M*(burn : ℝ))
  obtain ⟨L,⟨hL,hDecayL⟩,hAgeL⟩ := (((eventually_gt_atTop (0 : ℕ)).and
    (hDecay.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).and
    (hAge.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  let p := (1/16 : ℝ)*(1/32 : ℝ)^(burn+(L-1))
  refine ⟨η/2,half_pos hη,p,by unfold p; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (burn+L), hSeparated L] with T hT hGap
  intro d i
  let n := T-burn-L
  let s := n+burn
  have hEnd : s+L = T := by dsimp [s,n]; omega
  have hAge' : M*(burn : ℝ)/((L : ℝ)+1) ≤ ε/4 := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ M*(burn : ℝ)) (Nat.cast_pos.mpr hL)
      (by linarith)).trans ?_
    exact hAgeL.le
  obtain ⟨A,hA,hMass,hOldStateBounds⟩ := hOldState d (terminalRows i) n
  let J := {w : ℕ → FullBiasCompactState d | ∀ j ≤ L-1,
    (w (n+1+burn+j)).1 = (true,true,false) ∧ |(w (n+1+burn+j)).2 i - xStar| ≤ δ}
  have hJ : MeasurableSet J := by
    have he : J = ⋂ j : ℕ, {w | j ≤ L-1 →
        (w (n+1+burn+j)).1 = (true,true,false) ∧ |(w (n+1+burn+j)).2 i - xStar| ≤ δ} := by
      ext w
      simp [J]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ≤ L-1
    · have hEval : Measurable (fun w : ℕ → FullBiasCompactState d => w (n+1+burn+j)) :=
        measurable_pi_apply _
      have hAux : Measurable (fun w : ℕ → FullBiasCompactState d => ((w (n+1+burn+j)).2 i : ℝ)) :=
        measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_snd.comp hEval))
      have hAbs : Measurable (fun w : ℕ → FullBiasCompactState d =>
          |(w (n+1+burn+j)).2 i - xStar|) :=
        continuous_abs.measurable.comp (hAux.sub measurable_const)
      have hSeed : Measurable (fun w : ℕ → FullBiasCompactState d => (w (n+1+burn+j)).1) :=
        measurable_fst.comp hEval
      simp only [hj,true_implies]
      exact (measurableSet_eq_fun hSeed measurable_const).inter (measurableSet_le hAbs measurable_const)
    · simp [hj]
  have hProd := ENNReal.toReal_mono (measure_ne_top (fullBiasPathLaw d) (A ∩ J))
    (hBurn (L-1) d i n A hA)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/8),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/32),← measureReal_def] at hProd
  have hJoint : p ≤ (fullBiasPathLaw d).real (A ∩ J) := by
    calc
      p = ((1/8 : ℝ)*(1/32 : ℝ)^(burn+(L-1)))*(1-1/2) := by unfold p; ring
      _ ≤ ((1/8 : ℝ)*(1/32 : ℝ)^(burn+(L-1)))*(fullBiasPathLaw d).real A :=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _ ≤ _ := hProd
  refine ⟨A ∩ J,(fullBiasHistorySigma_le d n A hA).inter hJ,hJoint,?_⟩
  intro w hw
  have hOld := hOldStateBounds w hw.1
  have hRun := hw.2
  intro a b ha hb hab hb₁
  let fit := fullBiasTerminalReferenceInputs i w a b
  let x : ℝ := (w T).2 i
  let z : Fin 3 → ℝ := ![1/5,7/5,x]
  let u := a/(1-b)*(1-b^L)
  let D (j : ℕ) := rawState fit j-(terminalTarget+b^j • ((1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget))
  have hTerminal := hRun (L-1) le_rfl
  have htEq : n+1+burn+(L-1) = T := by dsimp [s] at hEnd; omega
  rw [htEq] at hTerminal
  have hx₀ : (1/4 : ℝ) ≤ |x| := by
    have hx := (abs_le.mp hTerminal.2).1
    have hx' : (1/4 : ℝ) ≤ x := by unfold x; linarith only [hx,hStar,hδ₁]
    exact hx'.trans (le_abs_self x)
  have hx₁ : |x| ≤ fullBiasStateRadius := abs_le.mpr ((w T).2 i).property
  have hCenter (t : ℕ) : ‖Matrix.vecMulVec (fit.shock t) (fit.shock t)-fit.target‖ ≤ M := by
    rw [terminalCenteredShock_eq]
    exact fullBiasTerminalCenteredShock_norm_le (terminalRows i) (w (t+1))
  have hMem : b^L*‖D s‖ ≤ ε/2 := by
    rcases le_or_gt B b with hHigh | hLow
    · have hD : ‖D n‖ ≤ ε/4 := by
        apply hOld fit ha hHigh hab (terminalTarget_eq_population i).symm
        intro t ht j
        simp only [fit,fullBiasTerminalReferenceInputs,terminalRows,Function.comp_apply,Equiv.symm_apply_apply]
      have hCarry := rawState_centered_carry_le fit n burn ha hb hab hM
        (fun j _ => hCenter (n+j))
      change ‖D s‖ ≤ b^burn*‖D n‖+a*M*(burn : ℝ) at hCarry
      have hbL : b^L ≤ 1 := pow_le_one₀ hb hb₁.le
      have hbBurn : b^burn ≤ 1 := pow_le_one₀ hb hb₁.le
      have hA := terminalRun_weight_mul_initialization_le ha hb hab hb₁ 1 L
      rw [pow_one,div_mul_cancel₀ _ (sub_ne_zero.mpr hb₁.ne')] at hA
      norm_num at hA
      calc
        _ ≤ b^L*(b^burn*‖D n‖+a*M*(burn : ℝ)) :=
          mul_le_mul_of_nonneg_left hCarry (pow_nonneg hb _)
        _ = b^L*(b^burn*‖D n‖)+(a*b^L)*(M*(burn : ℝ)) := by ring
        _ ≤ ε/4 + M*(burn : ℝ)/((L : ℝ)+1) := by
          refine add_le_add ?_ ?_
          · exact (mul_le_of_le_one_left (by positivity) hbL).trans
              ((mul_le_of_le_one_left (norm_nonneg _) hbBurn).trans hD)
          · simpa only [div_eq_mul_inv,one_mul,mul_comm] using
              mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ M*(burn : ℝ))
        _ ≤ _ := by linarith only [hAge']
    · have hD : ‖D s‖ ≤ M := rawState_centered_norm_le fit s ha hb hab hM (fun t _ => hCenter t)
      exact ((mul_le_mul (pow_le_pow_left₀ hb hLow.le L) hD (norm_nonneg _) (pow_nonneg hB.1 L)).trans
        hDecayL.le).trans (by linarith)
  have hRunError (j : ℕ) (hj : j < L) :
      ‖Matrix.vecMulVec (fit.shock (s+j)) (fit.shock (s+j))-Matrix.vecMulVec z z‖ ≤ ε/4 := by
    have hJ := hRun j (by omega)
    rw [show n+1+burn+j = s+j+1 by dsimp [s]; omega] at hJ
    rw [terminalReference_shock_eq i w a b (s+j) hJ.1]
    have hJr : |((w (s+j+1)).2 i : ℝ)| ≤ fullBiasStateRadius :=
      abs_le.mpr ((w (s+j+1)).2 i).property
    have hDiff : |((w (s+j+1)).2 i : ℝ)-x| ≤ 2*δ := by
      have h := abs_sub_le ((w (s+j+1)).2 i : ℝ) xStar x
      rw [abs_sub_comm xStar x] at h
      linarith only [h,hJ.2,hTerminal.2]
    refine (terminalOuter_three_diff _ _ hR.le (by positivity : 0 ≤ 2*δ)
      (terminalVector_abs_le hJr) (terminalVector_abs_le hx₁) ?_).trans hδR
    intro j'
    fin_cases j' <;> simp [show 0 ≤ δ from hδ.le,hDiff]
  have hApprox := rawState_run_approx_mixture_initial fit terminalTarget
    (b^s • ((1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget)) z s L ha hb hab hb₁
    (by change ‖terminalTarget-terminalTarget‖ ≤ 0; simp) (show 0 ≤ ε/4 by positivity) hRunError
  have hInit : b^L • (b^s • ((1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget)) =
      b^T • ((1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget) := by
    rw [smul_smul,← pow_add,add_comm L s,hEnd]
  change ‖rawState fit (s+L)-((1-u) • terminalTarget+u • Matrix.vecMulVec z z+
    b^L • (b^s • ((1 : Matrix (Fin 3) (Fin 3) ℝ)-terminalTarget)))‖ ≤
    b^L*‖D s‖+(1-b^L)*(0+ε/4) at hApprox
  rw [hInit,hEnd] at hApprox
  have hRaw : ‖rawState fit T - biasTerminalThreeRawWithInit u (425/3208) x (b^T)‖ ≤ ε := by
    rw [terminalReference_eq_mixture]
    refine hApprox.trans ?_
    have hRunBudget : (1-b^L)*(0+ε/4) ≤ ε/4 := by
      rw [zero_add]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (pow_nonneg hb _))
    linarith only [hMem,hRunBudget,hε.le]
  have hQ₀ : 0 ≤ a/(1-b) := div_nonneg ha (sub_nonneg.mpr hb₁.le)
  have hQ₁ : a/(1-b) ≤ 1 := (div_le_one (sub_pos.mpr hb₁)).2 (by linarith)
  have hW : u ∈ Set.Icc (0 : ℝ) 1 := by
    have hW₀ : 0 ≤ 1-b^L := sub_nonneg.mpr (pow_le_one₀ hb hb₁.le)
    exact ⟨mul_nonneg hQ₀ hW₀,
      (mul_le_mul hQ₁ (sub_le_self _ (pow_nonneg hb _)) hW₀ (by norm_num)).trans_eq (by norm_num)⟩
  have hI : b^T ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hb _,pow_le_one₀ hb hb₁.le⟩
  have hCorr := (terminalReference_normalized_error hW hI hx₀ hx₁ hε₁ hRaw).trans hεC
  have hSep := hGap a b ha hb hab hb₁ x hx₀ hx₁
  have hTrue : fullBiasTerminalTrueCorrelation i (w T) =
      conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x) := by
    unfold fullBiasTerminalTrueCorrelation
    rw [hTerminal.1,biasTerminalThreeTrueRaw_submatrix]
  have hQfloor (j : Fin 3) : (1/100 : ℝ) ≤ rawState fit T j j := by
    have hh := (matrix_entry_abs_le_operator_norm
      (rawState fit T-biasTerminalThreeRawWithInit u (425/3208) x (b^T)) j j).trans hRaw
    rw [Matrix.sub_apply] at hh
    linarith only [terminalReference_diagonal_floor u x (b^T) hW hx₀ j,(abs_le.mp hh).1,hε₁]
  have hQnorm : ‖rawState fit T‖ ≤ 3*(fullBiasShockRadius^2+2)+1 := by
    let V := biasTerminalThreeRawWithInit u (425/3208) x (b^T)
    rw [← sub_add_cancel (rawState fit T) V]
    have hN := (norm_add_le (rawState fit T-V) V).trans
      (add_le_add hRaw (terminalReference_norm_le u x (b^T) hW hI hx₁))
    linarith only [hN,hε₁]
  refine ⟨?_,hQfloor,hQnorm⟩
  rw [hTrue]
  have hTri := norm_sub_le_norm_sub_add_norm_sub (conditionalCovariance (fun _ => 1)
    (biasTerminalThreeRawWithInit u (425/3208) x (b^T)))
    (conditionalCovariance (fun _ => 1) (rawState fit T))
    (conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x))
  rw [norm_sub_rev] at hCorr
  linarith only [hCorr,hSep,hTri]

theorem fullBiasTerminalReference_fixed_date_risk :
    ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ T : ℕ in atTop, ∀ (d : ℕ) (i : Fin d),
      p ≤ (fullBiasPathLaw d).real {w | ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → b < 1 →
        η ≤ ‖conditionalCovariance (fun _ => 1) (rawState (fullBiasTerminalReferenceInputs i w a b) T) -
          fullBiasTerminalTrueCorrelation i (w T)‖} := by
  obtain ⟨η,hη,p,hp,hRisk⟩ := fullBiasTerminalReference_fixed_date_event
  refine ⟨η,hη,p,hp,?_⟩
  filter_upwards [hRisk] with T hT
  intro d i
  obtain ⟨G,_,hMass,hBound⟩ := hT d i
  exact hMass.trans (measureReal_mono
    (fun w hw a b ha hb hab hb₁ => (hBound w hw a b ha hb hab hb₁).1) (measure_ne_top _ _))

set_option maxHeartbeats 800000 in
/-- Transfer the fixed-date obstruction to estimated raw states on
arbitrary enlargements of the sample, given same-coefficient raw-state
consistency relative to the reference filter. -/
theorem fullBiasTerminalFittedCorrelation_fixed_date_risk_under_map
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (d : ℕ → ℕ) (i : ∀ T, Fin (d T))
    (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
    (path : ∀ T, Ω T → ℕ → FullBiasCompactState (d T))
    (hLaw : ∀ T, MeasurePreserving (path T) (μ T) (fullBiasPathLaw (d T)))
    (a b : ∀ T, Ω T → ℝ) (hAB : ∀ T w, 0 ≤ a T w ∧ 0 ≤ b T w ∧ a T w+b T w ≤ 1 ∧ b T w < 1)
    (Qhat : ∀ T, Ω T → Matrix (Fin 3) (Fin 3) ℝ)
    (hErr : ∀ ε > (0 : ℝ), Tendsto (fun T => (μ T).real {w | ε ≤
      ‖Qhat T w-rawState (fullBiasTerminalReferenceInputs (i T) (path T w) (a T w) (b T w)) T‖})
        atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ T : ℕ in atTop, p ≤ (μ T).real {w |
      η ≤ ‖conditionalCovariance (fun _ => 1) (Qhat T w) -
        fullBiasTerminalTrueCorrelation (i T) (path T w T)‖} := by
  obtain ⟨η,hη,p,hp,hEvent⟩ := fullBiasTerminalReference_fixed_date_event
  let D := 3*(fullBiasShockRadius^2+2)+1
  let C := 400+160000*D
  have hC : 0 < C := by unfold C D; positivity
  let ε := min (1/400 : ℝ) (η/(2*C))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε₀ : ε ≤ 1/400 := min_le_left _ _
  have hBudget : C*ε ≤ η/2 := by
    have h := (le_div_iff₀ (show 0 < 2*C by positivity)).1 (min_le_right (1/400 : ℝ) (η/(2*C)))
    change ε*(2*C) ≤ η at h
    nlinarith only [h]
  refine ⟨η/2,half_pos hη,p/2,half_pos hp,?_⟩
  filter_upwards [hEvent,(hErr ε hε).eventually (gt_mem_nhds (half_pos hp))] with T hG hTail
  obtain ⟨G,hGm,hMass,hG⟩ := hG (d T) (i T)
  let Ref (w : Ω T) := rawState
    (fullBiasTerminalReferenceInputs (i T) (path T w) (a T w) (b T w)) T
  let bad := {w : Ω T | ε ≤ ‖Qhat T w-Ref w‖}
  let E := {w : Ω T | η/2 ≤ ‖conditionalCovariance (fun _ => 1) (Qhat T w) -
    fullBiasTerminalTrueCorrelation (i T) (path T w T)‖}
  have hMass' : p ≤ (μ T).real ((path T) ⁻¹' G) := by
    rw [(hLaw T).measureReal_preimage hGm.nullMeasurableSet]
    exact hMass
  have hSub : (path T) ⁻¹' G ⊆ E ∪ bad := by
    intro w hw
    by_cases hB : w ∈ bad
    · exact Or.inr hB
    refine Or.inl ?_
    obtain ⟨ha,hb,hab,hb₁⟩ := hAB T w
    obtain ⟨hRef,hFloor,hNorm⟩ := hG (path T w) hw (a T w) (b T w) ha hb hab hb₁
    have hRaw : ‖Qhat T w-Ref w‖ ≤ ε := le_of_lt (lt_of_not_ge hB)
    have hFitFloor (j : Fin 3) : (1/400 : ℝ) ≤ Qhat T w j j := by
      have hh := (matrix_entry_abs_le_operator_norm (Qhat T w-Ref w) j j).trans hRaw
      rw [Matrix.sub_apply] at hh
      have hj : (1/100 : ℝ) ≤ Ref w j j := hFloor j
      linarith only [hj,(abs_le.mp hh).1,hε₀]
    have h := conditionalCovariance_error_le (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)
      (Qhat T w) (Ref w) (by norm_num : (0 : ℝ) < 1/400) hFitFloor
      (fun j => (by norm_num : (1/400 : ℝ) ≤ 1/100).trans (hFloor j)) hRaw
    have hs : Real.sqrt (1/400 : ℝ) = 1/20 := by
      rw [show (1/400 : ℝ) = (1/20)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [hs] at h
    simp only [terminalUnitVector_norm,sub_self,norm_zero,zero_div,zero_add,one_mul] at h
    have hN : ‖Ref w‖ ≤ D := hNorm
    have hPert : ‖conditionalCovariance (fun _ => 1) (Qhat T w)-
        conditionalCovariance (fun _ => 1) (Ref w)‖ ≤ η/2 := by
      refine h.trans (le_trans ?_ hBudget)
      dsimp only [C]
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_right hN hε.le]
    have hTri := norm_sub_le_norm_sub_add_norm_sub (conditionalCovariance (fun _ => 1) (Ref w))
      (conditionalCovariance (fun _ => 1) (Qhat T w))
      (fullBiasTerminalTrueCorrelation (i T) (path T w T))
    change η ≤ ‖conditionalCovariance (fun _ => 1) (Ref w)-
      fullBiasTerminalTrueCorrelation (i T) (path T w T)‖ at hRef
    rw [norm_sub_rev] at hPert
    change η/2 ≤ ‖conditionalCovariance (fun _ => 1) (Qhat T w)-
      fullBiasTerminalTrueCorrelation (i T) (path T w T)‖
    linarith only [hRef,hTri,hPert]
  have hUnion := (measureReal_mono (μ := μ T) hSub (measure_ne_top (μ T) (E ∪ bad))).trans
    (measureReal_union_le E bad)
  change (μ T).real bad < p/2 at hTail
  change p/2 ≤ (μ T).real E
  linarith only [hMass',hTail,hUnion]

end
end PoetFormal.DCC
