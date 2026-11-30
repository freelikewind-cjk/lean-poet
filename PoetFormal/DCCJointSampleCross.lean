import PoetFormal.DCCJointPath
import PoetFormal.MixingSampleMean
import PoetFormal.FrobeniusOperator

/-! Finite-sample control of the off-diagonal standardized residual
moments in the full stationary DCC model. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology BigOperators ProbabilityTheory

namespace PoetFormal.DCC

noncomputable section

private theorem crossTest_mean_zero {d : ℕ} (n : ℕ) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) :
    (∫ x, fullBiasCrossTest i j (x n) ∂fullBiasPathLaw d) = 0 := by
  cases i with
  | inl i => exact fullBiasPathLaw_aux_cross d n i j
  | inr i =>
    change (∫ x, fullBiasCompactShock (x n) (Sum.inr i)*fullBiasCompactShock (x n) (Sum.inr j)
      ∂fullBiasPathLaw d) = 0
    rw [fullBiasPathLaw_aux_second, Matrix.one_apply_ne (fun h => hij (congrArg Sum.inr h))]

private theorem crossTest_memLp {d : ℕ} (n : ℕ) (i : Fin 2 ⊕ Fin d) (j : Fin d) :
    MemLp (fun x => fullBiasCrossTest i j (x n)) 2 (fullBiasPathLaw d) := by
  have he : Measurable (fun x : ℕ → FullBiasCompactState d => x n) := measurable_pi_apply n
  have hb : ∀ᵐ x ∂fullBiasPathLaw d, fullBiasCrossTest i j (x n) ∈
      Set.Icc (-(fullBiasShockRadius^2)) (fullBiasShockRadius^2) :=
    Eventually.of_forall fun x => abs_le.mp (fullBiasCrossTest_abs_le i j (x n))
  exact memLp_of_bounded hb ((fullBiasCrossTest i j).continuous.measurable.comp he).aestronglyMeasurable 2

private def crossCovarianceEnvelope (k : ℤ) : ℝ := fullBiasShockRadius^4*(2/3 : ℝ)^k.natAbs

private theorem crossCovarianceEnvelope_summable : Summable crossCovarianceEnvelope := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num)).mul_left
    (fullBiasShockRadius^4)
  constructor <;> simpa only [crossCovarianceEnvelope, Int.natAbs_neg, Int.natAbs_natCast] using h

/-- A finite variance constant shared by all dimensions and sample sizes. -/
def fullBiasSampleCrossConstant : ℝ := ∑' k : ℤ, crossCovarianceEnvelope k

theorem fullBiasSampleCrossConstant_nonneg : 0 ≤ fullBiasSampleCrossConstant := by
  apply tsum_nonneg
  intro k
  unfold crossCovarianceEnvelope
  positivity

private theorem crossTest_covariance_le {d : ℕ} (a b : ℕ) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) :
    cov[(fun x => fullBiasCrossTest i j (x a)), (fun x => fullBiasCrossTest i j (x b)); fullBiasPathLaw d] ≤
      crossCovarianceEnvelope ((b : ℤ)-(a : ℤ)) := by
  rw [covariance_eq_sub (crossTest_memLp a i j) (crossTest_memLp b i j),
    crossTest_mean_zero a hij, zero_mul, sub_zero]
  apply (le_abs_self _).trans
  by_cases h : a ≤ b
  · have hb : a+(b-a) = b := by omega
    have hb' : ((b : ℤ)-(a : ℤ)).natAbs = b-a := by rw [← Int.ofNat_sub h, Int.natAbs_natCast]
    have hQ := fullBiasPathLaw_cross_lag_bound a (b-a) hij
    rw [hb] at hQ
    simpa only [crossCovarianceEnvelope, hb', Pi.mul_apply] using hQ
  · have h' : b ≤ a := by omega
    have ha : b+(a-b) = a := by omega
    have hZ : (b : ℤ)-(a : ℤ) = -((a : ℤ)-(b : ℤ)) := by ring
    have ha' : ((b : ℤ)-(a : ℤ)).natAbs = a-b := by
      rw [hZ, Int.natAbs_neg, ← Int.ofNat_sub h', Int.natAbs_natCast]
    have hQ := fullBiasPathLaw_cross_lag_bound b (a-b) hij
    rw [ha] at hQ
    simpa only [crossCovarianceEnvelope, ha', Pi.mul_apply, mul_comm] using hQ

def fullBiasSampleCrossMoment {d : ℕ} (T : ℕ) (i : Fin 2 ⊕ Fin d) (j : Fin d)
    (x : ℕ → FullBiasCompactState d) : ℝ :=
  (∑ t : Fin T, fullBiasCrossTest i j (x (t.1+1))) / (T : ℝ)

private theorem fullBiasSampleCrossMoment_centered {d T : ℕ} {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) (x : ℕ → FullBiasCompactState d) :
    centeredAverage (fullBiasPathLaw d) (fun t : Fin T => fun w => fullBiasCrossTest i j (w (t.1+1))) x =
      fullBiasSampleCrossMoment T i j x := by
  simp only [centeredAverage, fullBiasSampleCrossMoment, crossTest_mean_zero _ hij, sub_zero]

private theorem fullBiasSampleCrossMoment_square_integrable {d : ℕ} (T : ℕ) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) :
    Integrable (fun x => (fullBiasSampleCrossMoment T i j x)^2) (fullBiasPathLaw d) := by
  simp_rw [← fullBiasSampleCrossMoment_centered hij]
  exact centeredAverage_square_integrable _ _ (fun t => crossTest_memLp (t.1+1) i j)

/-- Every off-diagonal standardized sample second moment involving an
auxiliary coordinate has a dimension-free mean-square bound. -/
theorem fullBiasSampleCrossMoment_meanSquare {d T : ℕ} (hT : 0 < T) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) :
    (∫ x, (fullBiasSampleCrossMoment T i j x)^2 ∂fullBiasPathLaw d) ≤ fullBiasSampleCrossConstant/(T : ℝ) := by
  simp_rw [← fullBiasSampleCrossMoment_centered hij]
  rw [centeredAverage_square_integral _ _ (fun t => crossTest_memLp (t.1+1) i j)]
  have hS : ∀ t : Fin T, (∑ s : Fin T, crossCovarianceEnvelope ((t.1 : ℤ)-(s.1 : ℤ))) ≤
      fullBiasSampleCrossConstant := by
    intro t
    let f : Fin T ↪ ℤ := ⟨fun s => (t.1 : ℤ)-(s.1 : ℤ), fun s u h => by
      apply Fin.ext
      change (t.1 : ℤ)-(s.1 : ℤ) = (t.1 : ℤ)-(u.1 : ℤ) at h
      omega⟩
    change (∑ s : Fin T, crossCovarianceEnvelope (f s)) ≤ _
    calc
      _ = ∑ z ∈ Finset.univ.map f, crossCovarianceEnvelope z := by simp only [Finset.sum_map]
      _ ≤ _ := crossCovarianceEnvelope_summable.sum_le_tsum _ (fun _ _ => by unfold crossCovarianceEnvelope; positivity)
  have hU : (∑ t : Fin T, ∑ s : Fin T,
      cov[(fun x => fullBiasCrossTest i j (x (s.1+1))), (fun x => fullBiasCrossTest i j (x (t.1+1)));
        fullBiasPathLaw d]) ≤ (T : ℝ)*fullBiasSampleCrossConstant := by
    calc
      _ ≤ ∑ t : Fin T, ∑ s : Fin T, crossCovarianceEnvelope ((t.1 : ℤ)-(s.1 : ℤ)) := by
        apply Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => ?_
        have h := crossTest_covariance_le (s.1+1) (t.1+1) hij
        rwa [show (((t.1+1 : ℕ) : ℤ)-((s.1+1 : ℕ) : ℤ)) = (t.1 : ℤ)-(s.1 : ℤ) by omega] at h
      _ ≤ ∑ _ : Fin T, fullBiasSampleCrossConstant := Finset.sum_le_sum (fun t _ => hS t)
      _ = _ := by simp
  refine (div_le_div_of_nonneg_right hU (sq_nonneg _)).trans_eq ?_
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp [hT']

theorem fullBiasSampleCrossMoment_tail {d T : ℕ} (hT : 0 < T) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) {ε : ℝ} (hε : 0 < ε) :
    (fullBiasPathLaw d).real {x | ε ≤ |fullBiasSampleCrossMoment T i j x|} ≤
      fullBiasSampleCrossConstant/(T : ℝ)/ε^2 := by
  let f (x : ℕ → FullBiasCompactState d) := fullBiasSampleCrossMoment T i j x
  have hS : {x | ε ≤ |f x|} ⊆ {x | ε^2 ≤ (f x)^2} := by
    intro x hx
    change ε ≤ |f x| at hx
    change ε^2 ≤ (f x)^2
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ hε.le hx 2
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => sq_nonneg (f x))
    (fullBiasSampleCrossMoment_square_integrable T hij) (ε^2)
  refine (measureReal_mono hS (measure_ne_top _ _)).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
  simpa only [mul_comm] using h.trans (fullBiasSampleCrossMoment_meanSquare hT hij)

/-- Squared Frobenius contribution of the auxiliary off-diagonal sample
block and one copy of the protected-to-auxiliary block. -/
def fullBiasSampleCrossEnergy {d : ℕ} (T : ℕ) (x : ℕ → FullBiasCompactState d) : ℝ :=
  ∑ j : Fin d, ∑ i : Fin 2 ⊕ Fin d,
    if i = Sum.inr j then 0 else (fullBiasSampleCrossMoment T i j x)^2

private theorem crossEnergyTerm_integrable {d : ℕ} (T : ℕ) (i : Fin 2 ⊕ Fin d) (j : Fin d) :
    Integrable (fun x => if i = Sum.inr j then 0 else (fullBiasSampleCrossMoment T i j x)^2)
      (fullBiasPathLaw d) := by
  by_cases h : i = Sum.inr j
  · simp [h]
  · simpa only [ite_eq_right h] using fullBiasSampleCrossMoment_square_integrable T h

private theorem fullBiasSampleCrossEnergy_integrable {d : ℕ} (T : ℕ) :
    Integrable (fullBiasSampleCrossEnergy (d := d) T) (fullBiasPathLaw d) :=
  integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => crossEnergyTerm_integrable T i j))

theorem fullBiasSampleCrossEnergy_mean {d T : ℕ} (hT : 0 < T) :
    (∫ x, fullBiasSampleCrossEnergy T x ∂fullBiasPathLaw d) ≤
      (d : ℝ)*(d+2)*fullBiasSampleCrossConstant/(T : ℝ) := by
  have hT' : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  unfold fullBiasSampleCrossEnergy
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => crossEnergyTerm_integrable T i j))]
  calc
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin 2 ⊕ Fin d, fullBiasSampleCrossConstant/(T : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_finsetSum _ (fun i _ => crossEnergyTerm_integrable T i j)]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = Sum.inr j
      · simpa only [ite_eq_left h, integral_zero] using div_nonneg fullBiasSampleCrossConstant_nonneg hT'
      · simpa only [ite_eq_right h] using fullBiasSampleCrossMoment_meanSquare hT h
    _ = _ := by
      simp [Fintype.card_sum]
      ring

theorem fullBiasSampleCrossEnergy_tail {d T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    (fullBiasPathLaw d).real {x | ε^2 ≤ fullBiasSampleCrossEnergy T x} ≤
      ((d : ℝ)*(d+2)*fullBiasSampleCrossConstant/(T : ℝ))/ε^2 := by
  have hNonneg (x : ℕ → FullBiasCompactState d) : 0 ≤ fullBiasSampleCrossEnergy T x := by
    unfold fullBiasSampleCrossEnergy
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    split
    · exact le_rfl
    · exact sq_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hNonneg)
    (fullBiasSampleCrossEnergy_integrable (d := d) T) (ε^2)
  refine (le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_
  simpa only [mul_comm] using h.trans (fullBiasSampleCrossEnergy_mean hT)

/-- Rows belonging to auxiliary coordinates in the off-diagonal part
of the full standardized sample covariance. Columns keep every coordinate. -/
def fullBiasSampleCrossBlock {d : ℕ} (T : ℕ) (x : ℕ → FullBiasCompactState d) :
    Matrix (Fin d) (Fin (2+d)) ℝ :=
  Matrix.of fun j k =>
    let i := finSumFinEquiv.symm k
    if i = Sum.inr j then 0 else fullBiasSampleCrossMoment T i j x

private theorem fullBiasSampleCrossBlock_square_sum {d : ℕ} (T : ℕ) (x : ℕ → FullBiasCompactState d) :
    matrixEntrySquareSum (fullBiasSampleCrossBlock T x) = fullBiasSampleCrossEnergy T x := by
  unfold matrixEntrySquareSum fullBiasSampleCrossEnergy
  apply Finset.sum_congr rfl
  intro j _
  let f (i : Fin 2 ⊕ Fin d) := if i = Sum.inr j then 0 else (fullBiasSampleCrossMoment T i j x)^2
  calc
    _ = ∑ k : Fin (2+d), f (finSumFinEquiv.symm k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : finSumFinEquiv.symm k = (Sum.inr j : Fin 2 ⊕ Fin d) <;>
        simp [fullBiasSampleCrossBlock, f, h]
    _ = _ := Equiv.sum_comp finSumFinEquiv.symm f

/-- The actual off-diagonal block has an operator-norm tail controlled by
`d(d+2)/T` with a dimension-independent constant. -/
theorem fullBiasSampleCrossBlock_opNorm_tail {d T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    (fullBiasPathLaw d).real {x | ε ≤ ‖fullBiasSampleCrossBlock T x‖} ≤
      ((d : ℝ)*(d+2)*fullBiasSampleCrossConstant/(T : ℝ))/ε^2 := by
  have hS : {x : ℕ → FullBiasCompactState d | ε ≤ ‖fullBiasSampleCrossBlock T x‖} ⊆
      {x | ε^2 ≤ fullBiasSampleCrossEnergy T x} := by
    intro x hx
    change ε ≤ ‖fullBiasSampleCrossBlock T x‖ at hx
    change ε^2 ≤ fullBiasSampleCrossEnergy T x
    have h := pow_le_pow_left₀ hε.le (hx.trans (matrix_opNorm_le_frobenius _)) 2
    rwa [matrixFrobenius_sq, fullBiasSampleCrossBlock_square_sum] at h
  exact (measureReal_mono hS (measure_ne_top _ _)).trans (fullBiasSampleCrossEnergy_tail hT hε)

end
end PoetFormal.DCC
