import PoetFormal.DCCFixedTerminalReference
import PoetFormal.DCCExtractedOpenRefit

/-! Compare the fitted finite-sample filter at calendar date T+1 to the
fixed-date reference, including the zero presample shock in the fitted recursion. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private def prependZeroShock {p : ℕ} (ref : DCCInputs p) : DCCInputs p :=
  {ref with shock := fun t => match t with
    | 0 => 0
    | k+1 => ref.shock k}

private theorem prependZeroShock_error_eq {p : ℕ} (d : DCCInputs p) (n : ℕ) :
    rawState (prependZeroShock d) (n+1)-rawState d n =
      d.b^n • ((1-d.a-d.b) • d.target-(1-d.b) • d.initial) := by
  induction n with
  | zero =>
    ext i j
    simp [rawState,prependZeroShock]
    ring
  | succ n ih =>
    change ((1-d.a-d.b) • d.target+d.a • Matrix.vecMulVec (d.shock n) (d.shock n)+
        d.b • rawState (prependZeroShock d) (n+1))-
      ((1-d.a-d.b) • d.target+d.a • Matrix.vecMulVec (d.shock n) (d.shock n)+
        d.b • rawState d n) = _
    rw [add_sub_add_left_eq_sub,← smul_sub,ih,smul_smul,pow_succ,mul_comm d.b]

/-- One missing presample shock causes at most an inverse-sample-size error
at date T+1, uniformly even when persistence approaches one. -/
theorem terminal_presample_raw_error {p : ℕ} (d : DCCInputs p) (n : ℕ)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (hab : d.a+d.b ≤ 1) :
    ‖rawState (prependZeroShock d) (n+1)-rawState d n‖ ≤
      (‖d.target‖+‖d.initial‖)/((n : ℝ)+1) := by
  have hc : 0 ≤ 1-d.a-d.b := by linarith
  have hb₁ : 0 ≤ 1-d.b := by linarith
  have hA := dccShockWeight_le_inv_age hb₁ hb (by linarith : 1-d.b+d.b ≤ 1) n
  rw [prependZeroShock_error_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hb _)]
  have h := norm_sub_le ((1-d.a-d.b) • d.target) ((1-d.b) • d.initial)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg hb₁] at h
  calc
    _ ≤ d.b^n*((1-d.b)*(‖d.target‖+‖d.initial‖)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
      refine h.trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (show 1-d.a-d.b ≤ 1-d.b by linarith)
        (norm_nonneg d.target)) le_rfl
    _ = ((1-d.b)*d.b^n)*(‖d.target‖+‖d.initial‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hA (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

private theorem rawState_sample_error_finite_prefix {p : ℕ} (fit truth : DCCInputs p)
    {n k : ℕ} (hkn : k ≤ n) (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hab : fit.a+fit.b ≤ 1)
    (hA : fit.a = truth.a) (hB : fit.b = truth.b) {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hInit : ‖fit.initial-truth.initial‖ ≤ ε) (hTarget : ‖fit.target-truth.target‖ ≤ ε)
    (hEarly : ∀ t < k, ‖Matrix.vecMulVec (fit.shock t) (fit.shock t) -
      Matrix.vecMulVec (truth.shock t) (truth.shock t)‖ ≤ M)
    (hLate : ∀ t, k ≤ t → t < n → ‖Matrix.vecMulVec (fit.shock t) (fit.shock t) -
      Matrix.vecMulVec (truth.shock t) (truth.shock t)‖ ≤ ε) :
    ‖rawState fit n-rawState truth n‖ ≤ ε+M*(k : ℝ)/(((n-k : ℕ) : ℝ)+1) := by
  let cap := {fit with shock := fun t => if t < n then fit.shock t else truth.shock t}
  have hEq (t : ℕ) (ht : t ≤ n) : rawState cap t = rawState fit t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < n := by omega
      change _+_+fit.b • rawState cap t = _+_+fit.b • rawState fit t
      rw [ih (by omega)]
      simp only [cap,ite_eq_left ht']
  have hh := rawState_sample_error_after_prefix cap truth ha hb hab hA hB hε hM hInit hTarget k
    (fun t ht => by
      have ht' : t < n := lt_of_lt_of_le ht hkn
      simpa only [cap,ite_eq_left ht'] using hEarly t ht)
    (fun t ht => by
      by_cases htn : t < n
      · simpa only [cap,ite_eq_left htn] using hLate t ht htn
      · simpa only [cap,ite_eq_right htn,sub_self,norm_zero] using hε)
    (n-k)
  rwa [Nat.add_sub_of_le hkn,hEq n le_rfl] at hh

/-- For the actual initialized residual QML filter, the error budget contains
the sample target, late shocks, a finite initial segment and the presample date. -/
theorem fullBiasTerminalFittedRaw_sample_error {d n k : ℕ} (i : Fin d)
    (w : ℕ → FullBiasCompactState d) (θ : Fin 3 → MarginalQmlParam) (x : Fin n → Fin 3 → ℝ)
    (c rate a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (hk : k ≤ n)
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hTarget : ‖(extractedResidualBlockWithCoefficients θ x c rate a b).inputs.target-
      (fullBiasTerminalReferenceInputs i w a b).target‖ ≤ ε)
    (hEarly : ∀ t < k, ‖Matrix.vecMulVec ((extractedResidualBlockWithCoefficients θ x c rate a b).inputs.shock (t+1))
      ((extractedResidualBlockWithCoefficients θ x c rate a b).inputs.shock (t+1))-
      Matrix.vecMulVec ((fullBiasTerminalReferenceInputs i w a b).shock t)
        ((fullBiasTerminalReferenceInputs i w a b).shock t)‖ ≤ B)
    (hLate : ∀ t, k ≤ t → t < n →
      ‖Matrix.vecMulVec ((extractedResidualBlockWithCoefficients θ x c rate a b).inputs.shock (t+1))
        ((extractedResidualBlockWithCoefficients θ x c rate a b).inputs.shock (t+1))-
        Matrix.vecMulVec ((fullBiasTerminalReferenceInputs i w a b).shock t)
          ((fullBiasTerminalReferenceInputs i w a b).shock t)‖ ≤ ε) :
    ‖rawState (extractedResidualBlockWithCoefficients θ x c rate a b).inputs (n+1)-
      rawState (fullBiasTerminalReferenceInputs i w a b) n‖ ≤
      ε+B*((k : ℝ)+1)/(((n-k : ℕ) : ℝ)+1)+(‖terminalTarget‖+1)/((n : ℝ)+1) := by
  let fit := (extractedResidualBlockWithCoefficients θ x c rate a b).inputs
  let ref := fullBiasTerminalReferenceInputs i w a b
  let D := prependZeroShock ref
  have hZero : fit.shock 0 = 0 := by
    funext j
    simp [fit,extractedResidualBlockWithCoefficients,dccBlockFromGarch,standardizedMarginalShock,
      initializedResidualGarchInput,MarginalGarchInputs.stdev]
  have hp := rawState_sample_error_finite_prefix fit D (k := k+1) (n := n+1)
    (Nat.succ_le_succ hk) ha hb hab rfl rfl hε hB
    (by change ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)-1‖ ≤ ε; simpa) hTarget
    (fun t ht => by
      cases t with
      | zero =>
        change ‖Matrix.vecMulVec (fit.shock 0) (fit.shock 0)-Matrix.vecMulVec 0 0‖ ≤ _
        simpa only [hZero,sub_self,norm_zero] using hB
      | succ t => exact hEarly t (Nat.lt_of_succ_lt_succ ht))
    (fun t htk htn => by
      cases t with
      | zero => omega
      | succ t => exact hLate t (Nat.le_of_succ_le_succ htk) (Nat.lt_of_succ_lt_succ htn))
  have hq := terminal_presample_raw_error ref n ha hb hab
  have hI : ‖ref.initial‖ = 1 := by change ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1; norm_num
  rw [hI] at hq
  exact (norm_sub_le_norm_sub_add_norm_sub (rawState fit (n+1)) (rawState D (n+1)) (rawState ref n)).trans
    ((add_le_add hp hq).trans_eq (by simp only [Nat.add_sub_add_right,Nat.cast_add,Nat.cast_one]; rfl))

end

end PoetFormal.DCC
