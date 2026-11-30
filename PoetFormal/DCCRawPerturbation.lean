import PoetFormal.FrobeniusOperator

/-! Stability of the unnormalized DCC recursion in equations (2.6) and (2.7)
of Dai and Matsuda. Time zero stores the initial state, and shock t is used
to produce state t+1. The true and fitted targets can differ. -/

open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

structure DCCInputs (p : ℕ) where
  a : ℝ
  b : ℝ
  target : Matrix (Fin p) (Fin p) ℝ
  shock : ℕ → Fin p → ℝ
  initial : Matrix (Fin p) (Fin p) ℝ

variable {p : ℕ}

def rawState (d : DCCInputs p) : ℕ → Matrix (Fin p) (Fin p) ℝ
  | 0 => d.initial
  | t + 1 => (1-d.a-d.b) • d.target +
      d.a • Matrix.vecMulVec (d.shock t) (d.shock t) + d.b • rawState d t

/-- The diagonal normalization stays well-defined from the first updated
state when the weighted target diagonal is bounded away from zero. -/
theorem rawState_diagonal_ge_target (d : DCCInputs p) (t : ℕ) (i : Fin p)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (ht : 0 ≤ 1-d.a-d.b)
    (hS : 0 ≤ d.target i i) (h₀ : 0 ≤ d.initial i i) :
    (1-d.a-d.b)*d.target i i ≤ rawState d (t+1) i i := by
  have hNonneg (s : ℕ) : 0 ≤ rawState d s i i := by
    induction s with
    | zero => exact h₀
    | succ s ih =>
      simp only [rawState,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      exact add_nonneg (add_nonneg (mul_nonneg ht hS) (mul_nonneg ha (mul_self_nonneg _)))
        (mul_nonneg hb ih)
  simp only [rawState,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  linarith only [mul_nonneg ha (mul_self_nonneg (d.shock t i)),mul_nonneg hb (hNonneg t)]

private theorem vecMulVec_opNorm_le (x y : Fin p → ℝ) :
    ‖Matrix.vecMulVec x y‖ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  refine (matrix_opNorm_le_frobenius _).trans ?_
  apply (sq_le_sq₀ (matrixFrobenius_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [matrixFrobenius_sq,matrixEntrySquareSum,mul_pow,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Finset.sum_mul_sum]
  simp only [Matrix.vecMulVec_apply,mul_pow]
  exact le_rfl

theorem shockOuter_error_le (fit truth : Fin p → ℝ) :
    ‖Matrix.vecMulVec fit fit-Matrix.vecMulVec truth truth‖ ≤
      (‖WithLp.toLp 2 fit‖+‖WithLp.toLp 2 truth‖)*‖WithLp.toLp 2 (fit-truth)‖ := by
  have h : Matrix.vecMulVec fit fit-Matrix.vecMulVec truth truth =
      Matrix.vecMulVec (fit-truth) fit + Matrix.vecMulVec truth (fit-truth) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.sub_apply]
    ring
  rw [h]
  calc
    _ ≤ ‖WithLp.toLp 2 (fit-truth)‖*‖WithLp.toLp 2 fit‖ +
        ‖WithLp.toLp 2 truth‖*‖WithLp.toLp 2 (fit-truth)‖ :=
      (norm_add_le _ _).trans (add_le_add (vecMulVec_opNorm_le _ _) (vecMulVec_opNorm_le _ _))
    _ = _ := by ring

/-- Errors at one step, with parameter errors measured against the true
target-centered shock and state. -/
def rawStepError (fit truth : DCCInputs p) (t : ℕ) : ℝ :=
  let H := Matrix.vecMulVec (truth.shock t) (truth.shock t)
  let Hhat := Matrix.vecMulVec (fit.shock t) (fit.shock t)
  (1-fit.a-fit.b) * ‖fit.target-truth.target‖ + fit.a * ‖Hhat-H‖ +
    |fit.a-truth.a| * ‖H-truth.target‖ +
    |fit.b-truth.b| * ‖rawState truth t-truth.target‖

theorem rawState_one_step_error_le (fit truth : DCCInputs p) (t : ℕ)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (ht : 0 ≤ 1-fit.a-fit.b) :
    ‖rawState fit (t+1)-rawState truth (t+1)‖ ≤
      fit.b * ‖rawState fit t-rawState truth t‖ + rawStepError fit truth t := by
  let H := Matrix.vecMulVec (truth.shock t) (truth.shock t)
  let Hhat := Matrix.vecMulVec (fit.shock t) (fit.shock t)
  let U := fit.b • (rawState fit t-rawState truth t)
  let V := (1-fit.a-fit.b) • (fit.target-truth.target)
  let W := fit.a • (Hhat-H)
  let X := (fit.a-truth.a) • (H-truth.target)
  let Y := (fit.b-truth.b) • (rawState truth t-truth.target)
  have h : rawState fit (t+1)-rawState truth (t+1) = U + (V+W+X+Y) := by
    ext i j
    simp only [rawState, U,V,W,X,Y,H,Hhat, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [h]
  have hsum : ‖V+W+X+Y‖ ≤ ‖V‖+‖W‖+‖X‖+‖Y‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hnorm := (norm_add_le U (V+W+X+Y)).trans (add_le_add le_rfl hsum)
  simpa only [rawStepError,U,V,W,X,Y,H,Hhat,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg ht] using hnorm

/-- The joint error keeps all lag weights, so individual shock errors need
not be uniformly bounded over the entire sample. -/
def rawErrorBudget (fit truth : DCCInputs p) (t : ℕ) : ℝ :=
  fit.b^t * ‖fit.initial-truth.initial‖ +
    ∑ k ∈ Finset.range t, fit.b^(t-1-k) * rawStepError fit truth k

theorem rawState_error_le (fit truth : DCCInputs p) (t : ℕ)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (ht : 0 ≤ 1-fit.a-fit.b) :
    ‖rawState fit t-rawState truth t‖ ≤ rawErrorBudget fit truth t := by
  induction t with
  | zero => simp [rawState,rawErrorBudget]
  | succ t ih =>
    refine (rawState_one_step_error_le fit truth t ha hb ht).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih hb) le_rfl).trans_eq ?_
    have hs :
        (∑ k ∈ Finset.range t, fit.b^((t+1)-1-k) * rawStepError fit truth k) =
          fit.b * ∑ k ∈ Finset.range t, fit.b^(t-1-k) * rawStepError fit truth k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have he : (t+1)-1-k = (t-1-k)+1 := by omega
      rw [he,pow_succ]
      ring
    simp only [rawErrorBudget,Finset.sum_range_succ (n := t),Nat.add_sub_cancel, Nat.sub_self,
      pow_zero,one_mul,pow_succ]
    have hs' := hs
    simp only [Nat.add_sub_cancel] at hs'
    rw [hs']
    ring

/-- A target-mean error bound carries the possible population targeting bias.
The second term can persist when the sample thresholding error vanishes. -/
theorem target_error_le (fitted mean target : Matrix (Fin p) (Fin p) ℝ) :
    ‖fitted-target‖ ≤ ‖fitted-mean‖ + ‖mean-target‖ := by
  calc
    _ = ‖(fitted-mean)+(mean-target)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

/-- Exact effect of substituting a different target with all other inputs
fixed. The substitution accumulates through the same DCC lag filter. -/
theorem rawState_target_shift (d : DCCInputs p) (S : Matrix (Fin p) (Fin p) ℝ)
    (t : ℕ) (hb : d.b ≠ 1) :
    rawState {d with target := S} t-rawState d t =
      ((1-d.a-d.b)*((1-d.b^t)/(1-d.b))) • (S-d.target) := by
  induction t with
  | zero => simp [rawState]
  | succ t ih =>
    have hStep : rawState {d with target := S} (t+1)-rawState d (t+1) =
        (1-d.a-d.b) • (S-d.target) +
          d.b • (rawState {d with target := S} t-rawState d t) := by
      simp only [rawState,smul_sub]
      abel
    rw [hStep,ih,smul_smul,← add_smul]
    congr 1
    field_simp [sub_ne_zero.mpr (Ne.symm hb)]
    ring

end
end PoetFormal.DCC
