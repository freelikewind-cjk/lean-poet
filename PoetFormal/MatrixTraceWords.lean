import PoetFormal.PositiveMatrixMoments

/-! # Exact finite-word expansion of matrix trace powers

Every multiplication edge records both its block label and next matrix index.
The endpoint coefficient closes the path. Repeated block labels are grouped,
but the order of the matrix multiplications is never changed.
-/
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

@[reducible] def MatrixEntryWord (p N : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin N × Fin p × MatrixEntryWord p N k

instance matrixEntryWordFintype (p N : ℕ) : (k : ℕ) → Fintype (MatrixEntryWord p N k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := matrixEntryWordFintype p N k
    inferInstanceAs (Fintype (Fin N × Fin p × MatrixEntryWord p N k))

theorem matrixEntryWord_card (p N k : ℕ) :
    Fintype.card (MatrixEntryWord p N k) = (N * p) ^ k := by
  induction k with
  | zero => exact Fintype.card_unique
  | succ k ih =>
    change Fintype.card (Fin N × Fin p × MatrixEntryWord p N k) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ih, pow_succ]
    ring

def matrixWordValue {p N : ℕ} (X : Fin N → Matrix (Fin p) (Fin p) ℝ) :
    (k : ℕ) → Fin p → Fin p → MatrixEntryWord p N k → ℝ
  | 0, i, j, _ => if i = j then 1 else 0
  | k + 1, i, j, w => X w.1 i w.2.1 * matrixWordValue X k w.2.1 j w.2.2

def matrixWordEnd {p N : ℕ} : (k : ℕ) → Fin p → MatrixEntryWord p N k → Fin p
  | 0, i, _ => i
  | k + 1, _, w => matrixWordEnd k w.2.1 w.2.2

def matrixWordBlockFactor {p N : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (b : Fin N) :
    (k : ℕ) → Fin p → MatrixEntryWord p N k → ℝ
  | 0, _, _ => 1
  | k + 1, i, w => (if w.1 = b then A i w.2.1 else 1) *
      matrixWordBlockFactor A b k w.2.1 w.2.2

theorem matrix_power_entry_word_sum {p N : ℕ}
    (X : Fin N → Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (i j : Fin p) :
    ((∑ b, X b) ^ k) i j = ∑ w : MatrixEntryWord p N k, matrixWordValue X k i j w := by
  classical
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, matrixWordValue, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, Nat.cast_one, nsmul_eq_mul, one_mul]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Matrix.sum_apply]
    change (∑ l, (∑ b, X b i l) * ∑ w, matrixWordValue X k l j w) = _
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [MatrixEntryWord, Fintype.sum_prod_type, matrixWordValue]

theorem matrix_word_value_grouped {p N : ℕ}
    (X : Fin N → Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (i j : Fin p)
    (w : MatrixEntryWord p N k) :
    matrixWordValue X k i j w =
      (if matrixWordEnd k i w = j then 1 else 0) *
        ∏ b, matrixWordBlockFactor (X b) b k i w := by
  classical
  induction k generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [matrixWordValue, matrixWordEnd, matrixWordBlockFactor, h]
  | succ k ih =>
    rcases w with ⟨c,l,w⟩
    simp only [matrixWordValue, matrixWordEnd, matrixWordBlockFactor, Finset.prod_mul_distrib]
    rw [ih]
    have hfirst : (∏ b : Fin N, if c = b then X b i l else 1) = X c i l := by simp
    rw [hfirst]
    by_cases h : matrixWordEnd k l w = j <;> simp only [h, ite_true, ite_false, one_mul, mul_zero, zero_mul]

theorem matrix_trace_power_word_sum {p N : ℕ}
    (X : Fin N → Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    Matrix.trace ((∑ b, X b) ^ k) =
      ∑ w : Fin p × MatrixEntryWord p N k,
        (if matrixWordEnd k w.1 w.2 = w.1 then 1 else 0) *
          ∏ b, matrixWordBlockFactor (X b) b k w.1 w.2 := by
  simp only [Matrix.trace, Matrix.diag, matrix_power_entry_word_sum,
    matrix_word_value_grouped, Fintype.sum_prod_type]

@[reducible] def MatrixTraceWord (p N k : ℕ) :=
  {w : Fin p × MatrixEntryWord p N k // matrixWordEnd k w.1 w.2 = w.1}

instance matrixTraceWordFintype (p N k : ℕ) : Fintype (MatrixTraceWord p N k) := by
  classical
  exact inferInstanceAs (Fintype {w : Fin p × MatrixEntryWord p N k // matrixWordEnd k w.1 w.2 = w.1})

theorem matrixTraceWord_card_le (p N k : ℕ) :
    Fintype.card (MatrixTraceWord p N k) ≤ p * (N * p) ^ k := by
  have h := Fintype.card_subtype_le (fun w : Fin p × MatrixEntryWord p N k => matrixWordEnd k w.1 w.2 = w.1)
  simpa only [Fintype.card_prod, Fintype.card_fin, matrixEntryWord_card] using h

theorem matrix_trace_power_closed_word_sum {p N : ℕ}
    (X : Fin N → Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    Matrix.trace ((∑ b, X b) ^ k) =
      ∑ w : MatrixTraceWord p N k, ∏ b, matrixWordBlockFactor (X b) b k w.val.1 w.val.2 := by
  classical
  rw [matrix_trace_power_word_sum]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem matrixWordBlockFactor_continuous {p N : ℕ} (b : Fin N) (k : ℕ)
    (i : Fin p) (w : MatrixEntryWord p N k) :
    Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => matrixWordBlockFactor A b k i w) := by
  induction k generalizing i with
  | zero => exact continuous_const
  | succ k ih =>
    rcases w with ⟨c,l,w⟩
    dsimp only [matrixWordBlockFactor]
    by_cases h : c = b
    · simp only [h, ite_true]
      exact (by fun_prop : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A i l)).mul (ih l w)
    · simp only [h, ite_false]
      exact continuous_const.mul (ih l w)

theorem matrixWordBlockFactor_abs_le_one {p N : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (b : Fin N) (k : ℕ) (i : Fin p)
    (w : MatrixEntryWord p N k) : |matrixWordBlockFactor A b k i w| ≤ 1 := by
  induction k generalizing i with
  | zero => simp [matrixWordBlockFactor]
  | succ k ih =>
    rcases w with ⟨c,l,w⟩
    simp only [matrixWordBlockFactor, abs_mul]
    have hf : |if c = b then A i l else 1| ≤ 1 := by split <;> simp_all
    exact (mul_le_mul hf (ih l w) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end
end PoetFormal
