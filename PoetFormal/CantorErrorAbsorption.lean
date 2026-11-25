import PoetFormal.CantorSource

/-! # Absorption of the block error envelopes

The t-dependent exponential factors are cancelled only under explicit
inequalities. The squared child sizes are then summed over the actual tree;
the number of nodes is not substituted for this geometric sum.
-/

open scoped BigOperators
namespace PoetFormal
noncomputable section

theorem clippedLevelError_factor (c r M N t : ℝ) (n : ℕ) :
    clippedLevelError c r M N n t =
      8 * t ^ 2 * (n : ℝ) ^ 2 * M * tailL4Budget c r *
        Real.exp (|t| * (n * (2 * M)) - c * N ^ r / 2) := by
  unfold clippedLevelError
  rw [show -c * N ^ r / 2 = -(c * N ^ r / 2) by ring,
    sub_eq_add_neg, Real.exp_add]
  ring

theorem clippedSeparationError_factor (c r M t : ℝ) (gap n : ℕ) :
    clippedSeparationError c r M gap n n t =
      16 * t ^ 2 * (n : ℝ) ^ 2 * M ^ 2 *
        Real.exp (4 * |t| * n * M - c * (gap : ℝ) ^ r) := by
  unfold clippedSeparationError
  rw [show -c * (gap : ℝ) ^ r = -(c * (gap : ℝ) ^ r) by ring,
    sub_eq_add_neg, Real.exp_add]
  rw [show |t| * ((n : ℝ) * (2 * M) + n * (2 * M)) = 4 * |t| * n * M by ring]
  ring

theorem clippedLevelError_absorbed {c r M N t E : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (ht : |t| * (n * (2 * M)) ≤ c * N ^ r / 4)
    (hE : E ≤ c * N ^ r / 4) :
    clippedLevelError c r M N n t ≤
      8 * t ^ 2 * (n : ℝ) ^ 2 * M * tailL4Budget c r * Real.exp (-E) := by
  rw [clippedLevelError_factor]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
  exact mul_nonneg (by positivity) (tailL4Budget_nonneg c r)

theorem clippedSeparationError_absorbed {c r M t E : ℝ} (gap n : ℕ)
    (ht : 4 * |t| * n * M ≤ c * (gap : ℝ) ^ r / 2)
    (hE : E ≤ c * (gap : ℝ) ^ r / 2) :
    clippedSeparationError c r M gap n n t ≤
      16 * t ^ 2 * (n : ℝ) ^ 2 * M ^ 2 * Real.exp (-E) := by
  rw [clippedSeparationError_factor]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

def cantorSquareMass (leaf depth : ℕ) : ℝ :=
  ∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2

theorem cantorSquareMass_succ (leaf d : ℕ) :
    cantorSquareMass leaf (d + 1) = (cantorCount leaf d : ℝ) ^ 2 + 2 * cantorSquareMass leaf d := by
  unfold cantorSquareMass
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.zero_add, Nat.add_sub_cancel_right]
  have he (j : ℕ) : d + 1 - (j + 1 + 1) = d - (j + 1) := by omega
  simp_rw [he, pow_succ]
  rw [Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cantorSquareMass_le (leaf depth : ℕ) :
    cantorSquareMass leaf depth ≤ (cantorCount leaf depth : ℝ) ^ 2 / 2 := by
  induction depth with
  | zero => simp only [cantorSquareMass, Finset.range_zero, Finset.sum_empty]; positivity
  | succ d ih =>
    rw [cantorSquareMass_succ]
    simp only [cantorCount, Nat.cast_add]
    nlinarith

theorem cantorNodeError_absorbed {leaf depth j : ℕ} {gap : ℕ → ℕ} {M : ℕ → ℝ}
    {c r ct rt t U E : ℝ} (hM : 0 ≤ M j) (hU : M j ≤ U)
    (htail : |t| * (cantorCount leaf (depth - (j + 1)) * (2 * M j)) ≤ ct * M (j + 1) ^ rt / 4)
    (hsep : 4 * |t| * cantorCount leaf (depth - (j + 1)) * M j ≤ c * (gap j + 1 : ℕ) ^ r / 2)
    (hEtail : E ≤ ct * M (j + 1) ^ rt / 4) (hEsep : E ≤ c * (gap j + 1 : ℕ) ^ r / 2) :
    cantorNodeError leaf gap M c r ct rt t depth j ≤
      (16 * t ^ 2 * (U * tailL4Budget ct rt + U ^ 2) * Real.exp (-E)) *
        (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2 := by
  have hL := clippedLevelError_absorbed hM (cantorCount leaf (depth - (j + 1))) htail hEtail
  have hS := clippedSeparationError_absorbed (gap j + 1) (cantorCount leaf (depth - (j + 1))) hsep hEsep
  have hU0 := hM.trans hU
  have hD := tailL4Budget_nonneg ct rt
  have hm2 : M j ^ 2 ≤ U ^ 2 := by nlinarith
  have hmd : M j * tailL4Budget ct rt ≤ U * tailL4Budget ct rt :=
    mul_le_mul_of_nonneg_right hU hD
  have hpoly : 16 * t ^ 2 * (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2 *
      (M j * tailL4Budget ct rt + M j ^ 2) * Real.exp (-E) ≤
      16 * t ^ 2 * (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2 *
      (U * tailL4Budget ct rt + U ^ 2) * Real.exp (-E) := by
    gcongr
  unfold cantorNodeError
  calc
    _ ≤ 2 * (8 * t ^ 2 * (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2 * M j *
        tailL4Budget ct rt * Real.exp (-E)) +
        16 * t ^ 2 * (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2 * M j ^ 2 * Real.exp (-E) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num)) hS
    _ = 16 * t ^ 2 * (cantorCount leaf (depth - (j + 1)) : ℝ) ^ 2 *
        (M j * tailL4Budget ct rt + M j ^ 2) * Real.exp (-E) := by ring
    _ ≤ _ := hpoly
    _ = _ := by ring

theorem cantorAccumulatedError_absorbed (leaf depth : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ)
    {c r ct rt t U E : ℝ} (hU : 0 ≤ U)
    (hM : ∀ j < depth, 0 ≤ M j ∧ M j ≤ U)
    (htail : ∀ j < depth, |t| * (cantorCount leaf (depth - (j + 1)) * (2 * M j)) ≤
      ct * M (j + 1) ^ rt / 4)
    (hsep : ∀ j < depth, 4 * |t| * cantorCount leaf (depth - (j + 1)) * M j ≤
      c * (gap j + 1 : ℕ) ^ r / 2)
    (hEtail : ∀ j < depth, E ≤ ct * M (j + 1) ^ rt / 4)
    (hEsep : ∀ j < depth, E ≤ c * (gap j + 1 : ℕ) ^ r / 2) :
    cantorAccumulatedError leaf gap M c r ct rt t depth ≤
      8 * t ^ 2 * (cantorCount leaf depth : ℝ) ^ 2 *
        (U * tailL4Budget ct rt + U ^ 2) * Real.exp (-E) := by
  rw [cantorAccumulatedError_eq_sum]
  have hD := tailL4Budget_nonneg ct rt
  let C := 16 * t ^ 2 * (U * tailL4Budget ct rt + U ^ 2) * Real.exp (-E)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : (∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * cantorNodeError leaf gap M c r ct rt t depth j) ≤
      C * cantorSquareMass leaf depth := by
    unfold cantorSquareMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := mul_le_mul_of_nonneg_left
      (cantorNodeError_absorbed (hM j hj').1 (hM j hj').2
        (htail j hj') (hsep j hj') (hEtail j hj') (hEsep j hj'))
      (by positivity : 0 ≤ (2 : ℝ) ^ j)
    dsimp only [C]
    convert h using 1
    ring
  have h := hsum.trans (mul_le_mul_of_nonneg_left (cantorSquareMass_le leaf depth) hC)
  dsimp only [C] at h
  convert h using 1
  ring

end
end PoetFormal
