import PoetFormal.GeometricRemainderSums
import PoetFormal.StoppedCantorBudgets

/-! # A depth-independent cost for positive component amplitudes -/

namespace PoetFormal
noncomputable section

theorem sqrt_add_le_sum_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem sqrt_geometric_sum_le (k : ℕ) :
    (∑ j ∈ Finset.range k, Real.sqrt ((1 / 2 : ℝ) ^ j)) ≤
      1 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
  have he (j : ℕ) : Real.sqrt ((1 / 2 : ℝ) ^ j) = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_comm (j : ℝ) (1 / 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast]
  simp_rw [he]
  exact finite_geometric_sum_le (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)) k

theorem cantorComponentRegularizer_sqrt_sum_le (k : ℕ) :
    (∑ i : AdaptiveCantorIndex k, Real.sqrt (cantorComponentRegularizer i)) ≤
      1 + 2 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
  simp only [Fintype.sum_sum_type, cantorComponentRegularizer, Fintype.sum_unique, Real.sqrt_one]
  simp only [Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sqrt ((1 / 2 : ℝ) ^ j))]
  have hfin := sqrt_geometric_sum_le k
  calc
    _ ≤ 1 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) +
        (1 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) + 1) := add_le_add hfin (add_le_add hfin (le_refl _))
    _ = _ := by ring

theorem stoppedCantorAmplitude_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ) :
    (∑ i, stoppedCantorAmplitude hq0 hq1 s hB c r ct rt i) ≤
      (∑ i, Real.sqrt (stoppedCantorVariance hq0 hq1 s hB c r ct rt i)) +
        (1 + 2 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))) := by
  calc
    _ ≤ ∑ i, (Real.sqrt (stoppedCantorVariance hq0 hq1 s hB c r ct rt i) +
        Real.sqrt (cantorComponentRegularizer i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact sqrt_add_le_sum_sqrt (stoppedCantorVariance_nonneg hq0 hq1 s hB c r ct rt i)
        (cantorComponentRegularizer_pos i).le
    _ = (∑ i, Real.sqrt (stoppedCantorVariance hq0 hq1 s hB c r ct rt i)) +
        ∑ i : AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB), Real.sqrt (cantorComponentRegularizer i) :=
      Finset.sum_add_distrib
    _ ≤ _ := add_le_add (le_refl _) (cantorComponentRegularizer_sqrt_sum_le _)

end
end PoetFormal
