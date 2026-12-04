import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Traces and a finite-sample certificate for single-stock reference baskets

The numerator uses mixed two-by-two Gram minors. It is defined on singular
reference stocks as well. The second pair of results rounds spectral inclusion
probabilities when the disagreement of two independent baskets is small.
-/

namespace PoetFormal.EndogenousSpotBasketTrace

open scoped BigOperators Matrix

/-- At any power, summing the mixed reference-stock minors gives a trace
multiplier minus the corresponding even matrix power. The algebraic identity
also applies to a nonsymmetric matrix. -/
theorem power_reference_minor_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    (∑ a, ((S ^ (2 * k + 1)) a a * S i j -
      (S ^ (k + 1)) i a * (S ^ (k + 1)) a j)) =
    (S ^ (2 * k + 1)).trace * S i j - (S ^ (2 * k + 2)) i j := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Matrix.mul_apply, ← pow_add]
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega]
  rfl

/-- Raw reference stocks are the zeroth power case of the basket formula. -/
theorem raw_reference_minor_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) :
    (∑ a, (S a a * S i j - S i a * S a j)) =
    S.trace * S i j - (S ^ 2) i j := by
  simpa using power_reference_minor_sum S 0 i j

/-- A zero-weight reference with zero mixed product contributes zero to the
least-squares residual. Thus the usual total real division works at zero too. -/
theorem power_weighted_hedge_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (k : ℕ) (i j : ι)
    (hzero : ∀ a, (S ^ (2 * k + 1)) a a = 0 →
      (S ^ (k + 1)) i a * (S ^ (k + 1)) a j = 0) :
    (∑ a, (S ^ (2 * k + 1)) a a *
      (S i j - (S ^ (k + 1)) i a * (S ^ (k + 1)) a j / (S ^ (2 * k + 1)) a a)) =
    (S ^ (2 * k + 1)).trace * S i j - (S ^ (2 * k + 2)) i j := by
  rw [← power_reference_minor_sum S k i j]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (S ^ (2 * k + 1)) a a = 0
  · simp [h, hzero a h]
  · field_simp

/-- For the observed Gram matrix the zero-reference condition follows from
the vanishing energy of the reference payoff. This version includes singular
reference baskets with no hypothesis on their weights. -/
theorem power_weighted_hedge_of_gram {ι t : Type*} [Fintype ι] [DecidableEq ι] [Fintype t]
    (M : Matrix t ι ℝ) (S : Matrix ι ι ℝ) (hS : S = Mᵀ * M) (k : ℕ) (i j : ι) :
    (∑ a, (S ^ (2 * k + 1)) a a *
      (S i j - (S ^ (k + 1)) i a * (S ^ (k + 1)) a j / (S ^ (2 * k + 1)) a a)) =
    (S ^ (2 * k + 1)).trace * S i j - (S ^ (2 * k + 2)) i j := by
  apply power_weighted_hedge_sum
  intro a ha
  let T := M * S ^ k
  have hsym : Sᵀ = S := by simp [hS, Matrix.transpose_mul]
  have hnorm : Tᵀ * T = S ^ (2 * k + 1) := by
    calc
      Tᵀ * T = S ^ k * (Mᵀ * M) * S ^ k := by
        dsimp only [T]
        rw [Matrix.transpose_mul, Matrix.transpose_pow, hsym]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [← hS, ← pow_succ, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]
  have hcross : Mᵀ * T = S ^ (k + 1) := by
    change Mᵀ * (M * S ^ k) = S ^ (k + 1)
    rw [← Matrix.mul_assoc, ← hS, pow_succ']
  have hdiag : ∑ u, T u a * T u a = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ha] using
      congrFun (congrFun hnorm a) a
  have hcol (u : t) : T u a = 0 :=
    (Finset.sum_mul_self_eq_zero_iff Finset.univ (fun b => T b a)).mp hdiag u (Finset.mem_univ u)
  have hi : (S ^ (k + 1)) i a = 0 := by
    rw [← hcross, Matrix.mul_apply]
    simp [hcol]
  rw [hi, zero_mul]

/-- The distance to the nearest bit is at most twice the Bernoulli variance.
At a tie, the rounded value here is one. -/
theorem marginal_rounding_error {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(if 1 / 2 ≤ x then 1 else 0) - x| ≤ 2 * (x * (1 - x)) := by
  by_cases h : 1 / 2 ≤ x
  · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr hx₁)]
    nlinarith [mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sub_nonneg.mpr hx₁)]
  · rw [ite_eq_right h, zero_sub, abs_neg, abs_of_nonneg hx₀]
    nlinarith [mul_nonneg hx₀ (show 0 ≤ 1-2*x by linarith)]

/-- If the inclusion probabilities sum to a known integer rank and their
total variance is below one quarter, componentwise rounding has exactly that
rank. Its total absolute error is bounded by twice the total variance. -/
theorem marginal_rounding_rank_certificate {ι : Type*} (indices : Finset ι)
    (π : ι → ℝ) (r : ℕ) (hπ : ∀ i ∈ indices, 0 ≤ π i ∧ π i ≤ 1)
    (hsum : ∑ i ∈ indices, π i = (r : ℝ))
    (hv : ∑ i ∈ indices, π i * (1 - π i) < 1 / 4) :
    (indices.filter (fun i => 1 / 2 ≤ π i)).card = r ∧
    (∑ i ∈ indices, |(if 1 / 2 ≤ π i then 1 else 0) - π i|) ≤
      2 * ∑ i ∈ indices, π i * (1 - π i) := by
  classical
  have hL : (∑ i ∈ indices, |(if 1 / 2 ≤ π i then 1 else 0) - π i|) ≤
      2 * ∑ i ∈ indices, π i * (1 - π i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      marginal_rounding_error (hπ i hi).1 (hπ i hi).2
  refine ⟨?_, hL⟩
  let count := (indices.filter (fun i => 1 / 2 ≤ π i)).card
  have hcount : (∑ i ∈ indices, if 1 / 2 ≤ π i then (1 : ℝ) else 0) = count := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hclose : |(count : ℝ) - r| < 1 := by
    calc
      |(count : ℝ) - r| =
          |∑ i ∈ indices, ((if 1 / 2 ≤ π i then 1 else 0) - π i)| := by
            rw [Finset.sum_sub_distrib, hcount, hsum]
      _ ≤ ∑ i ∈ indices, |(if 1 / 2 ≤ π i then 1 else 0) - π i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ < 1 := by linarith
  change count = r
  obtain ⟨hlower, hupper⟩ := abs_lt.mp hclose
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (count : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hstep : (r : ℝ) + 1 ≤ count := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-- Squared payoff-specific certificate in the common spectral basis. When
the small-disagreement rank test holds, the rounded bits select the leading
subspace and the left side is its squared bilinear approximation error. -/
theorem payoff_disagreement_certificate_sq {ι : Type*} (indices : Finset ι)
    (π x y : ι → ℝ) (hπ : ∀ i ∈ indices, 0 ≤ π i ∧ π i ≤ 1) :
    (∑ i ∈ indices, ((if 1 / 2 ≤ π i then 1 else 0) - π i) * x i * y i)^2 ≤
    4 * (∑ i ∈ indices, π i * (1 - π i) * x i^2) *
        (∑ i ∈ indices, π i * (1 - π i) * y i^2) := by
  let v (i : ι) := π i * (1 - π i)
  let d (i : ι) := (if 1 / 2 ≤ π i then 1 else 0) - π i
  have hv (i : ι) (hi : i ∈ indices) : 0 ≤ v i :=
    mul_nonneg (hπ i hi).1 (sub_nonneg.mpr (hπ i hi).2)
  have hc (i : ι) (hi : i ∈ indices) :
      (d i * x i * y i)^2 ≤ (2 * (v i * x i^2)) * (2 * (v i * y i^2)) := by
    have habs : |d i| ≤ 2 * v i := marginal_rounding_error (hπ i hi).1 (hπ i hi).2
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (hv i hi))).mpr habs
    rw [sq_abs] at hsq
    calc
      (d i * x i * y i)^2 = (d i)^2 * (x i * y i)^2 := by ring
      _ ≤ (2 * v i)^2 * (x i * y i)^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by ring
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul indices
    (fun i hi => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (hv i hi) (sq_nonneg (x i))))
    (fun i hi => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (hv i hi) (sq_nonneg (y i)))) hc
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  calc
    _ ≤ (2 * (∑ i ∈ indices, v i * x i^2)) * (2 * (∑ i ∈ indices, v i * y i^2)) := h
    _ = _ := by dsimp only [v]; ring

/-- The mean squared disagreement of two independent draws with the same
finite weights equals twice the variance. Apply coordinatewise to projection
entries or to the coordinates of a projected payoff. -/
theorem independent_basket_disagreement {ι : Type*} (baskets : Finset ι)
    (w f : ι → ℝ) (hw : ∑ a ∈ baskets, w a = 1) :
    (∑ a ∈ baskets, w a * ∑ b ∈ baskets, w b * (f a - f b)^2) =
    2 * ((∑ a ∈ baskets, w a * f a^2) - (∑ a ∈ baskets, w a * f a)^2) := by
  let μ := ∑ a ∈ baskets, w a * f a
  let second := ∑ a ∈ baskets, w a * f a^2
  have hinner (a : ι) :
      (∑ b ∈ baskets, w b * (f a - f b)^2) = f a^2 - (2 * f a) * μ + second := by
    calc
      _ = ∑ b ∈ baskets, (f a^2 * w b - (2 * f a) * (w b * f b) + w b * f b^2) :=
        Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                       ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  calc
    _ = ∑ a ∈ baskets, (w a * f a^2 - (w a * f a) * (2 * μ) + w a * second) :=
      Finset.sum_congr rfl fun a _ => by rw [hinner]; ring
    _ = 2 * (second - μ^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw]
      change second - μ * (2 * μ) + 1 * second = _
      ring

end PoetFormal.EndogenousSpotBasketTrace
