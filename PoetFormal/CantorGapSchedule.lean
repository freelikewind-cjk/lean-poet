import PoetFormal.CantorBlocks
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-! # A concrete geometric gap schedule retaining half the observations

The gap target is the sum of a geometric term and a depth-dependent floor.
This is a constant-factor variant of a max-based Cantor schedule. Integer
rounding is paid explicitly at the final leaf size, not ignored.
-/

open scoped BigOperators
namespace PoetFormal
noncomputable section

def cantorGapScale (q : ℝ) : ℝ := (1 - q) / 8

def cantorGapTarget (q : ℝ) (A depth j : ℕ) : ℝ :=
  cantorGapScale q * A * ((q / 2) ^ j + ((2 : ℝ) ^ depth)⁻¹)

def geometricCantorGap (q : ℝ) (A depth j : ℕ) : ℕ := ⌊cantorGapTarget q A depth j⌋₊

theorem cantorGapScale_pos {q : ℝ} (hq : q < 1) : 0 < cantorGapScale q := by
  unfold cantorGapScale
  positivity

theorem cantorGapTarget_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth j : ℕ) :
    0 ≤ cantorGapTarget q A depth j := by
  unfold cantorGapTarget
  have h := (cantorGapScale_pos hq1).le
  positivity

theorem geometricCantorGap_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth j : ℕ) :
    (geometricCantorGap q A depth j : ℝ) ≤ cantorGapTarget q A depth j :=
  Nat.floor_le (cantorGapTarget_nonneg hq0 hq1 A depth j)

theorem cantorGapTarget_weighted_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth : ℕ) :
    (∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * cantorGapTarget q A depth j) ≤ (A : ℝ) / 4 := by
  have hscale := (cantorGapScale_pos hq1).le
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hp : 0 < (2 : ℝ) ^ depth := by positivity
  have he (j : ℕ) : (2 : ℝ) ^ j * cantorGapTarget q A depth j =
      cantorGapScale q * A * q ^ j + cantorGapScale q * A * ((2 : ℝ) ^ j / 2 ^ depth) := by
    have hcancel : (2 : ℝ) ^ j * (q / 2) ^ j = q ^ j := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      _ = cantorGapScale q * A * ((2 : ℝ) ^ j * (q / 2) ^ j) +
          cantorGapScale q * A * ((2 : ℝ) ^ j / 2 ^ depth) := by unfold cantorGapTarget; ring
      _ = _ := by rw [hcancel]
  simp_rw [he]
  have hdiv : (∑ j ∈ Finset.range depth, (2 : ℝ) ^ j / 2 ^ depth) =
      (∑ j ∈ Finset.range depth, (2 : ℝ) ^ j) / 2 ^ depth := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdiv]
  have hfirst : cantorGapScale q * A * (∑ j ∈ Finset.range depth, q ^ j) ≤ (A : ℝ) / 8 := by
    calc
      _ = ((A : ℝ) / 8) * ((∑ j ∈ Finset.range depth, q ^ j) * (1 - q)) := by
        unfold cantorGapScale
        ring
      _ = ((A : ℝ) / 8) * (1 - q ^ depth) := by rw [geom_sum_mul_neg]
      _ ≤ (A : ℝ) / 8 := by nlinarith [pow_nonneg hq0 depth]
  have hsum2 : (∑ j ∈ Finset.range depth, (2 : ℝ) ^ j) = 2 ^ depth - 1 := by
    have h := geom_sum_mul (2 : ℝ) depth
    norm_num at h
    exact h
  have hratio : (∑ j ∈ Finset.range depth, (2 : ℝ) ^ j) / 2 ^ depth ≤ 1 := by
    rw [hsum2]
    exact (div_le_one hp).mpr (by linarith)
  have hscaleA : cantorGapScale q * A ≤ (A : ℝ) / 8 := by
    have hs : cantorGapScale q ≤ 1 / 8 := by unfold cantorGapScale; linarith
    have h := mul_le_mul_of_nonneg_right hs hA
    nlinarith only [h]
  have hsecond := (mul_le_of_le_one_right (mul_nonneg hscale hA) hratio).trans hscaleA
  linarith

theorem geometricCantorGap_mass_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth : ℕ) :
    (cantorGapMass (geometricCantorGap q A depth) depth : ℝ) ≤ (A : ℝ) / 4 := by
  calc
    _ = ∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * (geometricCantorGap q A depth j : ℝ) := by
      simp only [cantorGapMass, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * cantorGapTarget q A depth j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (geometricCantorGap_le hq0 hq1 A depth j) (by positivity)
    _ ≤ _ := cantorGapTarget_weighted_sum_le hq0 hq1 A depth

theorem geometricCantorGap_budget {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {A depth : ℕ}
    (hdepth : 4 * 2 ^ depth ≤ A) :
    2 * (cantorGapMass (geometricCantorGap q A depth) depth + 2 ^ depth) ≤ A := by
  have hmass := geometricCantorGap_mass_le hq0 hq1 A depth
  have hm : 4 * cantorGapMass (geometricCantorGap q A depth) depth ≤ A := by
    exact_mod_cast (show (4 : ℝ) * (cantorGapMass (geometricCantorGap q A depth) depth : ℝ) ≤ A by linarith)
  omega

theorem geometricCantor_retained_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {A depth : ℕ}
    (hdepth : 4 * 2 ^ depth ≤ A) :
    A ≤ 2 * cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) depth :=
  cantor_retained_at_least_half (geometricCantorGap_budget hq0 hq1 hdepth)

theorem cantorGapTarget_baseline_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth j : ℕ) :
    cantorGapScale q * A / (2 : ℝ) ^ depth ≤ cantorGapTarget q A depth j := by
  have hs := (cantorGapScale_pos hq1).le
  have hp : 0 ≤ (q / 2) ^ j := by positivity
  unfold cantorGapTarget
  rw [mul_add, div_eq_mul_inv]
  linarith [mul_nonneg (mul_nonneg hs (Nat.cast_nonneg A)) hp]

theorem geometricCantorGap_lower {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {A depth : ℕ}
    (hsize : 2 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth) (j : ℕ) :
    cantorGapTarget q A depth j / 2 ≤ (geometricCantorGap q A depth j : ℝ) := by
  have hb := cantorGapTarget_baseline_le hq0 hq1 A depth j
  have hf := Nat.lt_floor_add_one (cantorGapTarget q A depth j)
  change cantorGapTarget q A depth j / 2 ≤ (⌊cantorGapTarget q A depth j⌋₊ : ℝ)
  linarith

theorem cantorGapTarget_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth : ℕ) :
    Antitone (cantorGapTarget q A depth) := by
  apply antitone_nat_of_succ_le
  intro j
  have hs := (cantorGapScale_pos hq1).le
  have hp : 0 ≤ (q / 2) ^ j := by positivity
  have hm : (q / 2) ^ (j + 1) ≤ (q / 2) ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right hp (by linarith)
  exact mul_le_mul_of_nonneg_left (add_le_add hm (le_refl _)) (mul_nonneg hs (Nat.cast_nonneg A))

theorem geometricCantorGap_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth : ℕ) :
    Antitone (geometricCantorGap q A depth) :=
  fun _ _ hij => Nat.floor_mono (cantorGapTarget_antitone hq0 hq1 A depth hij)

theorem geometricCantor_span_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A depth : ℕ) :
    cantorSpan (cantorLeafSize A (geometricCantorGap q A depth) depth)
      (geometricCantorGap q A depth) depth ≤ A := by
  apply cantor_span_le_sample
  have h := geometricCantorGap_mass_le hq0 hq1 A depth
  have hm : (cantorGapMass (geometricCantorGap q A depth) depth : ℝ) ≤ A := by
    linarith [Nat.cast_nonneg A (α := ℝ)]
  exact_mod_cast hm

theorem geometricCantor_set_spec {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {A depth : ℕ}
    (hdepth : 4 * 2 ^ depth ≤ A) :
    let K := cantorSet (cantorLeafSize A (geometricCantorGap q A depth) depth)
      (geometricCantorGap q A depth) depth
    K ⊆ Finset.range A ∧ A ≤ 2 * K.card := by
  dsimp only
  constructor
  · exact (cantorSet_subset_span _ _ _).trans
      (Finset.range_mono (geometricCantor_span_le hq0 hq1 A depth))
  · rw [cantorSet_card]
    exact geometricCantor_retained_half hq0 hq1 hdepth

end
end PoetFormal
