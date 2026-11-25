import PoetFormal.OuterConfidenceTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Eventual validity of the rounded-block sample gate

The block length is the actual rounded construction used in the probability
theorem. This file does not assert a tail-prefactor bridge for products.
-/

open Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

theorem outerLogBlock_power_upper {r L H m : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (hH : 1 ≤ H) (hm : 0 ≤ m) :
    (outerLogBlock r L H : ℝ) ^ m ≤ 2 ^ m * L ^ (m / r) * H ^ (m / r) := by
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (outerLogBlock_upper hr hL hH) hm
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ L * H), show (1 / r) * m = m / r by ring,
    Real.mul_rpow (by positivity : 0 ≤ L) (by positivity : 0 ≤ H)] at h
  simpa only [mul_assoc] using h

theorem outerLogBlock_gate_eventually {N : ℕ → ℕ} {y : ℕ → ℝ} {r L m β : ℝ}
    (hN : Tendsto N atTop atTop) (hr : 0 < r) (hL : 1 ≤ L) (hm : 0 < m)
    (hβ : 0 < β) (hgap : 2 * m * β < r)
    (hy : y =o[atTop] (fun n => (N n : ℝ) ^ β))
    (hy1 : ∀ᶠ n in atTop, 1 ≤ y n) :
    ∀ᶠ n in atTop,
      2 * (outerLogBlock r L (y n + Real.log (N n)) : ℝ) ^ m ≤ Real.sqrt (N n) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  have hlog := (isLittleO_log_rpow_atTop hβ).comp_tendsto ht
  have hH := hy.add hlog
  have he : β * (m / r) < (1 / 2 : ℝ) := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hr).mpr
    nlinarith only [hgap]
  let e := β * (m / r)
  let K := 2 * 2 ^ m * L ^ (m / r)
  have hδ : 0 < 1 / 2 - e := by dsimp [e]; linarith
  have ht0 : Tendsto (fun n => K * (N n : ℝ) ^ (-(1 / 2 - e))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hδ).comp ht).const_mul K
  filter_upwards [hN.eventually (eventually_ge_atTop 1), hy1, hH.eventuallyLE,
    ht0.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn hy' hH' ht'
  have hn0 : (0 : ℝ) < N n := by exact_mod_cast (show 0 < N n by omega)
  have hln := Real.log_nonneg (show (1 : ℝ) ≤ N n by exact_mod_cast hn)
  have hH1 : 1 ≤ y n + Real.log (N n) := by linarith
  have hHle : y n + Real.log (N n) ≤ (N n : ℝ) ^ β := by
    simpa only [Real.norm_eq_abs, Pi.add_apply, Function.comp_def,
      abs_of_nonneg (show 0 ≤ y n + Real.log (N n) by linarith),
      abs_of_nonneg (Real.rpow_nonneg hn0.le β)] using hH'
  have hu := outerLogBlock_power_upper hr hL hH1 hm.le
  have hp := Real.rpow_le_rpow (show 0 ≤ y n + Real.log (N n) by linarith)
    hHle (div_pos hm hr).le
  rw [← Real.rpow_mul hn0.le] at hp
  have hprod := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 ^ m * L ^ (m / r) by positivity)
  have hbound : 2 * (outerLogBlock r L (y n + Real.log (N n)) : ℝ) ^ m ≤ K * (N n : ℝ) ^ e := by
    dsimp only [K, e]
    nlinarith only [hu, hprod]
  apply hbound.trans
  have heq : K * (N n : ℝ) ^ e =
      (K * (N n : ℝ) ^ (-(1 / 2 - e))) * Real.sqrt (N n) := by
    have hpow : (N n : ℝ) ^ (-(1 / 2 - e)) * (N n : ℝ) ^ (1 / 2 : ℝ) = (N n : ℝ) ^ e := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    rw [Real.sqrt_eq_rpow]
    calc
      _ = K * ((N n : ℝ) ^ (-(1 / 2 - e)) * (N n : ℝ) ^ (1 / 2 : ℝ)) := congrArg (K * ·) hpow.symm
      _ = _ := (mul_assoc _ _ _).symm
  rw [heq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' (Real.sqrt_nonneg (N n : ℝ))

/-- The exponent used in POET Theorem 3.1, including its final +1. -/
def poetDimensionExponent (ru rf rm : ℝ) : ℝ := (3 / ru + (3 / 2) / rf + 1 / rm + 1)⁻¹

/-- A deliberately slower common exponent for products of at most four
coordinates. The probabilistic product-tail bridge is a separate obligation. -/
def poetProductTailExponent (ru rf : ℝ) : ℝ := (4 / ru + 4 / rf + 1)⁻¹

theorem poetProductTailExponent_pos {ru rf : ℝ} (hu : 0 < ru) (hf : 0 < rf) :
    0 < poetProductTailExponent ru rf := by unfold poetProductTailExponent; positivity

theorem poetDimensionExponent_pos {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    0 < poetDimensionExponent ru rf rm := by unfold poetDimensionExponent; positivity

theorem poet_product_scale_positive {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    0 < 1 + rm / poetProductTailExponent ru rf - rm := by
  have ha : 0 < 4 / ru + 4 / rf := by positivity
  simp only [poetProductTailExponent, div_inv_eq_mul]
  nlinarith only [mul_pos hm ha]

theorem poet_original_growth_margin {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    2 * (1 + rm / poetProductTailExponent ru rf) * (poetDimensionExponent ru rf rm / 6) < rm := by
  have hden : 0 < 3 / ru + (3 / 2) / rf + 1 / rm + 1 := by positivity
  have hru : 0 < 1 / ru := by positivity
  have hrf : 0 < 1 / rf := by positivity
  have hcancel : rm * (1 / rm) = 1 := by field_simp
  simp only [poetProductTailExponent, poetDimensionExponent, div_inv_eq_mul]
  have heq : 2 * (1 + rm * (4 / ru + 4 / rf + 1)) *
      ((3 / ru + (3 / 2) / rf + 1 / rm + 1)⁻¹ / 6) =
      (1 + rm * (4 / ru + 4 / rf + 1)) / (3 * (3 / ru + (3 / 2) / rf + 1 / rm + 1)) := by
    field_simp
    ring
  rw [heq, div_lt_iff₀ (by positivity : 0 < 3 * (3 / ru + (3 / 2) / rf + 1 / rm + 1))]
  simp only [div_eq_mul_inv] at *
  nlinarith only [mul_pos hm hru, mul_pos hm hrf, hm, hcancel]

end
end PoetFormal
