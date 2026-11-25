import PoetFormal.Concentration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Real

noncomputable section
namespace PoetFormal

/-- An explicit absolute-in-dimension threshold constant for a fixed tail scale. -/
def thresholdRateConstant (K : ℝ) : ℝ :=
  2 * (72 * centeredPsi1Scale (K ^ 2) + 5184 * (K / sqrt (log 2)) ^ 2)

theorem thresholdRateConstant_pos {K : ℝ} (hK : 0 < K) :
    0 < thresholdRateConstant K := by
  have := centeredPsi1Scale_pos (sq_pos_of_pos hK)
  unfold thresholdRateConstant
  positivity

/-- In the small log-dimension/sample-size regime, the extra centering and
linear Bernstein terms fit inside a constant times the square-root rate. -/
theorem deviation_radius_le_sqrt {n : ℕ} (hn : 0 < n) {K u : ℝ}
    (hK : 0 < K) (hu : 0 ≤ u) (hun : u / (n : ℝ) ≤ 1) :
    2 * (deviationScale n (centeredPsi1Scale (K ^ 2)) u +
      (deviationScale n (K / sqrt (log 2)) u) ^ 2) ≤
      thresholdRateConstant K * sqrt (u / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ u / (n : ℝ) := div_nonneg hu hnR.le
  have hroot := sqrt_nonneg (u / (n : ℝ))
  have hroot1 : sqrt (u / (n : ℝ)) ≤ 1 := sqrt_le_one.mpr hun
  have hsq := sq_sqrt ha
  have haRoot : u / (n : ℝ) ≤ sqrt (u / (n : ℝ)) := by nlinarith
  let z := 8 * sqrt (u / (n : ℝ)) + 64 * u / (n : ℝ)
  have hz : z ≤ 72 * sqrt (u / (n : ℝ)) := by
    dsimp [z]
    rw [mul_div_assoc]
    linarith
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz2 : z ^ 2 ≤ 5184 * sqrt (u / (n : ℝ)) := by
    calc
      _ ≤ (72 * sqrt (u / (n : ℝ))) ^ 2 := pow_le_pow_left₀ hz0 hz 2
      _ = 5184 * (u / (n : ℝ)) := by rw [mul_pow, hsq]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left haRoot (by norm_num)
  have hB := (centeredPsi1Scale_pos (sq_pos_of_pos hK)).le
  have h1 := mul_le_mul_of_nonneg_left hz hB
  have h2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg (K / sqrt (log 2)))
  change 2 * (centeredPsi1Scale (K ^ 2) * z + ((K / sqrt (log 2)) * z) ^ 2) ≤ _
  unfold thresholdRateConstant
  rw [mul_pow]
  nlinarith

theorem logarithmic_failure_le {p : ℕ} (hp : 1 ≤ p) :
    2 * ((p : ℝ) ^ 2 + p) * exp (-(4 * log (p : ℝ))) ≤ 4 / (p : ℝ) ^ 2 := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have he : exp (-(4 * log (p : ℝ))) = ((p : ℝ) ^ 4)⁻¹ := by
    rw [exp_neg, ← show log ((p : ℝ) ^ 4) = 4 * log (p : ℝ) by rw [log_pow]; norm_num,
      exp_log (pow_pos hp0 4)]
  rw [he]
  apply (le_div_iff₀ (pow_pos hp0 2)).mpr
  have hpne := ne_of_gt hp0
  field_simp
  nlinarith [sq_nonneg ((p : ℝ) - 1)]

theorem sqrt_four_log_ratio (n p : ℕ) :
    sqrt (4 * log (p : ℝ) / (n : ℝ)) = 2 * sqrt (log (p : ℝ) / (n : ℝ)) := by
  rw [mul_div_assoc, sqrt_mul (by norm_num)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- The square-root formulation is exactly the paper's real-power rate. -/
theorem threshold_power_rate {a C q m : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) :
    3 * ((C * sqrt a) ^ (1 - q) * m) =
      (3 * C ^ (1 - q)) * (m * a ^ ((1 - q) / 2)) := by
  rw [mul_rpow hC (sqrt_nonneg a), sqrt_eq_rpow, ← rpow_mul ha]
  rw [show (1 / 2 : ℝ) * (1 - q) = (1 - q) / 2 by ring]
  ring

end PoetFormal
