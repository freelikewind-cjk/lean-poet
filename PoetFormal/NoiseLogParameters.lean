import PoetFormal.NoiseMomentOptimization

/-! # Actual logarithmic parameters for the whole-window noise bound -/
namespace PoetFormal
noncomputable section

def noiseLogHeight (m : ℕ) : ℝ := 1 + Real.log (m : ℝ)
def noiseLogOrder (H : ℝ) : ℕ := ⌈8 * H⌉₊
def noiseLogLaplace (k : ℕ) : ℝ := Real.log (k : ℝ) / 2
def noiseGapMultiplier (c : ℝ) : ℝ := max 1 (64 / c)
def noiseLogBlock (c r H : ℝ) : ℕ := outerLogBlock (r / 2) (noiseGapMultiplier c) H

theorem noiseLogHeight_one_le {m : ℕ} (hm : 1 ≤ m) : 1 ≤ noiseLogHeight m := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  dsimp only [noiseLogHeight]
  linarith

theorem noiseLogOrder_bounds {H : ℝ} (hH : 1 ≤ H) :
    8 * H ≤ (noiseLogOrder H : ℝ) ∧ (noiseLogOrder H : ℝ) ≤ 9 * H := by
  constructor
  · exact Nat.le_ceil _
  · have h := (Nat.ceil_lt_add_one (show 0 ≤ 8 * H by linarith)).le
    change (⌈8 * H⌉₊ : ℝ) ≤ _
    linarith

theorem noiseLogOrder_two_le {H : ℝ} (hH : 1 ≤ H) : 2 ≤ noiseLogOrder H := by
  have h := (noiseLogOrder_bounds hH).1
  have hh : (2 : ℝ) ≤ noiseLogOrder H := by linarith
  exact_mod_cast hh

theorem noiseLogLaplace_pos {k : ℕ} (hk : 2 ≤ k) : 0 < noiseLogLaplace k := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  exact half_pos (Real.log_pos hkR)

theorem noiseLogLaplace_exp {k : ℕ} (hk : 0 < k) :
    Real.exp (noiseLogLaplace k) = Real.sqrt (k : ℝ) := by
  rw [noiseLogLaplace,Real.exp_half,Real.exp_log (by exact_mod_cast hk : (0 : ℝ) < k)]

theorem noise_log_radius_one_le {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ noiseMomentRadius k (noiseLogLaplace k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl := noiseLogLaplace_pos hk
  have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
  have hh := Real.log_le_sub_one_of_pos hkR
  unfold noiseMomentRadius
  apply (le_div_iff₀ hl).mpr
  dsimp only [noiseLogLaplace]
  nlinarith [mul_le_mul_of_nonneg_right he hkR.le]

theorem noise_log_mean_gate {v : ℝ} (hv : 0 ≤ v) {k : ℕ} (hk : 0 < k)
    (hv2 : v ^ 2 ≤ (k : ℝ)) : (Real.exp (noiseLogLaplace k) - 1) * v ≤ k := by
  rw [noiseLogLaplace_exp hk]
  have hs := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hroot := Real.sqrt_nonneg (k : ℝ)
  have hvroot : v ≤ Real.sqrt (k : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hvroot hroot]

theorem noiseGapMultiplier_one_le (c : ℝ) : 1 ≤ noiseGapMultiplier c := le_max_left _ _

theorem noiseGapMultiplier_square {c : ℝ} (hc : 0 < c) :
    64 ≤ c * noiseGapMultiplier c ^ 2 := by
  have hL := noiseGapMultiplier_one_le c
  have h := (div_le_iff₀ hc).mp (le_max_right 1 (64 / c))
  change 64 ≤ noiseGapMultiplier c * c at h
  nlinarith [mul_nonneg hc.le (show 0 ≤ noiseGapMultiplier c * (noiseGapMultiplier c - 1) by positivity)]

theorem noiseLogBlock_pos {c r H : ℝ} (hr : 0 < r) (hH : 1 ≤ H) :
    0 < noiseLogBlock c r H := outerLogBlock_pos (half_pos hr) (noiseGapMultiplier_one_le c) hH

theorem noiseLogBlock_gap {c r H : ℝ} (hc : 0 < c) (hr : 0 < r) (hH : 1 ≤ H) :
    64 * H ^ 2 ≤ c * (noiseLogBlock c r H : ℝ) ^ r := by
  have h := outerLogBlock_power_lower (half_pos hr) (noiseGapMultiplier_one_le c) hH
  have hL := noiseGapMultiplier_one_le c
  have hpow := pow_le_pow_left₀ (show 0 ≤ noiseGapMultiplier c * H by positivity) h 2
  have he : ((noiseLogBlock c r H : ℝ) ^ (r / 2)) ^ 2 = (noiseLogBlock c r H : ℝ) ^ r := by
    rw [← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  change (noiseGapMultiplier c * H) ^ 2 ≤ ((noiseLogBlock c r H : ℝ) ^ (r / 2)) ^ 2 at hpow
  rw [he] at hpow
  have h₁ := mul_le_mul_of_nonneg_left hpow hc.le
  have h₂ := mul_le_mul_of_nonneg_right (noiseGapMultiplier_square hc) (sq_nonneg H)
  nlinarith only [h₁,h₂]

theorem square_dimension_le_exp_height {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ 2 ≤ Real.exp (2 * noiseLogHeight m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    (m : ℝ) ^ 2 = Real.exp (2 * Real.log (m : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hmR]
    _ ≤ _ := Real.exp_le_exp.mpr (by unfold noiseLogHeight; linarith)

end
end PoetFormal
