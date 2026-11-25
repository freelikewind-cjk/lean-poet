import PoetFormal.CantorSource

/-! # Uniform control of the scale ratio over all splitting levels

Keeping the level-dependent child size is essential: replacing it by the
root size and all gaps by the smallest gap would impose an unnecessarily
small t range. These inequalities cancel the dyadic factors explicitly.
-/

namespace PoetFormal
noncomputable section

theorem geometric_scale_power_le {s b e : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (he : s ^ e ≤ 2) (j : ℕ) :
    (s ^ j + b) ^ e ≤ max 1 ((2 : ℝ) ^ e) * (2 : ℝ) ^ j := by
  have hp : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hC : 1 ≤ max 1 ((2 : ℝ) ^ e) := le_max_left _ _
  by_cases he0 : 0 ≤ e
  · have hbase : s ^ j + b ≤ 2 := by
      have hpow : s ^ j ≤ 1 := pow_le_one₀ hs.le hs1
      linarith
    have h := Real.rpow_le_rpow (by positivity) hbase he0
    exact h.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by linarith) hp))
  · have h := Real.rpow_le_rpow_of_nonpos (pow_pos hs j)
      (show s ^ j ≤ s ^ j + b by linarith) (le_of_not_ge he0)
    have hpow : (s ^ j) ^ e = (s ^ e) ^ j := by
      rw [← Real.rpow_natCast s j, ← Real.rpow_mul hs.le,
        mul_comm (j : ℝ) e, Real.rpow_mul hs.le, Real.rpow_natCast]
    rw [hpow] at h
    have hb := pow_le_pow_left₀ (Real.rpow_nonneg hs.le e) he j
    exact (h.trans hb).trans (le_mul_of_one_le_left (by positivity) hC)

theorem geometric_scale_child_ratio {s b e R A n : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hR : 0 < R) (hn : 0 ≤ n) (he : s ^ e ≤ 2)
    (j : ℕ) (hsize : n * (2 : ℝ) ^ j ≤ A) :
    n * (R * (s ^ j + b)) ^ e ≤ A * R ^ e * max 1 ((2 : ℝ) ^ e) := by
  rw [Real.mul_rpow hR.le (by positivity)]
  have hscale := geometric_scale_power_le hs hs1 hb0 hb1 he j
  have hRpow := (Real.rpow_pos_of_pos hR e).le
  have hC : 0 ≤ max 1 ((2 : ℝ) ^ e) := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  calc
    n * (R ^ e * (s ^ j + b) ^ e) ≤ n * (R ^ e * (max 1 ((2 : ℝ) ^ e) * (2 : ℝ) ^ j)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hRpow) hn
    _ = (n * (2 : ℝ) ^ j) * R ^ e * max 1 ((2 : ℝ) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hRpow) hC

theorem harmonic_geometric_power_le {γ a r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : 0 ≤ a) (hr : r = γ * (1 + a)) :
    (cantorGeometricRatio γ / 2) ^ (a - r) ≤ 2 := by
  have hratio : cantorGeometricRatio γ / 2 = (2 : ℝ) ^ (-1 / γ) := by
    have h := cantorGeometricRatio_power γ 1
    simpa only [pow_one, Nat.cast_one] using h
  rw [hratio, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (-1 / γ) * (a - r) ≤ 1 := by
    rw [hr]
    have heq : (-1 / γ) * (a - γ * (1 + a)) = 1 - a * (1 - γ) / γ := by
      field_simp
      ring
    rw [heq]
    have hnonneg := div_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 - γ)) hγ0.le
    linarith
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp

theorem harmonic_window_exponent {γ a r : ℝ} (hγ : γ ≠ 0) (hr : r = γ * (1 + a)) :
    r - 1 - a = r * (γ - 1) / γ := by
  rw [hr]
  field_simp
  ring

end
end PoetFormal
