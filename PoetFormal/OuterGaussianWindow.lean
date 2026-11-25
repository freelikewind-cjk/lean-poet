import PoetFormal.OuterBlockChoice

/-! # Gaussian radius, remainder and variance-window comparisons -/

namespace PoetFormal
noncomputable section

def outerGaussianRadius (N : ℕ) (y : ℝ) : ℝ := Real.sqrt N * Real.sqrt y

theorem outerGaussianRadius_one_le {N : ℕ} {y : ℝ} (hN : 1 ≤ N) (hy : 1 ≤ y) :
    1 ≤ outerGaussianRadius N y := by
  have hn : 1 ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hy' : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  dsimp only [outerGaussianRadius]
  nlinarith

theorem outerGaussianRadius_sq {N : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    outerGaussianRadius N y ^ 2 = N * y := by
  rw [outerGaussianRadius, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hy]

theorem outer_scale_radius_le {A N : ℕ} {r m y : ℝ}
    (hA : 0 < A) (hy : 1 ≤ y) (hY : y ≤ (A : ℝ) ^ r)
    (hsize : (A : ℝ) ^ m ≤ Real.sqrt N) :
    (A : ℝ) ^ (m - r) * outerGaussianRadius N y ≤ N := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hy' := (Real.sqrt_le_self_iff.mpr (Or.inr hy)).trans hY
  have hp := mul_le_mul_of_nonneg_left hy' (Real.rpow_nonneg hA0.le (m - r))
  rw [← Real.rpow_add hA0, sub_add_cancel] at hp
  have h := mul_le_mul_of_nonneg_left (hp.trans hsize) (Real.sqrt_nonneg (N : ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg N)] at h
  simpa only [outerGaussianRadius, mul_left_comm] using h

theorem outer_gaussian_exponent_le {A N : ℕ} {r m y V C : ℝ}
    (hA : 0 < A) (hN : 1 ≤ N) (hy : 1 ≤ y) (hV : 0 < V) (hC : 0 ≤ C)
    (hY : y ≤ (A : ℝ) ^ r) (hsize : (A : ℝ) ^ m ≤ Real.sqrt N) :
    Real.exp (-outerGaussianRadius N y ^ 2 /
      (8 * V * N + 4 * C * (A : ℝ) ^ (m - r) * outerGaussianRadius N y)) ≤
      Real.exp (-y / (8 * V + 4 * C)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 ≤ outerGaussianRadius N y := le_trans (by norm_num) (outerGaussianRadius_one_le hN hy)
  have hd : 0 < 8 * V * N + 4 * C * (A : ℝ) ^ (m - r) * outerGaussianRadius N y := by positivity
  have hD : 0 < 8 * V + 4 * C := by positivity
  have hb := mul_le_mul_of_nonneg_left (outer_scale_radius_le hA hy hY hsize)
    (show 0 ≤ 4 * C by positivity)
  have hden : 8 * V * N + 4 * C * (A : ℝ) ^ (m - r) * outerGaussianRadius N y ≤
      (8 * V + 4 * C) * N := by nlinarith only [hb]
  have h := div_le_div_of_nonneg_left (sq_nonneg (outerGaussianRadius N y)) hd hden
  have he : outerGaussianRadius N y ^ 2 / ((8 * V + 4 * C) * N) = y / (8 * V + 4 * C) := by
    rw [outerGaussianRadius_sq (by linarith : 0 ≤ y)]
    field_simp
  rw [he] at h
  apply Real.exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg h

theorem outer_remainder_bias_le {A N : ℕ} {m K D d r y : ℝ}
    (hN : 1 ≤ N) (hy : 1 ≤ y) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsize : (A : ℝ) ^ m ≤ Real.sqrt N)
    (hclip : 2 * (y + Real.log N) ≤ d * (A : ℝ) ^ r) :
    2 * outerGaussianRadius N y + 4 * K * (A : ℝ) ^ m +
      N * (2 * D * Real.exp (-d * (A : ℝ) ^ r / 2)) ≤
      (2 + 4 * K + 2 * D) * outerGaussianRadius N y := by
  have hcl := (outer_clipping_losses_absorbed hN (show 0 ≤ y by linarith) hclip).1
  have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx := outerGaussianRadius_one_le hN hy
  have hy' : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hn : Real.sqrt N ≤ outerGaussianRadius N y := by
    dsimp only [outerGaussianRadius]
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hrem := mul_le_mul_of_nonneg_left (hsize.trans hn) (show 0 ≤ 4 * K by positivity)
  have hb := mul_le_mul_of_nonneg_left (hcl.trans he) (show 0 ≤ 2 * D by positivity)
  have hDx := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * D by positivity)
  nlinarith only [hrem, hb, hDx]

theorem outer_polynomial_loss_le {A N : ℕ} {m K y : ℝ}
    (hN : 1 ≤ N) (hy : 1 ≤ y) (hK : 0 ≤ K)
    (hsize : (A : ℝ) ^ m ≤ Real.sqrt N) :
    32 * K * (N : ℝ) ^ 2 * (A : ℝ) ^ m / outerGaussianRadius N y + 8 * N ≤
      (32 * K + 8) * (N : ℝ) ^ 3 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hAn := hsize.trans (Real.sqrt_le_self_iff.mpr (Or.inr hN'))
  have hx := outerGaussianRadius_one_le hN hy
  have hp0 : 0 ≤ 32 * K * (N : ℝ) ^ 2 * (A : ℝ) ^ m := by positivity
  have hd : 32 * K * (N : ℝ) ^ 2 * (A : ℝ) ^ m / outerGaussianRadius N y ≤
      32 * K * (N : ℝ) ^ 2 * (A : ℝ) ^ m := div_le_self hp0 hx
  have hp := mul_le_mul_of_nonneg_left hAn (show 0 ≤ 32 * K * (N : ℝ) ^ 2 by positivity)
  have hn3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    nlinarith only [hN', sq_nonneg ((N : ℝ) - 1), mul_nonneg (show 0 ≤ (N : ℝ) - 1 by linarith) (sq_nonneg (N : ℝ))]
  nlinarith only [hd, hp, hn3]

theorem outer_sample_gate {A N : ℕ} {m : ℝ} (hA : 0 < A) (hm : 1 ≤ m)
    (hsize : 2 * (A : ℝ) ^ m ≤ Real.sqrt N) : 2 * A ≤ N := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hp : (A : ℝ) ≤ (A : ℝ) ^ m := by simpa using Real.rpow_le_rpow_of_exponent_le hA' hm
  have hN' : (1 : ℝ) ≤ N := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hn := Real.sqrt_le_self_iff.mpr (Or.inr hN')
  have h : 2 * (A : ℝ) ≤ N := by linarith
  exact_mod_cast h

end
end PoetFormal
