import PoetFormal.CantorPolynomialBudgets
import PoetFormal.CantorAmplitudeSums

/-! # Square-root envelopes retaining common exponential decay -/

namespace PoetFormal
noncomputable section

theorem sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  apply (Real.sqrt_eq_iff_eq_sq (Real.exp_pos x).le (Real.exp_pos (x / 2)).le).mpr
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem sqrt_quadratic_exp {a n W : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hW : 0 ≤ W) (E : ℝ) :
    Real.sqrt (a * n ^ 2 * W * Real.exp (-E)) =
      Real.sqrt a * n * Real.sqrt W * Real.exp (-E / 2) := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ a * n ^ 2 * W), sqrt_exp_half,
    Real.sqrt_mul (by positivity : 0 ≤ a * n ^ 2), Real.sqrt_mul ha, Real.sqrt_sq hn]

theorem sqrt_clip_variance_le {U D : ℝ} (hU : 1 ≤ U) (hD : 0 ≤ D) :
    Real.sqrt (U * D + U ^ 2) ≤ U * Real.sqrt (D + 1) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ D + 1)]
    have hu : U ≤ U ^ 2 := by nlinarith only [hU]
    have hd := mul_le_mul_of_nonneg_right hu hD
    nlinarith only [hd]

def cantorPieceAmplitudeCoefficient (q r ct rt : ℝ) : ℝ :=
  Real.sqrt 8 * Real.sqrt (tailL4Budget ct rt + 1) * (1 + 2 * cantorGapScale q) ^ (r / rt)

def cantorChangeAmplitudeCoefficient (r ct rt : ℝ) : ℝ :=
  4 * Real.sqrt (tailL4Budget ct rt) * (5 : ℝ) ^ (r / rt / 2)

def cantorChangeCommonDecay (q r ct : ℝ) (B : ℕ) : ℝ :=
  ct * ((cantorGapScale q) ^ 2 * B / 2) ^ r / 8

theorem sqrt_cantorPieceVariance_le {q r rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hrt : 0 < rt) (c ct : ℝ) {A B : ℕ} (hA : 1 ≤ A) :
    Real.sqrt (cantorPieceVariance q c r ct rt A B) ≤
      Real.sqrt (cantorSourceVariance c r ct rt) * (A : ℝ) ^ (1 / 2 : ℝ) +
      cantorPieceAmplitudeCoefficient q r ct rt * (A : ℝ) ^ (1 + r / rt) *
        Real.exp (-cantorScaleDecay q c r ct B / 2) := by
  let U := cantorRootEnvelope q r rt A
  let D := tailL4Budget ct rt
  let V := cantorSourceVariance c r ct rt
  let E := cantorScaleDecay q c r ct B
  have hAr : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hρ := (cantorGapScale_pos hq).le
  have hD : 0 ≤ D := tailL4Budget_nonneg ct rt
  have hV : 0 ≤ V := cantorSourceVariance_nonneg c r ct rt
  have hU : 1 ≤ U := Real.one_le_rpow (by
    have hm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ) hAr.le
    linarith)
    (div_pos hr hrt).le
  have hclip := sqrt_clip_variance_le hU hD
  have hpoly := cantorRootEnvelope_polynomial hq hr hrt hA
  have hsplit := sqrt_add_le_sum_sqrt (mul_nonneg hAr.le hV)
    (show 0 ≤ 8 * (A : ℝ) ^ 2 * (U * D + U ^ 2) * Real.exp (-E) by positivity)
  change Real.sqrt (cantorPieceVariance q c r ct rt A B) ≤ _ at hsplit
  apply hsplit.trans
  rw [Real.sqrt_mul hAr.le, sqrt_quadratic_exp (by norm_num) hAr.le (by positivity) E]
  calc
    _ ≤ Real.sqrt (A : ℝ) * Real.sqrt V +
        Real.sqrt 8 * A * (U * Real.sqrt (D + 1)) * Real.exp (-E / 2) := by gcongr
    _ ≤ Real.sqrt (A : ℝ) * Real.sqrt V +
        Real.sqrt 8 * A * (((1 + 2 * cantorGapScale q) ^ (r / rt) * (A : ℝ) ^ (r / rt)) *
          Real.sqrt (D + 1)) * Real.exp (-E / 2) := by gcongr
    _ = _ := by
      unfold cantorPieceAmplitudeCoefficient
      rw [Real.sqrt_eq_rpow, Real.rpow_add hAr, Real.rpow_one]
      dsimp only [V, D, E]
      ring

theorem sqrt_cantorChangeVariance_le {q r ct rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt) {n B : ℕ} (hn : 1 ≤ n)
    (hsize : cantorGapScale q * B / 2 ≤ (n : ℝ)) :
    Real.sqrt (cantorChangeVariance q r ct rt n) ≤
      cantorChangeAmplitudeCoefficient r ct rt * (n : ℝ) ^ (1 + r / rt / 2) *
        Real.exp (-cantorChangeCommonDecay q r ct B) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hρ := cantorGapScale_pos hq
  have hD := tailL4Budget_nonneg ct rt
  have hhalf : 0 ≤ r / rt / 2 := by positivity
  have hroot : Real.sqrt ((1 + 4 * (n : ℝ)) ^ (r / rt)) =
      (1 + 4 * (n : ℝ)) ^ (r / rt / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + 4 * (n : ℝ))]
    congr 1
    ring
  have hpoly : (1 + 4 * (n : ℝ)) ^ (r / rt / 2) ≤
      (5 : ℝ) ^ (r / rt / 2) * (n : ℝ) ^ (r / rt / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hhalf
  have hdecay : cantorChangeCommonDecay q r ct B ≤ ct * (1 + cantorGapScale q * n) ^ r / 8 := by
    unfold cantorChangeCommonDecay
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hct.le
    apply Real.rpow_le_rpow (by positivity) _ hr.le
    have hm := mul_le_mul_of_nonneg_left hsize hρ.le
    nlinarith only [hm]
  have heq : Real.sqrt (cantorChangeVariance q r ct rt n) =
      4 * n * (1 + 4 * (n : ℝ)) ^ (r / rt / 2) * Real.sqrt (tailL4Budget ct rt) *
        Real.exp (-ct * (1 + cantorGapScale q * n) ^ r / 8) := by
    have h := sqrt_quadratic_exp (by norm_num : (0 : ℝ) ≤ 16) hn0.le
      (show 0 ≤ (1 + 4 * (n : ℝ)) ^ (r / rt) * tailL4Budget ct rt by positivity)
      (ct * (1 + cantorGapScale q * n) ^ r / 4)
    rw [Real.sqrt_mul (by positivity : 0 ≤ (1 + 4 * (n : ℝ)) ^ (r / rt)), hroot] at h
    rw [show Real.sqrt (16 : ℝ) = 4 from
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
      show -(ct * (1 + cantorGapScale q * n) ^ r / 4) / 2 =
        -ct * (1 + cantorGapScale q * n) ^ r / 8 by ring] at h
    have hleft : cantorChangeVariance q r ct rt n =
        16 * (n : ℝ) ^ 2 * ((1 + 4 * (n : ℝ)) ^ (r / rt) * tailL4Budget ct rt) *
          Real.exp (-(ct * (1 + cantorGapScale q * n) ^ r / 4)) := by
      unfold cantorChangeVariance
      rw [show -ct * (1 + cantorGapScale q * n) ^ r / 4 =
        -(ct * (1 + cantorGapScale q * n) ^ r / 4) by ring]
      ring
    rw [← hleft] at h
    exact h.trans (by ring)
  rw [heq]
  calc
    _ ≤ 4 * n * ((5 : ℝ) ^ (r / rt / 2) * (n : ℝ) ^ (r / rt / 2)) *
        Real.sqrt (tailL4Budget ct rt) * Real.exp (-cantorChangeCommonDecay q r ct B) := by
      gcongr
      linarith only [hdecay]
    _ = _ := by
      unfold cantorChangeAmplitudeCoefficient
      rw [Real.rpow_add hn0, Real.rpow_one]
      ring

end
end PoetFormal
