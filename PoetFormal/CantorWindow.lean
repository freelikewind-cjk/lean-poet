import PoetFormal.GeometricScaleControl
import PoetFormal.CantorErrorAbsorption

/-! # Level-uniform bounds for the actual geometric clipping schedule -/

namespace PoetFormal
noncomputable section

theorem cantor_child_weight_eq (leaf : ℕ) {depth j : ℕ} (hj : j < depth) :
    cantorCount leaf (depth - (j + 1)) * 2 ^ (j + 1) = cantorCount leaf depth := by
  rw [cantorCount_eq, cantorCount_eq]
  calc
    _ = 2 ^ (depth - (j + 1) + (j + 1)) * leaf := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega)]

theorem geometricCantor_child_weight_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (A depth : ℕ) {j : ℕ} (hj : j < depth) :
    (cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) (depth - (j + 1)) : ℝ) *
      (2 : ℝ) ^ j ≤ A := by
  let leaf := cantorLeafSize A (geometricCantorGap q A depth) depth
  have hc : cantorCount leaf depth ≤ A := by
    have h := geometricCantor_span_le hq0 hq1 A depth
    rw [cantorSpan_eq] at h
    dsimp only [leaf]
    omega
  have he := cantor_child_weight_eq leaf hj
  have hr : (cantorCount leaf (depth - (j + 1)) : ℝ) * (2 : ℝ) ^ (j + 1) ≤ A := by
    exact_mod_cast he.le.trans hc
  rw [pow_succ] at hr
  have hp : 0 ≤ (cantorCount leaf (depth - (j + 1)) : ℝ) * (2 : ℝ) ^ j := by positivity
  change (cantorCount leaf (depth - (j + 1)) : ℝ) * (2 : ℝ) ^ j ≤ A
  nlinarith

theorem geometricCantor_child_scale_ratio {q e : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A depth : ℕ} (hA : 0 < A) (he : (q / 2) ^ e ≤ 2) {j : ℕ} (hj : j < depth) :
    (cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) (depth - (j + 1)) : ℝ) *
      (cantorGapTarget q A depth j) ^ e ≤
      A * (cantorGapScale q * A) ^ e * max 1 ((2 : ℝ) ^ e) := by
  have hpow : 1 ≤ (2 : ℝ) ^ depth := one_le_pow₀ (by norm_num)
  have hb : ((2 : ℝ) ^ depth)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one (by positivity : 0 < (2 : ℝ) ^ depth)).mpr hpow
  exact geometric_scale_child_ratio (div_pos hq0 (by norm_num)) (by linarith)
    (by positivity) hb (mul_pos (cantorGapScale_pos hq1) (by exact_mod_cast hA))
    (by positivity) he j (geometricCantor_child_weight_le hq0.le hq1 A depth hj)

def cantorWindowConstant (q r rt : ℝ) : ℝ :=
  (2 : ℝ) ^ (r / rt) * (cantorGapScale q) ^ (r / rt - r) * max 1 ((2 : ℝ) ^ (r / rt - r))

theorem cantorWindowConstant_pos {q : ℝ} (hq : q < 1) (r rt : ℝ) :
    0 < cantorWindowConstant q r rt := by
  unfold cantorWindowConstant
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (cantorGapScale_pos hq) _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem geometricCantor_child_envelope {q r rt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    {A depth : ℕ} (hA : 0 < A) (hbase : 1 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) {j : ℕ} (hj : j < depth) :
    (cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) (depth - (j + 1)) : ℝ) *
      geometricCantorClipLevel q r rt A depth j ≤
      cantorWindowConstant q r rt * (A : ℝ) ^ (1 + r / rt - r) *
        (cantorGapTarget q A depth j) ^ r := by
  let G := cantorGapTarget q A depth j
  let n := cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) (depth - (j + 1))
  have hG : 1 ≤ G := hbase.trans (cantorGapTarget_baseline_le hq0.le hq1 A depth j)
  have hG0 : 0 < G := by linarith
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hclip : geometricCantorClipLevel q r rt A depth j ≤ (2 : ℝ) ^ (r / rt) * G ^ (r / rt) := by
    unfold geometricCantorClipLevel
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + G) (by linarith : 1 + G ≤ 2 * G) (div_pos hr hrt).le
    rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hG0.le] at h
  have hscale := geometricCantor_child_scale_ratio hq0 hq1 hA he hj
  change (n : ℝ) * G ^ (r / rt - r) ≤ _ at hscale
  have hsplit : G ^ (r / rt) = G ^ (r / rt - r) * G ^ r := by
    rw [← Real.rpow_add hG0]
    congr 1
    ring
  calc
    (n : ℝ) * geometricCantorClipLevel q r rt A depth j ≤ n * ((2 : ℝ) ^ (r / rt) * G ^ (r / rt)) :=
      mul_le_mul_of_nonneg_left hclip (by positivity)
    _ = (2 : ℝ) ^ (r / rt) * ((n : ℝ) * G ^ (r / rt - r)) * G ^ r := by rw [hsplit]; ring
    _ ≤ (2 : ℝ) ^ (r / rt) * (A * (cantorGapScale q * A) ^ (r / rt - r) * max 1 ((2 : ℝ) ^ (r / rt - r))) * G ^ r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) (Real.rpow_nonneg hG0.le r)
    _ = _ := by
      unfold cantorWindowConstant
      rw [Real.mul_rpow (cantorGapScale_pos hq1).le hAr.le]
      rw [show 1 + r / rt - r = 1 + (r / rt - r) by ring, Real.rpow_add hAr, Real.rpow_one]
      ring

theorem cantorGapTarget_step_lower {q : ℝ} (hq1 : q < 1) (A depth j : ℕ) :
    (q / 2) * cantorGapTarget q A depth j ≤ cantorGapTarget q A depth (j + 1) := by
  have hb : 0 ≤ cantorGapScale q * A * ((2 : ℝ) ^ depth)⁻¹ * (1 - q / 2) := by
    have hs := (cantorGapScale_pos hq1).le
    have hq : 0 ≤ 1 - q / 2 := by linarith
    positivity
  unfold cantorGapTarget
  rw [pow_succ]
  nlinarith only [hb]

end
end PoetFormal
