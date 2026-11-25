import PoetFormal.CantorWindow

/-! # The terminal-block parameter window, with its original power -/

namespace PoetFormal
noncomputable section

theorem cantorLeafSize_le_real (A depth : ℕ) (gap : ℕ → ℕ) :
    (cantorLeafSize A gap depth : ℝ) ≤ (A : ℝ) / (2 : ℝ) ^ depth := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ depth)).mpr
  have h : cantorLeafSize A gap depth * 2 ^ depth ≤ A := by
    unfold cantorLeafSize
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  exact_mod_cast h

theorem cantorGapTarget_leaf_upper {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (A depth : ℕ) :
    cantorGapTarget q A depth depth ≤ 2 * cantorGapScale q * ((A : ℝ) / (2 : ℝ) ^ depth) := by
  have hpow : (q / 2) ^ depth ≤ ((2 : ℝ) ^ depth)⁻¹ := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ q / 2)
      (by linarith : q / 2 ≤ (2 : ℝ)⁻¹) depth
    simpa only [inv_pow] using h
  have hρ := (cantorGapScale_pos hq1).le
  unfold cantorGapTarget
  calc
    _ ≤ cantorGapScale q * A * (((2 : ℝ) ^ depth)⁻¹ + ((2 : ℝ) ^ depth)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow (le_refl _)) (mul_nonneg hρ (Nat.cast_nonneg A))
    _ = _ := by ring

def cantorLeafWindowConstant (q r rt : ℝ) : ℝ := 2 * (4 * cantorGapScale q) ^ (r / rt)

theorem cantorLeafWindowConstant_pos {q : ℝ} (hq : q < 1) (r rt : ℝ) :
    0 < cantorLeafWindowConstant q r rt := by
  have hρ := cantorGapScale_pos hq
  unfold cantorLeafWindowConstant
  positivity

theorem geometricCantor_leaf_envelope {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    {A depth : ℕ} (hA : 0 < A)
    (hbase : 1 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth) :
    (cantorLeafSize A (geometricCantorGap q A depth) depth : ℝ) *
      (2 * geometricCantorClipLevel q r rt A depth depth) ≤
      cantorLeafWindowConstant q r rt * ((A : ℝ) / (2 : ℝ) ^ depth) ^ (1 + r / rt) := by
  let R : ℝ := A / (2 : ℝ) ^ depth
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ := cantorGapScale_pos hq1
  have hbase' : 1 ≤ cantorGapScale q * R := by simpa only [R, mul_div_assoc] using hbase
  have hu := cantorGapTarget_leaf_upper hq0 hq1 A depth
  have hclip : geometricCantorClipLevel q r rt A depth depth ≤
      (4 * cantorGapScale q) ^ (r / rt) * R ^ (r / rt) := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 4 * cantorGapScale q) hR.le]
    apply Real.rpow_le_rpow
    · linarith [cantorGapTarget_nonneg hq0 hq1 A depth depth]
    · change cantorGapTarget q A depth depth ≤ 2 * cantorGapScale q * R at hu
      nlinarith only [hbase', hu]
    · exact (div_pos hr hrt).le
  have hn := cantorLeafSize_le_real A depth (geometricCantorGap q A depth)
  have hp := geometricCantorClipLevel_pos hq0 hq1 r rt A depth depth
  calc
    _ ≤ R * (2 * geometricCantorClipLevel q r rt A depth depth) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ R * (2 * ((4 * cantorGapScale q) ^ (r / rt) * R ^ (r / rt))) := by gcongr
    _ = _ := by
      change _ = cantorLeafWindowConstant q r rt * R ^ (1 + r / rt)
      rw [Real.rpow_add hR, Real.rpow_one]
      unfold cantorLeafWindowConstant
      ring

theorem reciprocal_scale_window {C R b t : ℝ} (hC : 0 < C) (hR : 0 < R)
    (ht : |t| ≤ C⁻¹ * (R⁻¹) ^ b) : |t| * (C * R ^ b) ≤ 1 := by
  have hp := Real.rpow_pos_of_pos hR b
  calc
    _ ≤ (C⁻¹ * (R⁻¹) ^ b) * (C * R ^ b) :=
      mul_le_mul_of_nonneg_right ht (mul_pos hC hp).le
    _ = 1 := by
      rw [Real.inv_rpow hR.le]
      calc
        _ = (C⁻¹ * C) * ((R ^ b)⁻¹ * R ^ b) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hC.ne', inv_mul_cancel₀ hp.ne', mul_one]

theorem geometricCantor_leaf_window {q r rt t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    {A depth : ℕ} (hA : 0 < A)
    (hbase : 1 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth)
    (ht : |t| ≤ (cantorLeafWindowConstant q r rt)⁻¹ *
      ((2 : ℝ) ^ depth / A) ^ (1 + r / rt)) :
    |t| * (cantorLeafSize A (geometricCantorGap q A depth) depth *
      (2 * geometricCantorClipLevel q r rt A depth depth)) ≤ 1 := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hR : (0 : ℝ) < A / (2 : ℝ) ^ depth := by positivity
  have hw := reciprocal_scale_window (cantorLeafWindowConstant_pos hq1 r rt) hR
    (b := 1 + r / rt) (t := t) (by simpa only [inv_div] using ht)
  exact (mul_le_mul_of_nonneg_left
    (geometricCantor_leaf_envelope hq0 hq1 hr hrt hA hbase) (abs_nonneg t)).trans hw

theorem harmonic_leaf_exponent {γ a r : ℝ} (hγ : γ ≠ 0) (hr : r = γ * (1 + a)) :
    1 + a = r / γ := by
  rw [hr, mul_div_cancel_left₀ _ hγ]

end
end PoetFormal
