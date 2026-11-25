import PoetFormal.StoppedCantorBudgets

/-! # Polynomial envelopes for the explicit component scales -/

namespace PoetFormal
noncomputable section

def cantorRootScaleCoefficient (q c r ct rt : ℝ) : ℝ :=
  cantorWindowConstant q r rt / cantorWindowCoefficient q c r ct

def cantorChangeScaleCoefficient (q r ct rt : ℝ) : ℝ :=
  16 * (5 : ℝ) ^ (r / rt) / (ct * (cantorGapScale q) ^ r)

def cantorTerminalScaleCoefficient (q r rt : ℝ) : ℝ :=
  2 * (1 + 2 * cantorGapScale q) ^ (r / rt)

theorem cantor_scale_exponent_pos {γ r rt : ℝ} (hγ : γ < 1)
    (hr : 0 < r) (hrt : 0 < rt) (hharm : r = γ * (1 + r / rt)) :
    0 < 1 + r / rt - r := by
  have ha := div_pos hr hrt
  have h := mul_pos (show 0 < 1 - γ by linarith) (show 0 < 1 + r / rt by linarith)
  nlinarith only [h, hharm]

theorem cantorRootEnvelope_polynomial {q r rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hrt : 0 < rt) {A : ℕ} (hA : 1 ≤ A) :
    cantorRootEnvelope q r rt A ≤
      (1 + 2 * cantorGapScale q) ^ (r / rt) * (A : ℝ) ^ (r / rt) := by
  have hs := (cantorGapScale_pos hq).le
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg A)]
  apply Real.rpow_le_rpow (by positivity) _ (div_pos hr hrt).le
  nlinarith only [hAr]

theorem cantorScaleParameter_inv_le {q c ct : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hct : 0 < ct) (r rt : ℝ) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (cantorScaleParameter q c r ct rt A B)⁻¹ ≤
      cantorRootScaleCoefficient q c r ct rt * (A : ℝ) ^ (1 + r / rt - r) +
        cantorLeafWindowConstant q r rt * (B : ℝ) ^ (1 + r / rt) := by
  let x := (cantorWindowCoefficient q c r ct / cantorWindowConstant q r rt) * (A : ℝ) ^ (r - 1 - r / rt)
  let y := (cantorLeafWindowConstant q r rt)⁻¹ * ((B : ℝ)⁻¹) ^ (1 + r / rt)
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hκ := cantorWindowCoefficient_pos hq0 hc hct r
  have hK := cantorWindowConstant_pos hq1 r rt
  have hJ := cantorLeafWindowConstant_pos hq1 r rt
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have hmin : (min x y)⁻¹ ≤ x⁻¹ + y⁻¹ := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (inv_pos.mpr hy).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (inv_pos.mpr hx).le
  have hex : x⁻¹ = cantorRootScaleCoefficient q c r ct rt * (A : ℝ) ^ (1 + r / rt - r) := by
    dsimp only [x, cantorRootScaleCoefficient]
    rw [mul_inv_rev, inv_div, ← Real.rpow_neg (Nat.cast_nonneg A),
      show -(r - 1 - r / rt) = 1 + r / rt - r by ring]
    ring
  have hey : y⁻¹ = cantorLeafWindowConstant q r rt * (B : ℝ) ^ (1 + r / rt) := by
    dsimp only [y]
    rw [Real.inv_rpow (Nat.cast_nonneg B), mul_inv_rev, inv_inv, inv_inv]
    ring
  change (min x y)⁻¹ ≤ _
  simpa only [hex, hey] using hmin

theorem cantorChangeScale_polynomial {q r ct rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt) {n : ℕ} (hn : 1 ≤ n) :
    cantorChangeScale q r ct rt n ≤
      cantorChangeScaleCoefficient q r ct rt * (n : ℝ) ^ (1 + r / rt - r) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hρ := cantorGapScale_pos hq
  have hnum : 16 * (n : ℝ) * (1 + 4 * (n : ℝ)) ^ (r / rt) ≤
      16 * n * (5 * (n : ℝ)) ^ (r / rt) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) (by linarith) (div_pos hr hrt).le
  have hden : ct * (cantorGapScale q * n) ^ r ≤ ct * (1 + cantorGapScale q * n) ^ r := by
    apply mul_le_mul_of_nonneg_left _ hct.le
    apply Real.rpow_le_rpow (by positivity) (by linarith) hr.le
  unfold cantorChangeScale
  calc
    _ ≤ (16 * n * (5 * (n : ℝ)) ^ (r / rt)) / (ct * (cantorGapScale q * n) ^ r) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hn0.le,
        Real.mul_rpow hρ.le hn0.le, Real.rpow_sub hn0,
        Real.rpow_add hn0, Real.rpow_one]
      unfold cantorChangeScaleCoefficient
      field_simp

theorem cantorTerminalScale_polynomial {q r rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hrt : 0 < rt) {B : ℕ} (hB : 1 ≤ B) :
    cantorTerminalScale q r rt B ≤
      cantorTerminalScaleCoefficient q r rt * (B : ℝ) ^ (1 + r / rt) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hU := cantorRootEnvelope_polynomial hq hr hrt hB
  unfold cantorTerminalScale
  calc
    _ ≤ B * (2 * ((1 + 2 * cantorGapScale q) ^ (r / rt) * (B : ℝ) ^ (r / rt))) := by gcongr
    _ = _ := by
      unfold cantorTerminalScaleCoefficient
      rw [Real.rpow_add hBr, Real.rpow_one]
      ring

end
end PoetFormal
