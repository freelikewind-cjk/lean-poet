import PoetFormal.CantorDepthSelection
import PoetFormal.CantorAbsorbedLaplace

/-! # Analytic budgets after minimal-depth selection

The leaf restriction and decay exponent depend on the chosen terminal
scale B; the root restriction retains the current remainder size A.
-/

namespace PoetFormal
noncomputable section

def cantorScaleDecay (q c r ct : ℝ) (B : ℕ) : ℝ :=
  min (ct * (1 + cantorGapScale q * B / 2) ^ r / 4)
    (c * (cantorGapScale q * B / 4) ^ r / 2)

theorem cantorScaleDecay_pos {q c ct : ℝ} (hq : q < 1) (hc : 0 < c) (hct : 0 < ct)
    (r : ℝ) {B : ℕ} (hB : 0 < B) : 0 < cantorScaleDecay q c r ct B := by
  have hs := cantorGapScale_pos hq
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  unfold cantorScaleDecay
  apply lt_min <;> positivity

theorem cantorDepthAtScale_decay {q c r ct : ℝ} (hq : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct)
    {A B : ℕ} (hB : 0 < B) (hA : B < A) :
    cantorScaleDecay q c r ct B ≤
      cantorDecayExponent q c r ct A (cantorDepthAtScale A B hB) := by
  have hs := (cantorGapScale_pos hq).le
  have hratio := (cantorDepthAtScale_ratio hB hA).1.le
  have hL := mul_le_mul_of_nonneg_left hratio hs
  simp only [← mul_div_assoc] at hL
  unfold cantorScaleDecay cantorDecayExponent
  apply min_le_min
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hct.le
    apply Real.rpow_le_rpow (by positivity) _ hr.le
    linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow (by positivity) _ hr.le
    linarith

theorem cantorDepthAtScale_inverse_ratio {A B : ℕ} (hB : 0 < B) (hA : 0 < A) :
    (B : ℝ)⁻¹ ≤ (2 : ℝ) ^ cantorDepthAtScale A B hB / A := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  rw [← one_div, div_le_div_iff₀ hBr hAr]
  have h := cantorDepthAtScale_spec A B hB
  exact_mod_cast (by simpa only [mul_comm, one_mul, mul_one] using h)

def cantorScaleParameter (q c r ct rt : ℝ) (A B : ℕ) : ℝ :=
  min ((cantorWindowCoefficient q c r ct / cantorWindowConstant q r rt) * (A : ℝ) ^ (r - 1 - r / rt))
    ((cantorLeafWindowConstant q r rt)⁻¹ * ((B : ℝ)⁻¹) ^ (1 + r / rt))

theorem cantorScaleParameter_pos {q c ct : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hct : 0 < ct) (r rt : ℝ) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    0 < cantorScaleParameter q c r ct rt A B := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hC := cantorWindowCoefficient_pos hq0 hc hct r
  have hK := cantorWindowConstant_pos hq1 r rt
  have hL := cantorLeafWindowConstant_pos hq1 r rt
  unfold cantorScaleParameter
  apply lt_min <;> positivity

theorem cantorDepthAtScale_parameter {q r rt : ℝ} (hq : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    (c ct : ℝ) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    cantorScaleParameter q c r ct rt A B ≤
      cantorAdmissibleParameter q c r ct rt A (cantorDepthAtScale A B hB) := by
  unfold cantorScaleParameter cantorAdmissibleParameter
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (cantorLeafWindowConstant_pos hq r rt).le)
  apply Real.rpow_le_rpow (by positivity) (cantorDepthAtScale_inverse_ratio hB hA)
  have := (div_pos hr hrt).le
  linarith

end
end PoetFormal
