import PoetFormal.OuterSourceEnvelope

/-! # Rounded logarithmic outer block lengths and exponential loss absorption -/

namespace PoetFormal
noncomputable section

def outerBlockMultiplier (c d : ℝ) : ℝ := max 1 (max (4 / c) (2 / d))
def outerLogBlock (r L H : ℝ) : ℕ := ⌈(L * H) ^ (1 / r)⌉₊

theorem outerBlockMultiplier_one_le (c d : ℝ) : 1 ≤ outerBlockMultiplier c d := le_max_left _ _

theorem outerBlockMultiplier_mixing {c d : ℝ} (hc : 0 < c) :
    4 ≤ c * outerBlockMultiplier c d := by
  have h : 4 / c ≤ outerBlockMultiplier c d := (le_max_left _ _).trans (le_max_right _ _)
  have h' := (div_le_iff₀ hc).mp h
  simpa only [mul_comm] using h'

theorem outerBlockMultiplier_clipping {c d : ℝ} (hd : 0 < d) :
    2 ≤ d * outerBlockMultiplier c d := by
  have h : 2 / d ≤ outerBlockMultiplier c d := (le_max_right _ _).trans (le_max_right _ _)
  have h' := (div_le_iff₀ hd).mp h
  simpa only [mul_comm] using h'

theorem outerLogBlock_pos {r L H : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    0 < outerLogBlock r L H := by
  have hu : 1 ≤ L * H := by nlinarith
  have hv := Real.one_le_rpow hu (by positivity : 0 ≤ 1 / r)
  have hc := (Nat.le_ceil ((L * H) ^ (1 / r))).trans' hv
  have hn : 1 ≤ outerLogBlock r L H := by exact_mod_cast hc
  omega

theorem outerLogBlock_power_lower {r L H : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    L * H ≤ (outerLogBlock r L H : ℝ) ^ r := by
  have hu : 0 ≤ L * H := by positivity
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hu _) (Nat.le_ceil ((L * H) ^ (1 / r))) hr.le
  rw [← Real.rpow_mul hu, one_div_mul_cancel hr.ne', Real.rpow_one] at h
  exact h

theorem outerLogBlock_upper {r L H : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    (outerLogBlock r L H : ℝ) ≤ 2 * (L * H) ^ (1 / r) := by
  have hu : 1 ≤ L * H := by nlinarith
  have hv := Real.one_le_rpow hu (by positivity : 0 ≤ 1 / r)
  have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg (show 0 ≤ L * H by positivity) (1 / r))).le
  change (⌈(L * H) ^ (1 / r)⌉₊ : ℝ) ≤ _
  linarith

theorem outerLogBlock_budgets {c d r y : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r)
    {N : ℕ} (hN : 1 ≤ N) (hy : 1 ≤ y) :
    let A := outerLogBlock r (outerBlockMultiplier c d) (y + Real.log N)
    y ≤ (A : ℝ) ^ r ∧ 4 * (y + Real.log N) ≤ c * (A : ℝ) ^ r ∧
      2 * (y + Real.log N) ≤ d * (A : ℝ) ^ r := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hH : 1 ≤ y + Real.log N := by linarith
  have hL := outerBlockMultiplier_one_le c d
  have hA := outerLogBlock_power_lower hr hL hH
  constructor
  · apply le_trans _ hA
    nlinarith only [hL, hl, hy]
  constructor
  · have h := mul_le_mul_of_nonneg_left hA hc.le
    have h' := mul_le_mul_of_nonneg_right (outerBlockMultiplier_mixing (d := d) hc)
      (show 0 ≤ y + Real.log N by linarith)
    nlinarith only [h, h']
  · have h := mul_le_mul_of_nonneg_left hA hd.le
    have h' := mul_le_mul_of_nonneg_right (outerBlockMultiplier_clipping (c := c) hd)
      (show 0 ≤ y + Real.log N by linarith)
    nlinarith only [h, h']

theorem outer_mixing_loss_absorbed {N A : ℕ} {c r y : ℝ} (hN : 1 ≤ N) (hy : 0 ≤ y)
    (hbudget : 4 * (y + Real.log N) ≤ c * (A : ℝ) ^ r) :
    (N : ℝ) ^ 3 * Real.exp (-c * (A : ℝ) ^ r) ≤ Real.exp (-y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have he : (N : ℝ) ^ 3 = Real.exp (3 * Real.log N) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
  rw [he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem outer_clipping_losses_absorbed {N A : ℕ} {d r y : ℝ} (hN : 1 ≤ N) (hy : 0 ≤ y)
    (hbudget : 2 * (y + Real.log N) ≤ d * (A : ℝ) ^ r) :
    (N : ℝ) * Real.exp (-d * (A : ℝ) ^ r / 2) ≤ Real.exp (-y) ∧
    (N : ℝ) * Real.exp (-d * (A : ℝ) ^ r) ≤ Real.exp (-y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  constructor
  · calc
      _ = Real.exp (Real.log N + (-d * (A : ℝ) ^ r / 2)) := by
        rw [Real.exp_add, Real.exp_log hN0]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ = Real.exp (Real.log N + (-d * (A : ℝ) ^ r)) := by
        rw [Real.exp_add, Real.exp_log hN0]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end
end PoetFormal
