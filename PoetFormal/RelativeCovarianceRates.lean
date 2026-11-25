import PoetFormal.RelativeCovarianceSource

/-! # Scalar rates for the original population-relative covariance bound

The linear loading rate is absorbed using a genuine lower bound on the row
sparsity budget. The final source theorem must derive that bound from the
positive population diagonal, rather than assume a normalization m >= 1.
-/
open scoped BigOperators
namespace PoetFormal
noncomputable section

def relativeSignalRate (p T : ℕ) : ℝ := Real.sqrt p * Real.log p / T

theorem relativeSignalRate_nonneg (p T : ℕ) : 0 ≤ relativeSignalRate p T := by
  unfold relativeSignalRate
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg p)) (Nat.cast_nonneg _)

theorem sqrt_dimension_loading_sq {p T : ℕ} (hp : 0 < p) :
    Real.sqrt p * loadingRate p T ^ 2 ≤ 2 * relativeSignalRate p T + 2 * loadingRate p T := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have hu : Real.sqrt (Real.log p / T) ^ 2 = Real.log p / T :=
    Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))
  have hv : Real.sqrt p * (1 / Real.sqrt (p : ℝ)) ^ 2 = 1 / Real.sqrt (p : ℝ) := by
    field_simp
  have hh := mul_nonneg hs.le (sq_nonneg (Real.sqrt (Real.log p / T) - 1 / Real.sqrt (p : ℝ)))
  have hn := Real.sqrt_nonneg (Real.log p / T)
  have hu' := congrArg (fun x : ℝ => Real.sqrt p * x) hu
  unfold loadingRate relativeSignalRate
  simp only [div_eq_mul_inv] at hh hu' hv hn ⊢
  nlinarith only [hh, hu', hv, hn]

theorem alignment_div_sqrt_le_loading {p T : ℕ} (hp : 0 < p) (hlog : 1 ≤ Real.log (p : ℝ)) :
    alignmentRate p T / Real.sqrt p ≤ loadingRate p T := by
  have hs : 1 ≤ Real.sqrt (p : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p by exact_mod_cast hp)
  exact (div_le_self (by unfold alignmentRate; positivity) hs).trans (alignmentRate_le_loadingRate hlog)

theorem loading_le_sparse_rate {ω m d q : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hd : 0 < d) (hm : d ≤ m) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ω ≤ (1 / d) * (m * ω ^ (1 - q)) := by
  have hpow : ω ≤ ω ^ (1 - q) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hω hω1 (by linarith : 0 ≤ 1 - q) (by linarith : 1 - q ≤ 1)
  have hmul := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hω (1 - q))
  calc
    ω ≤ ω ^ (1 - q) := hpow
    _ = (1 / d) * (d * ω ^ (1 - q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)

theorem sparse_row_budget_lower {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hp : 0 < p) {c q m : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hdiag : ∀ i, c ≤ A i i) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) : c ^ q ≤ m := by
  let i : Fin p := ⟨0, hp⟩
  have hd : c ≤ |A i i| := (hdiag i).trans (le_abs_self _)
  exact (Real.rpow_le_rpow hc.le hd hq).trans
    ((Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (A i j)) q)
      (Finset.mem_univ i)).trans (hm i))

def relativeRateConstant (κ L A R D : ℝ) : ℝ :=
  2 * (1 + 1 / κ) ^ 2 * L ^ 2 +
    (2 * (1 + 1 / κ) ^ 2 * L ^ 2 + 4 * (1 + 1 / κ) * L + A) * D +
    (1 + 1 / κ) ^ 2 * R + 1

theorem relativeRateConstant_pos {κ L A R D : ℝ} (hκ : 0 < κ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hR : 0 ≤ R) (hD : 0 ≤ D) :
    0 < relativeRateConstant κ L A R D := by unfold relativeRateConstant; positivity

theorem relative_covariance_radius_rate {p T : ℕ} {κ L A R D r : ℝ}
    (hp : 0 < p) (hlog : 1 ≤ Real.log (p : ℝ)) (hκ : 0 < κ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hR : 0 ≤ R) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (habsorb : loadingRate p T ≤ D * r) :
    relativeCovarianceRadius p κ (L * loadingRate p T) (A * alignmentRate p T) (R * r) ≤
      relativeRateConstant κ L A R D * (relativeSignalRate p T + r) := by
  let w := 1 + 1 / κ
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hsq := mul_le_mul_of_nonneg_left (sqrt_dimension_loading_sq (T := T) hp)
    (show 0 ≤ w ^ 2 * L ^ 2 by positivity)
  have ha := mul_le_mul_of_nonneg_left (alignment_div_sqrt_le_loading (T := T) hp hlog) hA
  have hlin := mul_le_mul_of_nonneg_left habsorb
    (show 0 ≤ 2 * w ^ 2 * L ^ 2 + 4 * w * L + A by positivity)
  have hb := relativeSignalRate_nonneg p T
  have he1 := mul_nonneg (show 0 ≤ (2 * w ^ 2 * L ^ 2 + 4 * w * L + A) * D + w ^ 2 * R + 1 by positivity) hb
  have he2 := mul_nonneg (show 0 ≤ 2 * w ^ 2 * L ^ 2 + 1 by positivity) hr
  change w ^ 2 * (R * r) + w ^ 2 * Real.sqrt p * (L * loadingRate p T) ^ 2 +
    4 * w * (L * loadingRate p T) + (A * alignmentRate p T) / Real.sqrt p ≤
    (2 * w ^ 2 * L ^ 2 + (2 * w ^ 2 * L ^ 2 + 4 * w * L + A) * D + w ^ 2 * R + 1) *
      (relativeSignalRate p T + r)
  simp only [div_eq_mul_inv] at ha ⊢
  nlinarith only [hsq, ha, hlin, he1, he2]

end
end PoetFormal
