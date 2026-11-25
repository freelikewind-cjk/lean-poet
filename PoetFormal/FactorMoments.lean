import PoetFormal.Residual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! # Fourth-moment bound used in POET Appendix C.8(ii)

The inputs are integrable fourth moments of the primitive fluctuation array.
No independence is imposed, and no PCA recovery bound is assumed. The finite
sample inequality is the Markov/union-bound step producing the sqrt(T)/p
rate for the largest column mean square when each fourth moment is O(p⁻²).
-/

open MeasureTheory
open scoped BigOperators

namespace PoetFormal

theorem square_average_sq_le_fourth_average {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    ((∑ s, z s ^ 2) / (n : ℝ)) ^ 2 ≤ (∑ s, z s ^ 4) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => z s ^ 2) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← pow_mul] at hcs
  norm_num only [show 2 * 2 = 4 by omega] at hcs
  rw [div_pow, div_le_div_iff₀ (pow_pos hnR 2) hnR]
  nlinarith

theorem column_square_average_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) (Z : Fin n → Fin m → Ω → ℝ)
    (hint : ∀ s t, Integrable (fun ω => Z s t ω ^ 4) μ)
    {M a : ℝ} (ha : 0 < a)
    (hmoment : ∀ s t, ∫ ω, Z s t ω ^ 4 ∂μ ≤ M) :
    μ.real {ω | ∃ t, a < (∑ s, Z s t ω ^ 2) / (n : ℝ)} ≤
      (m : ℝ) * M / a ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let Q : Fin m → Ω → ℝ := fun t ω => (∑ s, Z s t ω ^ 4) / (n : ℝ)
  have hQint (t : Fin m) : Integrable (Q t) μ := by
    exact (integrable_finsetSum Finset.univ (fun s _ => hint s t)).div_const _
  have hQpos (t : Fin m) : ∀ ω, 0 ≤ Q t ω := by
    intro ω
    exact div_nonneg (Finset.sum_nonneg fun s _ => by positivity) hnR.le
  have hQmean (t : Fin m) : ∫ ω, Q t ω ∂μ ≤ M := by
    dsimp [Q]
    rw [integral_div, integral_finsetSum _ (fun s _ => hint s t)]
    apply (div_le_iff₀ hnR).mpr
    calc
      _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun s _ => hmoment s t
      _ = _ := by simp [mul_comm]
  have htail (t : Fin m) : μ.real {ω | a < (∑ s, Z s t ω ^ 2) / (n : ℝ)} ≤ M / a ^ 2 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (hQpos t)) (hQint t) (a ^ 2)
    apply le_trans (measureReal_mono (μ := μ) (s₂ := {ω | a ^ 2 ≤ Q t ω}) ?_) ?_
    · intro ω hω
      have hsq := square_average_sq_le_fourth_average hn (fun s => Z s t ω)
      change a < (∑ s, Z s t ω ^ 2) / (n : ℝ) at hω
      change a ^ 2 ≤ Q t ω
      dsimp [Q]
      exact (pow_le_pow_left₀ ha.le hω.le 2).trans hsq
    · apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
      nlinarith [hQmean t]
  have hevent : {ω | ∃ t, a < (∑ s, Z s t ω ^ 2) / (n : ℝ)} =
      ⋃ t, {ω | a < (∑ s, Z s t ω ^ 2) / (n : ℝ)} := by ext ω; simp
  rw [hevent]
  calc
    _ ≤ ∑ t, μ.real {ω | a < (∑ s, Z s t ω ^ 2) / (n : ℝ)} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin m, M / a ^ 2 := Finset.sum_le_sum fun t _ => htail t
    _ = _ := by simp [mul_div_assoc]

/-- Finite-sample form of the sqrt(m)/p uniform mean-square scale in C.8(ii).
Choosing C according to the desired failure probability gives the O_P bound. -/
theorem column_square_average_scaled_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (Z : Fin n → Fin m → Ω → ℝ)
    (hint : ∀ s t, Integrable (fun ω => Z s t ω ^ 4) μ)
    {M C : ℝ} (hC : 0 < C)
    (hmoment : ∀ s t, ∫ ω, Z s t ω ^ 4 ∂μ ≤ M / (p : ℝ) ^ 2) :
    μ.real {ω | ∃ t, C * Real.sqrt m / (p : ℝ) < (∑ s, Z s t ω ^ 2) / (n : ℝ)} ≤
      M / C ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have ha : 0 < C * Real.sqrt m / (p : ℝ) := by positivity
  have h := column_square_average_tail μ hn Z hint ha hmoment
  have hid : (m : ℝ) * (M / (p : ℝ) ^ 2) / (C * Real.sqrt m / (p : ℝ)) ^ 2 =
      M / C ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hmR.le]
    field_simp
  rwa [hid] at h

end PoetFormal
