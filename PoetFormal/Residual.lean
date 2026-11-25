import PoetFormal.Threshold
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

namespace PoetFormal

/-- Uncentered empirical second moment, normalized by the sample count. -/
noncomputable def empiricalMoment {T : ℕ} (f g : Fin T → ℝ) : ℝ :=
  (∑ t, f t * g t) / (T : ℝ)

theorem empirical_cross_bound {T : ℕ} (hT : 0 < T)
    (f g : Fin T → ℝ) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hf : (∑ t, f t ^ 2) / (T : ℝ) ≤ U)
    (hg : (∑ t, g t ^ 2) / (T : ℝ) ≤ V) :
    |empiricalMoment f g| ≤ Real.sqrt (U * V) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hsf := (div_le_iff₀ ht).mp hf
  have hsg := (div_le_iff₀ ht).mp hg
  have hsq : (∑ t, f t * g t) ^ 2 ≤ (T : ℝ) ^ 2 * (U * V) := by
    calc
      _ ≤ (∑ t, f t ^ 2) * (∑ t, g t ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (U * T) * (V * T) := mul_le_mul hsf hsg
        (Finset.sum_nonneg fun t _ => sq_nonneg _) (mul_nonneg hU ht.le)
      _ = _ := by ring
  unfold empiricalMoment
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht.le)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hU hV)]
  simpa only [mul_comm] using hsq

/-- Deterministic contamination bound; this is not a centered covariance definition. -/
theorem residual_secondMoment_bound {T : ℕ} (hT : 0 < T)
    (ui uj ei ej : Fin T → ℝ) {U E : ℝ} (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hui : (∑ t, ui t ^ 2) / (T : ℝ) ≤ U)
    (huj : (∑ t, uj t ^ 2) / (T : ℝ) ≤ U)
    (hei : (∑ t, ei t ^ 2) / (T : ℝ) ≤ E)
    (hej : (∑ t, ej t ^ 2) / (T : ℝ) ≤ E) :
    |empiricalMoment (ui + ei) (uj + ej) - empiricalMoment ui uj| ≤
      2 * Real.sqrt (U * E) + E := by
  have h1 := empirical_cross_bound hT ui ej hU hE hui hej
  have h2 : |empiricalMoment ei uj| ≤ Real.sqrt (U * E) := by
    simpa only [mul_comm E U] using empirical_cross_bound hT ei uj hE hU hei huj
  have h3 : |empiricalMoment ei ej| ≤ E := by
    simpa only [Real.sqrt_mul_self hE] using empirical_cross_bound hT ei ej hE hE hei hej
  have hid : empiricalMoment (ui + ei) (uj + ej) - empiricalMoment ui uj =
      empiricalMoment ui ej + empiricalMoment ei uj + empiricalMoment ei ej := by
    unfold empiricalMoment
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [hid]
  have ha := abs_add_le (empiricalMoment ui ej + empiricalMoment ei uj) (empiricalMoment ei ej)
  have hb := abs_add_le (empiricalMoment ui ej) (empiricalMoment ei uj)
  linarith

end PoetFormal
