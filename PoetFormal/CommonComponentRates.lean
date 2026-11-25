import PoetFormal.CommonComponentBounds
import PoetFormal.FactorMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The original Corollary 3.1 reconstruction rate -/
open Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

def commonComponentRate (p T : ℕ) (rf : ℝ) : ℝ :=
  factorMaximumRate T rf * Real.sqrt (Real.log p / T) +
    (T : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p : ℝ)

theorem commonComponentRate_nonneg {p T : ℕ} (hp : 0 < T) (rf : ℝ) :
    0 ≤ commonComponentRate p T rf := by
  have ht : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  unfold commonComponentRate factorMaximumRate
  positivity

theorem factorMaximumRate_eventually_le_power {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (rf : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, factorMaximumRate (T n) rf ≤ (T n : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop rf⁻¹ ha).comp_tendsto
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT)
  filter_upwards [h.def (by norm_num : (0 : ℝ) < 1),
    hT.eventually (eventually_ge_atTop 1)] with n hn htn
  have hlog : 0 ≤ Real.log (T n : ℝ) := Real.log_nonneg (by exact_mod_cast htn)
  simpa only [factorMaximumRate, Function.comp_def, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (T n)) _)] using hn

theorem common_component_rate_comparisons {p T : ℕ} {rf : ℝ}
    (hp : 1 ≤ Real.log (p : ℝ))
    (hf : 1 ≤ factorMaximumRate T rf)
    (hfT : factorMaximumRate T rf ≤ (T : ℝ) ^ (1 / 4 : ℝ)) :
    (1 / Real.sqrt (T : ℝ) + (T : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p : ℝ) ≤
      commonComponentRate p T rf) ∧
    (loadingRate p T * factorMaximumRate T rf ≤ commonComponentRate p T rf) ∧
    (alignmentRate p T * factorMaximumRate T rf ≤ commonComponentRate p T rf) := by
  have hbase := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hp (Nat.cast_nonneg T))
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hbase
  have hprod : Real.sqrt (Real.log p / T) ≤ factorMaximumRate T rf * Real.sqrt (Real.log p / T) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)
  have hdiv := div_le_div_of_nonneg_right hfT (Real.sqrt_nonneg (p : ℝ))
  have hw : loadingRate p T * factorMaximumRate T rf ≤ commonComponentRate p T rf := by
    unfold loadingRate commonComponentRate
    simp only [div_eq_mul_inv, one_mul] at hdiv ⊢
    nlinarith only [hdiv]
  refine ⟨add_le_add (hbase.trans hprod) le_rfl, hw, ?_⟩
  exact (mul_le_mul_of_nonneg_right (alignmentRate_le_loadingRate (T := T) hp)
    (zero_le_one.trans hf)).trans hw

def commonComponentRateConstant (K : ℕ) (C L E A F : ℝ) : ℝ :=
  ((K : ℝ) + 2 * (K : ℝ) ^ 2 * C) * E +
    2 * (K : ℝ) ^ 2 * L * F + (K : ℝ) ^ 2 * C * A * F + 1

theorem common_component_radius_rate_bound {p T K : ℕ} {rf C L E A F : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hE : 0 ≤ E) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hp : 1 ≤ Real.log (p : ℝ)) (hf : 1 ≤ factorMaximumRate T rf)
    (hfT : factorMaximumRate T rf ≤ (T : ℝ) ^ (1 / 4 : ℝ)) :
    commonComponentRadius K C (L * loadingRate p T)
      (E * (1 / Real.sqrt (T : ℝ) + (T : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p : ℝ)))
      (A * alignmentRate p T) (F * factorMaximumRate T rf) ≤
      commonComponentRateConstant K C L E A F * commonComponentRate p T rf := by
  obtain ⟨hv, hw, ha⟩ := common_component_rate_comparisons hp hf hfT
  have h1 := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ ((K : ℝ) + 2 * (K : ℝ) ^ 2 * C) * E by positivity)
  have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * (K : ℝ) ^ 2 * L * F by positivity)
  have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (K : ℝ) ^ 2 * C * A * F by positivity)
  have hr : 0 ≤ commonComponentRate p T rf := by
    unfold commonComponentRate
    exact add_nonneg (mul_nonneg (zero_le_one.trans hf) (Real.sqrt_nonneg _)) (by positivity)
  unfold commonComponentRadius commonComponentRateConstant
  nlinarith only [h1,h2,h3,hr]

end
end PoetFormal
