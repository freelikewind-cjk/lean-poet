import PoetFormal.PortfolioPerturbation

/-! # Precision consistency alone need not control variance regret

Both covariance matrices are positive definite. Their global minimum-variance
problems use the same ordinary sum-to-one constraint. The minimizers are
unique, with identical model-optimal variances, but the plug-in portfolio's
true excess variance is exactly one.
-/

open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.PortfolioCounterexample
noncomputable section

def population (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + t ^ 2, 1 - t ^ 2; 1 - t ^ 2, 1 + t ^ 2]

def estimated (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 - 2 * t + t ^ 2, 2 - t ^ 2; 2 - t ^ 2, 2 + 2 * t + t ^ 2]

def trueRisk (t : ℝ) (w : Fin 2 → ℝ) : ℝ := w ⬝ᵥ (population t *ᵥ w)
def estimatedRisk (t : ℝ) (w : Fin 2 → ℝ) : ℝ := w ⬝ᵥ (estimated t *ᵥ w)
def oracle : Fin 2 → ℝ := ![1 / 2, 1 / 2]
def plugin (t : ℝ) : Fin 2 → ℝ := ![(1 + t⁻¹) / 2, (1 - t⁻¹) / 2]

theorem population_risk_identity (t : ℝ) (w : Fin 2 → ℝ) :
    trueRisk t w = (w 0 + w 1) ^ 2 + (t * (w 0 - w 1)) ^ 2 := by
  simp [trueRisk, population, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem estimated_risk_identity (t : ℝ) (w : Fin 2 → ℝ) :
    estimatedRisk t w = (w 0 + w 1) ^ 2 + (t * (w 0 - w 1) - (w 0 + w 1)) ^ 2 := by
  simp [estimatedRisk, estimated, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem population_posDef {t : ℝ} (ht : t ≠ 0) : (population t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [population]
  · intro w hw
    simp only [star_trivial]
    change 0 < trueRisk t w
    rw [population_risk_identity]
    by_contra! hb
    have hsum : w 0 + w 1 = 0 := by
      nlinarith only [hb, sq_nonneg (t * (w 0 - w 1))]
    have hdiff : t * (w 0 - w 1) = 0 := by
      rw [hsum, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hb
      nlinarith only [hb]
    apply hw
    funext i
    have h := (mul_eq_zero.mp hdiff).resolve_left ht
    fin_cases i
    · change w 0 = 0
      linarith
    · change w 1 = 0
      linarith

theorem estimated_posDef {t : ℝ} (ht : t ≠ 0) : (estimated t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [estimated]
  · intro w hw
    simp only [star_trivial]
    change 0 < estimatedRisk t w
    rw [estimated_risk_identity]
    by_contra! hb
    have hsum : w 0 + w 1 = 0 := by
      nlinarith only [hb, sq_nonneg (t * (w 0 - w 1) - (w 0 + w 1))]
    have hdiff : t * (w 0 - w 1) = 0 := by
      rw [hsum, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, sub_zero] at hb
      nlinarith only [hb]
    apply hw
    funext i
    have h := (mul_eq_zero.mp hdiff).resolve_left ht
    fin_cases i
    · change w 0 = 0
      linarith
    · change w 1 = 0
      linarith

theorem oracle_optimum (t : ℝ) :
    oracle 0 + oracle 1 = 1 ∧ trueRisk t oracle = 1 ∧
      ∀ w : Fin 2 → ℝ, w 0 + w 1 = 1 → 1 ≤ trueRisk t w := by
  refine ⟨by norm_num [oracle], ?_, ?_⟩
  · rw [population_risk_identity]
    norm_num [oracle]
  · intro w hw
    rw [population_risk_identity, hw, one_pow]
    linarith only [sq_nonneg (t * (w 0 - w 1))]

theorem plugin_optimum_and_regret {t : ℝ} (ht : t ≠ 0) :
    plugin t 0 + plugin t 1 = 1 ∧ estimatedRisk t (plugin t) = 1 ∧
      trueRisk t (plugin t) - trueRisk t oracle = 1 ∧
      ∀ w : Fin 2 → ℝ, w 0 + w 1 = 1 → 1 ≤ estimatedRisk t w := by
  have hsum : plugin t 0 + plugin t 1 = 1 := by simp [plugin]; ring
  have hdiff : t * (plugin t 0 - plugin t 1) = 1 := by
    simp only [plugin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  refine ⟨hsum, ?_, ?_, ?_⟩
  · rw [estimated_risk_identity, hsum, hdiff]
    norm_num
  · rw [population_risk_identity, hsum, hdiff, (oracle_optimum t).2.1]
    norm_num
  · intro w hw
    rw [estimated_risk_identity, hw, one_pow]
    linarith only [sq_nonneg (t * (w 0 - w 1) - 1)]

theorem inverse_error_tends_small {t : ℝ} (ht : 1 ≤ t) :
    ‖(estimated t)⁻¹ - (population t)⁻¹‖ ≤ t⁻¹ := by
  have h0 : 0 < t := zero_lt_one.trans_le ht
  have hP : (population t)⁻¹ =
      !![(1 + t⁻¹ ^ 2) / 4, (1 - t⁻¹ ^ 2) / 4;
         (1 - t⁻¹ ^ 2) / 4, (1 + t⁻¹ ^ 2) / 4] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [population, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hQ : (estimated t)⁻¹ =
      !![(1 + 2 * t⁻¹ + 2 * t⁻¹ ^ 2) / 4, (1 - 2 * t⁻¹ ^ 2) / 4;
         (1 - 2 * t⁻¹ ^ 2) / 4, (1 - 2 * t⁻¹ + 2 * t⁻¹ ^ 2) / 4] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [estimated, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hsym : (estimated t)⁻¹ - (population t)⁻¹ =
      !![(2 * t⁻¹ + t⁻¹ ^ 2) / 4, -(t⁻¹ ^ 2) / 4;
         -(t⁻¹ ^ 2) / 4, (-2 * t⁻¹ + t⁻¹ ^ 2) / 4] := by
    rw [hP, hQ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply] <;> ring
  rw [hsym]
  have h1 : t⁻¹ ≤ 1 := by simpa using (inv_le_inv₀ h0 zero_lt_one).mpr ht
  have hn : 0 ≤ t⁻¹ := (inv_pos.mpr h0).le
  have hsq : t⁻¹ ^ 2 ≤ t⁻¹ := by nlinarith [mul_le_mul_of_nonneg_left h1 hn]
  apply symmetric_opNorm_le_of_row_bound _ hn
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, abs_div, abs_neg, abs_of_pos h0, -inv_pow]
    · rw [abs_of_nonneg (by positivity : 0 ≤ 2 * t⁻¹ + t⁻¹ ^ 2)]
      linarith
    · rw [abs_of_nonpos (by linarith : -(2 * t⁻¹) + t⁻¹ ^ 2 ≤ 0)]
      linarith

theorem inverse_consistent : Tendsto (fun t : ℝ => ‖(estimated t)⁻¹ - (population t)⁻¹‖)
    atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    tendsto_inv_atTop_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact inverse_error_tends_small ht

end
end PoetFormal.PortfolioCounterexample
