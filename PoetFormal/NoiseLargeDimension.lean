import PoetFormal.NoiseBlockAsymptotic
import PoetFormal.SelectionConsistencyReduction

/-! # The p >= T^2 branch of the original noise-selection obligation

This is one branch of a dimension split, not a replacement for the target.
The complementary branch still requires the dependent-block moment argument.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix Topology
namespace PoetFormal
noncomputable section

theorem noiseBlock_id {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) : noiseBlock U id = U := by
  ext i j
  rfl

theorem noiseSelectionScale_eq_raw {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) :
    noiseSelectionScale U =
      ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (Uᵀ * U)‖ / ((p : ℝ) * T) := by
  simp only [noiseSelectionScale, timeGram, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T : (0 : ℝ) ≤ T))]
  ring

namespace FixedFactorSource
section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem noise_scale_fourth_tail (G : FixedFactorSource Ω E μ p T K S) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | S.temporal / T + a < noiseSelectionScale (G.residuals ω)} ≤
      S.M / ((p : ℝ) ^ 2 * a ^ 4) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast G.hp
  have ht : (0 : ℝ) < T := by exact_mod_cast G.hT
  have hbase := G.noise_blocks_norm_source_tail (fun _ : Fin 1 => (id : Fin T → Fin T))
    (fun _ => Function.injective_id) (show 0 < (p : ℝ) * T * a by positivity)
  apply (measureReal_mono (μ := μ) (s₂ := {ω | ∃ k : Fin 1,
    (p : ℝ) * S.temporal + (p : ℝ) * T * a <
      ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ)
        ((noiseBlock (G.residuals ω) id)ᵀ * noiseBlock (G.residuals ω) id)‖}) ?_).trans
    (hbase.trans_eq ?_)
  · intro ω hω
    refine ⟨0, ?_⟩
    rw [noiseBlock_id]
    change S.temporal / T + a < noiseSelectionScale (G.residuals ω) at hω
    rw [noiseSelectionScale_eq_raw] at hω
    have h := (lt_div_iff₀ (mul_pos hp ht)).mp hω
    have he : (S.temporal / T + a) * ((p : ℝ) * T) =
        (p : ℝ) * S.temporal + (p : ℝ) * T * a := by field_simp
    rwa [he] at h
  · push_cast
    field_simp

theorem noise_scale_large_dimension_tail (G : FixedFactorSource Ω E μ p T K S)
    (hlarge : T ^ 2 ≤ p) {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g)
    (hmean : S.temporal / T ≤ ε * g / 2) :
    μ.real {ω | ε * g ≤ noiseSelectionScale (G.residuals ω)} ≤
      (256 * S.M / ε ^ 4) * (1 / ((T : ℝ) * g)) ^ 4 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast G.hp
  have ht : (0 : ℝ) < T := by exact_mod_cast G.hT
  have hdim : (T : ℝ) ^ 2 ≤ p := by exact_mod_cast hlarge
  have hdim2 := pow_le_pow_left₀ (sq_nonneg (T : ℝ)) hdim 2
  have hM := G.fluctuation_budget_nonneg
  have htail := G.noise_scale_fourth_tail (show 0 < ε * g / 4 by positivity)
  apply (measureReal_mono (μ := μ) (s₂ := {ω | S.temporal / T + ε * g / 4 <
    noiseSelectionScale (G.residuals ω)}) ?_).trans (htail.trans ?_)
  · intro ω hω
    change ε * g ≤ noiseSelectionScale (G.residuals ω) at hω
    change S.temporal / T + ε * g / 4 < noiseSelectionScale (G.residuals ω)
    have he := mul_pos hε hg
    linarith
  · have hd : (T : ℝ) ^ 4 * (ε * g / 4) ^ 4 ≤ (p : ℝ) ^ 2 * (ε * g / 4) ^ 4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hdim2 (pow_nonneg (show 0 ≤ ε * g / 4 by positivity) 4)]
    apply (div_le_div_of_nonneg_left hM (show 0 < (T : ℝ) ^ 4 * (ε * g / 4) ^ 4 by positivity) hd).trans_eq
    field_simp
    ring

end Finite

section Asymptotic
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

/-- Vanishing probability on the large-p branch, with the original IC penalties. -/
theorem noise_original_IC_large_dimension_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | T n ^ 2 ≤ p n ∧
      ε * g n ≤ noiseSelectionScale ((G n).residuals ω)}) atTop (𝓝 0) := by
  have hgn : ∀ᶠ n in atTop, 0 ≤ g n := by
    filter_upwards [hp.eventually_ge_atTop 2,hT.eventually_ge_atTop 2] with n hn ht
    exact (poet_penalty_bounds (le_min hn ht) (g n) (hg n)).1
  have htg : Tendsto (fun n => (T n : ℝ) * g n) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (poet_penalties_asymptotic hp hT g hg).2
    filter_upwards [hgn] with n hn
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (p n) (T n)) hn
  have hz : Tendsto (fun n => (256 * S.M / ε ^ 4) * (1 / ((T n : ℝ) * g n)) ^ 4) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div, zero_pow (by decide : 4 ≠ 0), mul_zero] using
      ((tendsto_inv_atTop_zero.comp htg).pow 4).const_mul (256 * S.M / ε ^ 4)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hz
  filter_upwards [htg.eventually_gt_atTop 0, htg.eventually_ge_atTop (2 * S.temporal / ε)] with n hn hmean
  have ht : (0 : ℝ) < T n := by exact_mod_cast (G n).hT
  have hgpos : 0 < g n := by nlinarith
  have hmean' : S.temporal / T n ≤ ε * g n / 2 := by
    apply (div_le_iff₀ ht).mpr
    have h := (div_le_iff₀ hε).mp hmean
    nlinarith
  by_cases hdim : T n ^ 2 ≤ p n
  · exact (measureReal_mono (μ := μ n) (fun _ h => h.2)).trans
      ((G n).noise_scale_large_dimension_tail hdim hε hgpos hmean')
  · simp only [hdim, false_and, Set.ofPred_false, measureReal_empty]
    have hM := (G n).fluctuation_budget_nonneg
    positivity

end Asymptotic
end FixedFactorSource
end
end PoetFormal
