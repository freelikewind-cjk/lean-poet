import PoetFormal.NoiseWindowAssembly

/-! # Finite-sample spectral tail for the entire original noise matrix -/
open MeasureTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

def noiseBlockCutoff (S : FactorSourceParameters) (p T : ℕ) : ℝ :=
  (S.temporal + 1) * max (p : ℝ) T

def noiseBlockMomentBudget (S : FactorSourceParameters) (p T N b : ℕ) (l x : ℝ) (k : ℕ) : ℝ :=
  (((k.factorial : ℝ) / l ^ k) * p *
    Real.exp ((Real.exp l - 1) * (((N : ℝ) * b * S.N) / noiseBlockCutoff S p T)) +
    4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * Real.exp (-S.c * (b : ℝ) ^ S.r)) / x ^ k

theorem three_matrix_sum_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (A B C : Ω → Matrix (Fin p) (Fin p) ℝ) (R x : ℝ) :
    μ.real {ω | R * (2 * x + 1) ≤ ‖A ω + B ω + C ω‖} ≤
      μ.real {ω | R * x ≤ ‖A ω‖} + μ.real {ω | R * x ≤ ‖B ω‖} + μ.real {ω | R < ‖C ω‖} := by
  have hs : {ω | R * (2 * x + 1) ≤ ‖A ω + B ω + C ω‖} ⊆
      ({ω | R * x ≤ ‖A ω‖} ∪ {ω | R * x ≤ ‖B ω‖}) ∪ {ω | R < ‖C ω‖} := by
    intro ω hω
    by_cases ha : R * x ≤ ‖A ω‖
    · exact Or.inl (Or.inl ha)
    by_cases hb : R * x ≤ ‖B ω‖
    · exact Or.inl (Or.inr hb)
    right
    change R < ‖C ω‖
    change R * (2 * x + 1) ≤ ‖A ω + B ω + C ω‖ at hω
    have hn := (norm_add_le (A ω + B ω) (C ω)).trans
      (add_le_add (norm_add_le (A ω) (B ω)) le_rfl)
    nlinarith
  exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem terminal_noise_cutoff_tail (G : FixedFactorSource Ω E μ p T K S)
    {start : ℕ} (hw : start ≤ T) :
    μ.real {ω | noiseBlockCutoff S p T <
      ‖spatialNoiseBlock (G.residuals ω) (terminalNoiseTimes hw)‖} ≤
      ((T - start : ℕ) : ℝ) ^ 4 * S.M / min (p : ℝ) T := by
  have h := G.spatial_noise_blocks_cutoff_tail (fun _ : Fin 1 => terminalNoiseTimes hw)
    (fun _ => terminalNoiseTimes_injective hw) G.hT
  simpa only [noiseBlockCutoff,exists_const] using h

theorem noise_prefix_terminal_tail (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (hb : 0 < b) (hw : 2 * N * b ≤ T)
    {l x : ℝ} (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | noiseBlockCutoff S p T * (2 * x + 1) ≤ ‖G.residuals ω * (G.residuals ω)ᵀ‖} ≤
      2 * ((b : ℝ) ^ 4 * S.M / min (p : ℝ) T + noiseBlockMomentBudget S p T N b l x k) +
      ((T - 2 * N * b : ℕ) : ℝ) ^ 4 * S.M / min (p : ℝ) T := by
  let A := fun ω => ∑ j, spatialNoiseBlock (G.residuals ω)
    (separatedNoiseTimes (b := b) (N := N) 0 (by omega) j)
  let B := fun ω => ∑ j, spatialNoiseBlock (G.residuals ω)
    (separatedNoiseTimes (b := b) (N := N) b (by omega) j)
  let C := fun ω => spatialNoiseBlock (G.residuals ω) (terminalNoiseTimes hw)
  have he ω : G.residuals ω * (G.residuals ω)ᵀ = A ω + B ω + C ω :=
    G.noise_spatial_gram_decomposition hw ω
  simp_rw [he]
  have ha := G.separated_noise_blocks_source_tail (N := N) hb 0 (by omega) hl hx hk
  have hb' := G.separated_noise_blocks_source_tail (N := N) hb b (by omega) hl hx hk
  have hc := G.terminal_noise_cutoff_tail hw
  exact (three_matrix_sum_tail A B C _ _).trans
    ((add_le_add (add_le_add ha hb') hc).trans_eq (by dsimp [noiseBlockMomentBudget,noiseBlockCutoff]; ring))

theorem noise_window_source_tail (G : FixedFactorSource Ω E μ p T K S)
    {b : ℕ} (hb : 0 < b) {l x : ℝ} (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | noiseBlockCutoff S p T * (2 * x + 1) ≤ ‖G.residuals ω * (G.residuals ω)ᵀ‖} ≤
      18 * (b : ℝ) ^ 4 * S.M / min (p : ℝ) T +
        2 * noiseBlockMomentBudget S p T (T / (2 * b)) b l x k := by
  have hdiv : 2 * (T / (2 * b)) * b + T % (2 * b) = T := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.div_add_mod T (2 * b)
  have hw : 2 * (T / (2 * b)) * b ≤ T := by omega
  have hrem : T - 2 * (T / (2 * b)) * b = T % (2 * b) := by omega
  have hr : ((T - 2 * (T / (2 * b)) * b : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
    rw [hrem]
    exact_mod_cast (Nat.mod_lt T (by omega : 0 < 2 * b)).le
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (T - 2 * (T / (2 * b)) * b) : (0 : ℝ) ≤ _) hr 4
  have hremBound : ((T - 2 * (T / (2 * b)) * b : ℕ) : ℝ) ^ 4 * S.M / min (p : ℝ) T ≤
      16 * (b : ℝ) ^ 4 * S.M / min (p : ℝ) T := by
    apply div_le_div_of_nonneg_right _ (le_min (Nat.cast_nonneg p) (Nat.cast_nonneg T))
    have h := mul_le_mul_of_nonneg_right hpow G.fluctuation_budget_nonneg
    nlinarith only [h]
  exact (G.noise_prefix_terminal_tail hb hw hl hx hk).trans
    ((add_le_add le_rfl hremBound).trans_eq (by ring))

theorem noise_scale_window_tail (G : FixedFactorSource Ω E μ p T K S)
    {b : ℕ} (hb : 0 < b) {l x : ℝ} (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | (S.temporal + 1) * (2 * x + 1) / min (p : ℝ) T ≤ noiseSelectionScale (G.residuals ω)} ≤
      18 * (b : ℝ) ^ 4 * S.M / min (p : ℝ) T +
        2 * noiseBlockMomentBudget S p T (T / (2 * b)) b l x k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast G.hp
  have ht : (0 : ℝ) < T := by exact_mod_cast G.hT
  have he : ((S.temporal + 1) * (2 * x + 1) / min (p : ℝ) T) * ((p : ℝ) * T) =
      noiseBlockCutoff S p T * (2 * x + 1) := by
    unfold noiseBlockCutoff
    rcases le_total (p : ℝ) T with h | h
    · rw [min_eq_left h,max_eq_right h]
      field_simp
    · rw [min_eq_right h,max_eq_left h]
      field_simp
  have hev : {ω | (S.temporal + 1) * (2 * x + 1) / min (p : ℝ) T ≤ noiseSelectionScale (G.residuals ω)} =
      {ω | noiseBlockCutoff S p T * (2 * x + 1) ≤ ‖G.residuals ω * (G.residuals ω)ᵀ‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq,noiseSelectionScale_eq_spatial,le_div_iff₀ (mul_pos hp ht),he]
  rw [hev]
  exact G.noise_window_source_tail hb hl hx hk

end FixedFactorSource
end
end PoetFormal
