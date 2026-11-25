import PoetFormal.FactorSelectionUnderfit
import PoetFormal.LoadingRateAlgebra

/-! # Actual residual loss upper bounds from the original observation process -/
open MeasureTheory Filter
open scoped Matrix BigOperators Topology
namespace PoetFormal
noncomputable section

theorem pcaResidualLoss_zero_factors {p T : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) :
    pcaResidualLoss Y (Nat.zero_le T) = matrixFrobenius Y ^ 2 / ((p : ℝ) * T) := by
  have hr : pcaResidual Y (Nat.zero_le T) = Y := by
    ext i t
    simp [pcaResidual]
  rw [pcaResidualLoss, hr]

theorem pcaResidualLoss_le_row_energy {p T k : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (hT : 0 < T) (hk : k ≤ T)
    {V : ℝ} (hrow : ∀ i, rowMeanEnergy Y i ≤ V) : pcaResidualLoss Y hk ≤ V := by
  apply (pcaResidualLoss_antitone Y hT (Nat.zero_le k) hk).trans
  rw [pcaResidualLoss_zero_factors, mul_comm (p : ℝ), div_mul_eq_div_div]
  have he : matrixFrobenius Y ^ 2 / (T : ℝ) = ∑ i, rowMeanEnergy Y i := by
    simp only [matrixFrobenius_sq, matrixEntrySquareSum, rowMeanEnergy, Finset.sum_div]
  rw [he]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply (div_le_iff₀ hp').mpr
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] using hs

namespace FixedFactorSource
section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem selection_loss_upper_of_source (G : FixedFactorSource Ω E μ p T K S)
    (ω : Ω) {k : ℕ} (hk : k ≤ T) (hgram : G.factorGramError ω ≤ 1)
    (hres : ∀ i j, |sampleProductError μ G.Z G.u G.u T ω i j| ≤ 1) :
    pcaResidualLoss (G.B * (G.factors ω)ᵀ + G.residuals ω) hk ≤
      loadingObservationBound K S.C S.N :=
  pcaResidualLoss_le_row_energy _ G.hp G.hT hk (G.observation_energy_of_source ω hgram hres)

theorem selection_total_loss_tail (G : FixedFactorSource Ω E μ p T K S) :
    μ.real {ω | loadingObservationBound K S.C S.N <
      pcaResidualLoss (G.B * (G.factors ω)ᵀ + G.residuals ω) (Nat.zero_le T)} ≤
      μ.real {ω | 1 < |G.factorGramError ω|} +
        μ.real {ω | ∃ i j, 1 < |sampleProductError μ G.Z G.u G.u T ω i j|} := by
  let A := {ω | 1 < |G.factorGramError ω|}
  let B := {ω | ∃ i j, 1 < |sampleProductError μ G.Z G.u G.u T ω i j|}
  apply (measureReal_mono (μ := μ) (s₂ := A ∪ B) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hbad
  simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hbad
  exact (not_lt_of_ge (G.selection_loss_upper_of_source ω _
    ((le_abs_self _).trans hbad.1) hbad.2)) hω

end Finite

section Asymptotic
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

/-- The bound is a fixed function of source constants; its failure vanishes. -/
theorem selection_total_loss_tail_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    Tendsto (fun n => (μ n).real {ω | loadingObservationBound K S.C S.N <
      pcaResidualLoss ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (Nat.zero_le (T n))})
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨A, hA, hgram⟩ := factor_gram_error_isBigO μ G (δ / 4) (by positivity)
    obtain ⟨B, hB, hres⟩ := residual_products_uniform_isBigO μ G hp hT hgrowth
      (δ / 4) (by positivity)
    have ha : Tendsto (fun n => A * (1 / Real.sqrt (T n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (inverse_sqrt_tendsto_zero hT).const_mul A
    have hb : Tendsto (fun n => B * Real.sqrt (Real.log (p n) / T n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).const_mul B
    filter_upwards [hgram, hres, ha.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hb.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hg hr ha' hb'
    have hg' : (μ n).real {ω | 1 < |(G n).factorGramError ω|} ≤ δ / 4 := by
      apply (measureReal_mono (μ := μ n) (s₂ :=
        {ω | A * (1 / Real.sqrt (T n : ℝ)) < |(G n).factorGramError ω|}) ?_).trans hg
      intro ω hω
      exact ha'.trans_lt hω
    have hr' : (μ n).real {ω | ∃ i j,
        1 < |sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n) ω i j|} ≤ δ / 4 := by
      apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
        B * Real.sqrt (Real.log (p n) / T n) <
          |sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n) ω i j|}) ?_).trans hr
      rintro ω ⟨i, j, hij⟩
      exact ⟨i, j, hb'.trans_lt hij⟩
    have ht := (G n).selection_total_loss_tail
    linarith

end Asymptotic
end FixedFactorSource
end
end PoetFormal
