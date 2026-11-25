import PoetFormal.SelectionLossUpper
import PoetFormal.FactorSelectionPenalty

/-! # The actual POET selector does not underfit, with probability tending to one

The proof covers the original IC1/IC2 choices and the source model. It permits
zero residual losses and does not assume consistency of the selected count.
Overfitting is a separate unresolved part of full selection consistency.
-/

open MeasureTheory Filter
open scoped Matrix Topology
namespace PoetFormal
noncomputable section

/-- A one-sided comparison needs no positive lower bound on residual losses. -/
theorem le_leastScoreMin_of_underfit_loss {M : ℕ}
    (loss : Fin (M + 1) → ℝ) (k : Fin (M + 1)) {V d g : ℝ}
    (hn : ∀ j, 0 ≤ loss j) (hg : 0 ≤ g) (hu : loss k ≤ V)
    (hgap : ∀ j, j < k → d ≤ loss j - loss k)
    (hpen : V * (Real.exp ((k : ℝ) * g) - 1) < d) :
    k ≤ leastScoreMin (fun j => loss j * Real.exp ((j : ℝ) * g)) := by
  by_contra h
  let j := leastScoreMin (fun j => loss j * Real.exp ((j : ℝ) * g))
  have hj : j < k := lt_of_not_ge h
  have hmin := leastScoreMin_le (fun j => loss j * Real.exp ((j : ℝ) * g)) k
  change loss j * Real.exp ((j : ℝ) * g) ≤ loss k * Real.exp ((k : ℝ) * g) at hmin
  have hex (i : Fin (M + 1)) : 0 ≤ Real.exp ((i : ℝ) * g) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hg))
  have hjloss := mul_nonneg (hn j) (hex j)
  have hkloss := mul_le_mul_of_nonneg_right hu (hex k)
  have hgap' := hgap j hj
  nlinarith

namespace FixedFactorSource
section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem selection_underfit_count_tail (G : FixedFactorSource Ω E μ p T K S)
    {M : ℕ} (hM : M ≤ T) (hKM : K ≤ M) {g : ℝ} (hg : 0 ≤ g)
    (hpen : loadingObservationBound K S.C S.N * (Real.exp ((K : ℝ) * g) - 1) < S.d)
    (hlarge : S.N ≤ 2 * S.d * (p : ℝ)) :
    let Y := fun ω => G.B * (G.factors ω)ᵀ + G.residuals ω
    μ.real {ω | (pcaSelectedCount (Y ω) hM g : ℕ) < K} ≤ S.spectralFailure K T +
      μ.real {ω | loadingObservationBound K S.C S.N < pcaResidualLoss (Y ω) (Nat.zero_le T)} := by
  intro Y
  let A := {ω | ∃ i : Fin K, pcaEigenvalues (Y ω) G.hKT i < S.d * (p : ℝ)}
  let B := {ω | loadingObservationBound K S.C S.N < pcaResidualLoss (Y ω) (Nat.zero_le T)}
  apply (measureReal_mono (μ := μ) (s₂ := A ∪ B) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (G.selection_spectrum_tail hlarge) le_rfl))
  intro ω hω
  by_contra hbad
  simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hbad
  have hk := le_leastScoreMin_of_underfit_loss
    (fun j : Fin (M + 1) => pcaResidualLoss (Y ω) ((Nat.le_of_lt_succ j.isLt).trans hM))
    (⟨K, Nat.lt_succ_of_le hKM⟩ : Fin (M + 1))
    (fun j => pcaResidualLoss_nonneg _ _) hg
    ((pcaResidualLoss_antitone (Y ω) G.hT (Nat.zero_le K) G.hKT).trans hbad.2)
    (fun j hj => pcaResidualLoss_underfit_gap (Y ω) G.hp G.hT G.hKT hj hbad.1) hpen
  have hval : K ≤ (pcaSelectedCount (Y ω) hM g : ℕ) := hk
  exact (not_lt_of_ge hval) hω

end Finite

section Asymptotic
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selection_underfit_count_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (hgn : ∀ᶠ n in atTop, 0 ≤ g n) :
    Tendsto (fun n => (μ n).real {ω |
      (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ) < K})
      atTop (𝓝 0) := by
  have hpen : Tendsto (fun n => loadingObservationBound K S.C S.N *
      (Real.exp ((K : ℝ) * g n) - 1)) atTop (𝓝 0) := by
    have hkg : Tendsto (fun n => (K : ℝ) * g n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hg.const_mul (K : ℝ)
    have he := (Real.continuous_exp.tendsto (0 : ℝ)).comp hkg
    simpa only [Function.comp_def, Real.exp_zero, sub_self, mul_zero] using
      (he.sub_const 1).const_mul (loadingObservationBound K S.C S.N)
  have hbound := (S.spectralFailure_tendsto K hT).add
    (selection_total_loss_tail_tendsto μ G hp hT hgrowth)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using hbound)
  filter_upwards [S.large_dimension_eventually hp, hgn, hpen.eventually_lt_const S.hd]
    with n hn hgn' hpen'
  exact (G n).selection_underfit_count_tail (hM n) hKM hgn' hpen' hn

/-- The penalty is one of the actual original formulas, not an assumed rate. -/
theorem selection_underfit_original_IC_tendsto
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨
      g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto (fun n => (μ n).real {ω |
      (pcaSelectedCount ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (hM n) (g n) : ℕ) < K})
      atTop (𝓝 0) := by
  apply selection_underfit_count_tendsto μ G hM hKM hp hT hgrowth g
    (poet_penalties_asymptotic hp hT g hg).1
  filter_upwards [hp.eventually_ge_atTop 2, hT.eventually_ge_atTop 2] with n hn ht
  exact (poet_penalty_bounds (le_min hn ht) (g n) (hg n)).1

end Asymptotic
end FixedFactorSource
end
end PoetFormal
