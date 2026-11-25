import PoetFormal.FactorSelectionTail
import PoetFormal.FactorRecoveryAsymptotic

/-! # Underfitting loss from the original strong-factor source conditions

The underfit event required by FactorSelectionTail is now bounded from source
conditions, without assuming an estimated loss gap. The overfit event remains
a different obligation and is not addressed by this bound.
-/

open MeasureTheory Filter
open scoped Matrix Topology
namespace PoetFormal
noncomputable section

theorem pcaResidualLoss_antitone {p T j k : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) (hjk : j ≤ k) (hk : k ≤ T) :
    pcaResidualLoss Y hk ≤ pcaResidualLoss Y (hjk.trans hk) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    exact (pcaResidualLoss_step_le Y hk hT).trans (ih ((Nat.le_succ k).trans hk))

theorem pcaResidualLoss_underfit_gap {p T K j : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (hT : 0 < T)
    (hK : K ≤ T) (hj : j < K) {d : ℝ}
    (heigen : ∀ i : Fin K, d * (p : ℝ) ≤ pcaEigenvalues Y hK i) :
    d ≤ pcaResidualLoss Y ((Nat.le_of_lt hj).trans hK) - pcaResidualLoss Y hK := by
  have hs : j + 1 ≤ T := (Nat.succ_le_of_lt hj).trans hK
  have hstep := pcaResidualLoss_step Y hs hT
  have hm := pcaResidualLoss_antitone Y hT (Nat.succ_le_of_lt hj) hK
  have he := heigen ⟨j, hj⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd : d ≤ timeEigenvalues Y ⟨j, hs⟩ / (p : ℝ) :=
    (le_div_iff₀ hp').mpr he
  linarith

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

/-- Wrapper of the existing source spectral bound for the actual observation
matrix used by the count selector. No loss/eigenvalue rate is a hypothesis. -/
theorem selection_spectrum_tail (G : FixedFactorSource Ω E μ p T K S)
    (hlarge : S.N ≤ 2 * S.d * (p : ℝ)) :
    μ.real {ω | ∃ k : Fin K,
      pcaEigenvalues (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT k < S.d * (p : ℝ)} ≤
      S.spectralFailure K T := by
  have h := observed_pca_bad_spectrum_tail_of_source μ G.Z G.B G.f G.u G.hp G.hT G.hKp G.hKT
    G.stationary G.measurable_Z G.measurable_f G.measurable_u S.hC G.loading_bound
    S.hbf S.hrf S.hbu S.hru S.hc S.hr S.hd G.factor_tail G.residual_tail G.mixing
    G.factor_moment G.cross_moment G.strong_factor S.hN G.noise_row_bound hlarge
  have he ω := factorObservation_window (T := T) G.Z G.B G.f G.u ω
  dsimp only at h
  simp only [he] at h
  exact h

theorem selection_underfit_loss_tail (G : FixedFactorSource Ω E μ p T K S)
    (hlarge : S.N ≤ 2 * S.d * (p : ℝ)) :
    μ.real {ω | ∃ j : Fin K,
      pcaResidualLoss (G.B * (G.factors ω)ᵀ + G.residuals ω)
          ((Nat.le_of_lt j.isLt).trans G.hKT) -
        pcaResidualLoss (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT < S.d} ≤
      S.spectralFailure K T := by
  apply (measureReal_mono (μ := μ) (s₂ := {ω | ∃ k : Fin K,
    pcaEigenvalues (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT k < S.d * (p : ℝ)}) ?_).trans
      (G.selection_spectrum_tail hlarge)
  rintro ω ⟨j, hj⟩
  by_contra hbad
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hbad
  exact (not_lt_of_ge (pcaResidualLoss_underfit_gap _ G.hp G.hT G.hKT j.isLt hbad)) hj

/-- The underfit loss-gap failure vanishes on the original triangular array. -/
theorem selection_underfit_loss_tendsto {Ωs Es : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] [∀ n, MeasurableSpace (Es n)]
    (μs : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (μs n)]
    {ps Ts : ℕ → ℕ} (G : ∀ n, FixedFactorSource (Ωs n) (Es n) (μs n) (ps n) (Ts n) K S)
    (hp : Tendsto ps atTop atTop) (hT : Tendsto Ts atTop atTop) :
    Tendsto (fun n => (μs n).real {ω | ∃ j : Fin K,
      pcaResidualLoss ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω)
          ((Nat.le_of_lt j.isLt).trans (G n).hKT) -
        pcaResidualLoss ((G n).B * ((G n).factors ω)ᵀ + (G n).residuals ω) (G n).hKT < S.d})
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (S.spectralFailure_tendsto K hT)
  filter_upwards [S.large_dimension_eventually hp] with n hn
  exact (G n).selection_underfit_loss_tail hn

end FixedFactorSource
end
end PoetFormal
