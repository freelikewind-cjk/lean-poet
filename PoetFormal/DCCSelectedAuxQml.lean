import PoetFormal.DCCAuxQmlPanel
import PoetFormal.DCCSelectedAuxSample

/-! Same-sample GARCH fit and standardized innovations on an auxiliary
row outside the latent loading support. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace PoetFormal.DCC

noncomputable section

/-- The full initialized marginal GARCH input fitted to the panel used in
step 4b, with all coordinates and all observations retained. -/
def fullBiasSelectedGarchInput {d n : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin n → ℝ)
    (w : FullBiasRankSample d n) (fit : Fin (2+d) → (Fin n → ℝ) → MarginalQmlParam) :
    MarginalGarchInputs (2+d) 1 1 :=
  let x := fullBiasSelectedSofarPanelResiduals m A g f w
  initializedResidualGarchInput (fun row => fit row (fun j => x j row)) (finiteResidualPairPath x)

private theorem auxFinitePath_eq {d n : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin n → ℝ)
    (w : FullBiasRankSample d n) (i : Fin d) (k : ℕ) :
    finiteResidualPairPath (fullBiasSelectedSofarPanelResiduals m A g f w) ((k : ℤ)+1)
      (finSumFinEquiv (Sum.inr i)) = fullBiasAuxExtractedSample i m A g f w k := by
  by_cases hk : k < n
  · have ht : (0 : ℤ) < (k : ℤ)+1 ∧ (k : ℤ)+1 ≤ (n : ℤ) := by omega
    simp [finiteResidualPairPath,fullBiasAuxExtractedSample,ht,hk]
  · simp [finiteResidualPairPath,fullBiasAuxExtractedSample,hk]

theorem fullBiasSelectedGarchInput_auxVariance {d n : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin n → ℝ)
    (w : FullBiasRankSample d n) (fit : Fin (2+d) → (Fin n → ℝ) → MarginalQmlParam)
    (i : Fin d) (k : ℕ) :
    let row : Fin (2+d) := finSumFinEquiv (Sum.inr i)
    (fullBiasSelectedGarchInput m A g f w fit).variance ((k : ℤ)+1) row =
      marginalQmlVariance (fit row (fun j => fullBiasSelectedSofarPanelResiduals m A g f w j row))
        (fullBiasAuxExtractedSample i m A g f w) k := by
  intro row
  have ht : (0 : ℤ) < (k : ℤ)+1 := by omega
  have hData := funext (auxFinitePath_eq m A g f w i)
  simp only [row,fullBiasSelectedGarchInput,initializedResidualGarchInput,ht,ite_true,
    add_sub_cancel_right,Int.toNat_natCast,hData]

theorem fullBiasSelectedGarchInput_auxShock {d n : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin n → ℝ)
    (w : FullBiasRankSample d n) (fit : Fin (2+d) → (Fin n → ℝ) → MarginalQmlParam)
    (i : Fin d) (k : ℕ) :
    let row : Fin (2+d) := finSumFinEquiv (Sum.inr i)
    let G := fullBiasSelectedGarchInput m A g f w fit
    standardizedMarginalShock G ((k : ℤ)+1) row =
      fullBiasAuxExtractedSample i m A g f w k/Real.sqrt (G.variance ((k : ℤ)+1) row) := by
  intro row G
  have ht : (0 : ℤ) < (k : ℤ)+1 := by omega
  change (if 0 < (k : ℤ)+1 then finiteResidualPairPath _ ((k : ℤ)+1) row else 0)/_ = _
  rw [ite_eq_left ht,auxFinitePath_eq m A g f w i k]
  rfl

/-- The fitted variances include the one-step prediction at calendar date
`n+1`; fitted shocks cover the `n` observed dates. Both are computed from
the same SOFAR residual panel that enters the full-dimensional correlation fit. -/
theorem fullBiasSelectedAuxQml_variance_and_shock_tendsto
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
      ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n row (z : ℕ → ℝ) ψ,
      marginalQmlLoss (fit n row (fun j => z j.val)) z n ≤ marginalQmlLoss ψ z n)
    {ε : ℝ} (hε : 0 < ε) :
    let G n (w : FullBiasRankSample (d n) n) := fullBiasSelectedGarchInput (m n) (A n) (g n w) (f n w) w (fit n)
    let row n : Fin (2+d n) := finSumFinEquiv (Sum.inr (i n))
    Tendsto (fun n => (fullBiasRankSampleLaw (d n) n).real {w | ∃ k ≤ n,
      ε ≤ |(G n w).variance ((k : ℤ)+1) (row n)-1|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (fullBiasRankSampleLaw (d n) n).real {w | ∃ k < n,
      ε ≤ |standardizedMarginalShock (G n w) ((k : ℤ)+1) (row n)-
        fullBiasAuxSampleShock (i n) k w.1.1.2|}) atTop (𝓝 0) := by
  let panel n (w : FullBiasRankSample (d n) n) := fullBiasSelectedSofarPanelResiduals (m n) (A n) (g n w) (f n w) w
  have hData (e : ℝ) (he : 0 < e) :
      Tendsto (fun n => (fullBiasRankSampleLaw (d n) n).real {w | ∃ j : Fin n, e ≤
        |panel n w j (finSumFinEquiv (Sum.inr (i n)))-fullBiasAuxSampleShock (i n) j.val w.1.1.2|}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (fullBiasAuxExtractedSample_tendsto d m i hi A g f hMin he)
    refine .of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨j,h⟩
    exact ⟨j.val,j.isLt,by simpa only [fullBiasAuxExtractedSample,dite_eq_left j.isLt] using h⟩
  exact fullBiasAuxQml_panel_variance_and_shock_tendsto (fun n => fullBiasRankSampleLaw (d n) n) d i
    (fun _ w => w.1.1.2) (fun n => fullBiasRankSampleLaw_path (d n) n) panel fit hFit hData hε

end
end PoetFormal.DCC
