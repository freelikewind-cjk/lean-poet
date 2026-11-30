import PoetFormal.DCCRankSelectedOpenRefit
import PoetFormal.DCCAuxInnovationVariation

/-! Actual same-sample residuals on the third row of the fixed-date witness. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

/-- Step 4b input, extended by zero outside the T observed rows. -/
def fullBiasAuxExtractedSample {d T : ℕ} (i : Fin d) (m : ℕ) (A g : Fin (2+d) → ℝ)
    (f : Fin T → ℝ) (w : FullBiasRankSample d T) (k : ℕ) : ℝ :=
  if hk : k < T then fullBiasSelectedSofarPanelResiduals m A g f w ⟨k,hk⟩ (finSumFinEquiv (Sum.inr i)) else 0

set_option maxHeartbeats 700000 in
/-- Orthogonality of the observed signs controls the entire selected auxiliary
row, even if the panel dimension grows faster than the number of observations. -/
theorem fullBiasAuxExtractedSample_tail {d T m : ℕ} (hT : 0 < T) (i : Fin d) (hi : m ≤ i.val)
    (A : Fin (2+d) → ℝ) (g : FullBiasRankSample d T → Fin (2+d) → ℝ)
    (f : FullBiasRankSample d T → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) (g w) (f w)) {δ : ℝ} (hδ : 0 < δ) :
    (fullBiasRankSampleLaw d T).real {w | ∃ k < T, δ ≤
      |fullBiasAuxExtractedSample i m A (g w) (f w) w k-fullBiasAuxSampleShock i k w.1.1.2|} ≤
        2*fullBiasShockRadius^2/((T : ℝ)*δ^2) := by
  let row : Fin (2+d) := finSumFinEquiv (Sum.inr i)
  let b := fullBiasScaledLatentLoading d m
  have hb : b row = 0 := by
    simp [b,row,fullBiasScaledLatentLoading,fullBiasSparseLatentLoading,not_lt.mpr hi]
  let ν := uniformOn (Set.univ : Set (SignState T))
  let μ := (fullBiasCoupledPathLaw d).prod ν
  let J := (SeedPath 3 × (ℕ → FullBiasCompactState d)) × SignState T
  have hMe (t : Fin T) : Measurable (fun u : J => fullBiasAuxSampleShock i t.val u.1.2) := by
    have hF : Measurable (fun u : J => u.1.2) := measurable_snd.comp measurable_fst
    have hv : Measurable (fun w : ℕ → FullBiasCompactState d => w (t.val+1)) := measurable_pi_apply _
    exact (fullBiasCompactShock_continuous (Sum.inr i)).measurable.comp (hv.comp hF)
  have hBound := signedProtectedResidual_tail_product hT μ
    (fun u s => fullBiasRankObservation A b (u,s)) (fun _ => row) (fun _ => A row)
    (fun u _ t => fullBiasAuxSampleShock i t.val u.1.2)
    (fun u s _ t => by
      simp only [fullBiasRankObservation,Matrix.add_apply,Matrix.vecMulVec_apply,hb,mul_zero,add_zero]
      rw [add_comm]
      simp [row,fullBiasMixedNoisePanel,fullBiasAuxSampleShock])
    (fun _ t => hMe t)
    fullBiasShockRadius_nonneg (fun u _ t => fullBiasCompactShock_abs_le _ _)
    (mul_le_mul_of_nonneg_left (show fullBiasShockRadius ≤ fullBiasMixedNoiseBound by
      unfold fullBiasMixedNoiseBound; linarith) (Nat.cast_nonneg T)) hδ
    (fun u s => g (u,s)) (fun u s => f (u,s)) (fun u s => hMin (u,s))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hBound
  rintro w ⟨k,hk,h⟩
  refine ⟨0,⟨k,hk⟩,?_⟩
  simpa only [fullBiasAuxExtractedSample,dite_eq_left hk,fullBiasSelectedSofarPanelResiduals,
    b,row,Prod.mk.eta] using h

theorem fullBiasAuxExtractedSample_tendsto (d m : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (hi : ∀ᶠ n in atTop, m n ≤ (i n).val) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
      ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (fullBiasRankSampleLaw (d n) n).real {w | ∃ k < n, δ ≤
      |fullBiasAuxExtractedSample (i n) (m n) (A n) (g n w) (f n w) w k-
        fullBiasAuxSampleShock (i n) k w.1.1.2|}) atTop (𝓝 0) := by
  have hRate := (tendsto_const_div_atTop_nhds_zero_nat (2*fullBiasShockRadius^2)).div_const (δ^2)
  simp only [zero_div,div_div] at hRate
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hRate
  filter_upwards [hi,eventually_gt_atTop (0 : ℕ)] with n hn hpos
  exact fullBiasAuxExtractedSample_tail hpos (i n) hn (A n) (g n) (f n) (hMin n) hδ

end

end PoetFormal.DCC
