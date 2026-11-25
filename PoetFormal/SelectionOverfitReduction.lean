import PoetFormal.SelectionNoiseSpectrum

/-! # Reducing actual overfitting to residual energy and noise spectrum

These are finite deterministic and outer-probability statements. The remaining
source problem is to bound their two events at the ORIGINAL IC penalty scale.
No spectral rate or positive residual floor is inserted into the source model.
-/
open MeasureTheory
open scoped Matrix
namespace PoetFormal
noncomputable section

def noiseSelectionScale {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram U)‖ / p

theorem noiseSelectionScale_nonneg {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) :
    0 ≤ noiseSelectionScale U := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

theorem pcaSelectedCount_le_of_noise {p T K M : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) (hM : M ≤ T) (hKM : K ≤ M)
    {v g : ℝ} (hv : 0 < v)
    (hfloor : v ≤ pcaResidualLoss (B * Fᵀ + U) hM)
    (hnoise : noiseSelectionScale U / v < g) :
    (pcaSelectedCount (B * Fᵀ + U) hM g : ℕ) ≤ K := by
  let Y := B * Fᵀ + U
  let j := pcaSelectedCount Y hM g
  let k : Fin (M + 1) := ⟨K, Nat.lt_succ_of_le hKM⟩
  have hf (i : Fin (M + 1)) : v ≤ pcaResidualLoss Y ((Nat.le_of_lt_succ i.isLt).trans hM) :=
    hfloor.trans (pcaResidualLoss_antitone Y hT (Nat.le_of_lt_succ i.isLt) hM)
  by_contra h
  have hj : K < j.val := lt_of_not_ge h
  have hd : (0 : ℝ) < (j : ℝ) - K := by
    have h' : (K : ℝ) < j := by exact_mod_cast hj
    linarith
  have hgain := pcaResidualLoss_overfit_gain_le_noise B F U hT (Nat.le_of_lt hj)
    ((Nat.le_of_lt_succ j.isLt).trans hM)
  have hlog := log_overfit_gain (hv.trans_le (hf k)) hv (hf j)
    (mul_nonneg hd.le (noiseSelectionScale_nonneg U)) hgain
  have hpen := mul_lt_mul_of_pos_left hnoise hd
  have he : (((j : ℝ) - K) * noiseSelectionScale U) / v =
      ((j : ℝ) - K) * (noiseSelectionScale U / v) := by ring
  rw [he] at hlog
  have hmin := pcaSelectedCount_log_min Y hM g (fun i => hv.trans_le (hf i)) k
  change Real.log (pcaResidualLoss Y ((Nat.le_of_lt_succ j.isLt).trans hM)) + (j : ℝ) * g ≤
    Real.log (pcaResidualLoss Y (hKM.trans hM)) + (K : ℝ) * g at hmin
  nlinarith

theorem pcaSelectedCount_overfit_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p T K M : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Ω → Matrix (Fin T) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) (hM : M ≤ T) (hKM : K ≤ M)
    {v g : ℝ} (hv : 0 < v) :
    μ.real {ω | K < (pcaSelectedCount (B * (F ω)ᵀ + U ω) hM g : ℕ)} ≤
      μ.real {ω | pcaResidualLoss (B * (F ω)ᵀ + U ω) hM < v} +
        μ.real {ω | v * g ≤ noiseSelectionScale (U ω)} := by
  let A := {ω | pcaResidualLoss (B * (F ω)ᵀ + U ω) hM < v}
  let D := {ω | v * g ≤ noiseSelectionScale (U ω)}
  apply (measureReal_mono (μ := μ) (s₂ := A ∪ D) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hbad
  simp only [A, D, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hbad
  have hn : noiseSelectionScale (U ω) / v < g := (div_lt_iff₀ hv).mpr (by simpa [mul_comm] using hbad.2)
  exact (not_lt_of_ge (pcaSelectedCount_le_of_noise B (F ω) (U ω) hT hM hKM hv hbad.1 hn)) hω

end
end PoetFormal
