import PoetFormal.DCCJointResidualRefit
import PoetFormal.GramSpectrum

/-! The adjacent-gap rule of Dai and Matsuda §3.2.1 at a supplied threshold.
Index `i` in Lean denotes the paper's gap at `k = i + 1`. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

def dccEdgeGram {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  ((max N T : ℕ) : ℝ)⁻¹ • (U * Uᵀ)

theorem dccEdgeGram_posSemidef {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) :
    (dccEdgeGram U).PosSemidef :=
  scaled_spatial_gram_posSemidef U (inv_nonneg.mpr (Nat.cast_nonneg _))

def dccEdgeGap {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (hA : A.IsHermitian)
    (i : Fin (T - 1)) : ℝ :=
  orderedMatrixEigenvalues A hA ⟨i.val, by omega⟩ -
    orderedMatrixEigenvalues A hA ⟨i.val + 1, by omega⟩

def dccEdgeCandidates {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (hA : A.IsHermitian)
    (kmax : ℕ) (δ : ℝ) : Finset (Fin (T - 1)) := by
  classical
  exact Finset.univ.filter fun i => i.val + 1 < kmax ∧ δ ≤ dccEdgeGap A hA i

def dccEdgeRank {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) (kmax : ℕ) (δ : ℝ) : ℕ :=
  (dccEdgeCandidates (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian kmax δ).sup
    (fun i => i.val + 1)

/-- One Onatski calibration step. The five responses are the descending
eigenvalues from index `j` through `j + 4`, in one-based numbering. -/
def dccEdgeCalibrationThreshold (j : ℕ) (y : Fin 5 → ℝ) : ℝ :=
  let x (i : Fin 5) := (((j - 1 + i.val : ℕ) : ℝ)) ^ (2/3 : ℝ)
  let xMean := (∑ i, x i) / 5
  let yMean := (∑ i, y i) / 5
  let slope := (∑ i, (x i - xMean) * (y i - yMean)) /
    (∑ i, (x i - xMean) ^ 2)
  2 * |slope|

/-- A constant window, including zero padding, gives a zero threshold.
This is incompatible with the positive-threshold premise of the gap rule. -/
theorem dccEdgeCalibrationThreshold_eq_zero_of_const (j : ℕ) {y : Fin 5 → ℝ}
    {a : ℝ} (hy : ∀ i, y i = a) : dccEdgeCalibrationThreshold j y = 0 := by
  have hMean : (∑ i, y i) / 5 = a := by
    simp [hy, nsmul_eq_mul]
  unfold dccEdgeCalibrationThreshold
  dsimp only
  rw [hMean]
  simp [hy]

/-- With a zero threshold even zero spectral gaps qualify. The resulting
rank is the largest index examined by the source rule. -/
theorem dccEdgeRank_zero_threshold {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) (kmax : ℕ) :
    dccEdgeRank U kmax 0 = min (T - 1) (kmax - 1) := by
  classical
  let A := dccEdgeGram U
  let hA := (dccEdgeGram_posSemidef U).isHermitian
  let m := min (T - 1) (kmax - 1)
  change (dccEdgeCandidates A hA kmax 0).sup (fun i => i.val + 1) = m
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have hiMax := (Finset.mem_filter.mp hi).2.1
    exact le_min (by omega) (by omega)
  · by_cases hm : m = 0
    · simp [hm]
    have hmTime : m ≤ T - 1 := min_le_left _ _
    have hmMax : m ≤ kmax - 1 := min_le_right _ _
    let i : Fin (T - 1) := ⟨m - 1, by omega⟩
    have hSorted : Antitone (orderedMatrixEigenvalues A hA) :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_antitone (by simp)
    have hiGap : 0 ≤ dccEdgeGap A hA i := by
      apply sub_nonneg.mpr
      apply hSorted
      exact Nat.le_succ i.val
    have hi : i ∈ dccEdgeCandidates A hA kmax 0 := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ i, by dsimp [i]; omega, hiGap⟩
    calc
      m = i.val + 1 := by dsimp [i]; omega
      _ ≤ _ := Finset.le_sup (f := fun j : Fin (T - 1) => j.val + 1) hi

/-- A perturbation of operator norm at most `ε` changes any adjacent gap by at
most `2ε`, including at repeated eigenvalues. -/
theorem dccEdgeGap_sub_abs_le {T : ℕ} (A B : Matrix (Fin T) (Fin T) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hε : ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (A - B)‖ ≤ ε)
    (i : Fin (T - 1)) : |dccEdgeGap A hA i - dccEdgeGap B hB i| ≤ 2 * ε := by
  have hRev : ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (B - A)‖ ≤ ε := by
    rwa [map_sub, norm_sub_rev, ← map_sub]
  have hUpper (k : Fin T) :=
    (orderedMatrixEigenvalues_sub_le_norm A B hA hB k).trans hε
  have hLower (k : Fin T) :=
    (orderedMatrixEigenvalues_sub_le_norm B A hB hA k).trans hRev
  change |(orderedMatrixEigenvalues A hA ⟨i.val, by omega⟩ -
      orderedMatrixEigenvalues A hA ⟨i.val + 1, by omega⟩) -
    (orderedMatrixEigenvalues B hB ⟨i.val, by omega⟩ -
      orderedMatrixEigenvalues B hB ⟨i.val + 1, by omega⟩)| ≤ 2 * ε
  apply abs_le.mpr
  constructor <;> linarith [hUpper ⟨i.val, by omega⟩, hUpper ⟨i.val + 1, by omega⟩,
    hLower ⟨i.val, by omega⟩, hLower ⟨i.val + 1, by omega⟩]

/-- Separation identifies the entire set of gaps in the source display.
The maximum-gap-index convention consequently selects rank one. -/
theorem dccEdgeRank_eq_one_of_separated_gaps {N T : ℕ}
    (U : Matrix (Fin T) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ)
    (hA : A.IsHermitian) (hT : 2 ≤ T) {kmax : ℕ} (hkmax : 1 < kmax) {δ ε : ℝ}
    (hε : ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (A - dccEdgeGram U)‖ ≤ ε)
    (hFirst : δ + 2 * ε ≤ dccEdgeGap A hA ⟨0, by omega⟩)
    (hRest : ∀ i : Fin (T - 1), 0 < i.val → i.val + 1 < kmax →
      dccEdgeGap A hA i + 2 * ε < δ) :
    dccEdgeCandidates (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian kmax δ =
      {⟨0, by omega⟩} ∧ dccEdgeRank U kmax δ = 1 := by
  classical
  let first : Fin (T - 1) := ⟨0, by omega⟩
  have hGap (i : Fin (T - 1)) := abs_le.mp
    (dccEdgeGap_sub_abs_le A (dccEdgeGram U) hA (dccEdgeGram_posSemidef U).isHermitian hε i)
  have hCandidates :
      dccEdgeCandidates (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian kmax δ = {first} := by
    ext i
    simp only [dccEdgeCandidates, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hiMax, hiGap⟩
      apply Fin.ext
      change i.val = 0
      by_contra hne
      have hi := hRest i (Nat.pos_of_ne_zero hne) hiMax
      linarith [(hGap i).1]
    · rintro rfl
      exact ⟨hkmax, by linarith [(hGap first).2]⟩
  exact ⟨hCandidates, by simp [dccEdgeRank, hCandidates, first]⟩

theorem singleColumnGram_tail_zero {T : ℕ}
    (F : Matrix (Fin T) (Fin 1) ℝ) {c : ℝ} (hc : 0 ≤ c) (j : Fin T)
    (hj : 0 < j.val) :
    orderedMatrixEigenvalues (c • (F * Fᵀ))
      (scaled_spatial_gram_posSemidef F hc).isHermitian j = 0 := by
  have hPoly := Matrix.charpoly_mul_comm' F (c • Fᵀ)
  simp only [Fintype.card_fin, Matrix.mul_smul, Matrix.smul_mul] at hPoly
  have hList := ordered_eigenvalues_padded_eq _ _
    (scaled_spatial_gram_posSemidef F hc) (scaled_time_gram_posSemidef F hc) hPoly
  have hEntry := congrArg (fun l : List ℝ => l[j.val]?) hList
  rw [List.getElem?_append_left (by simp),
    List.getElem?_append_right (by simpa using Nat.succ_le_of_lt hj)] at hEntry
  have hIndex : j.val - 1 < T := by omega
  simpa [List.getElem?_ofFn, j.isLt, hIndex] using hEntry

theorem singleColumnGram_leading_eq_energy {T : ℕ} (hT : 0 < T)
    (F : Matrix (Fin T) (Fin 1) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    orderedMatrixEigenvalues (c • (F * Fᵀ))
      (scaled_spatial_gram_posSemidef F hc).isHermitian ⟨0, hT⟩ =
        c * ∑ t : Fin T, F t 0 ^ 2 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := c • (Fᵀ * F)
  have hA : A.IsHermitian := (scaled_time_gram_posSemidef F hc).isHermitian
  have hLead := scaled_gram_ordered_eigenvalues_eq F hc (show 1 ≤ T by omega) le_rfl (0 : Fin 1)
  change orderedMatrixEigenvalues (c • (F * Fᵀ))
    (scaled_spatial_gram_posSemidef F hc).isHermitian ⟨0, hT⟩ =
      orderedMatrixEigenvalues A hA 0 at hLead
  have hTrace : A.trace = orderedMatrixEigenvalues A hA 0 := by
    rw [Matrix.trace_eq_sum_roots_charpoly_of_splits hA.splits_charpoly,
      orderedMatrixEigenvalues_roots A hA]
    simp
  rw [hLead, ← hTrace]
  simp [A, Matrix.trace, Matrix.mul_apply, pow_two]

/-- A single signal column with a separated leading eigenvalue gives the
unique source candidate, if the rest of the Gram matrix is small. -/
theorem dccEdgeRank_eq_one_of_singleColumnGram {N T : ℕ}
    (U : Matrix (Fin T) (Fin N) ℝ) (F : Matrix (Fin T) (Fin 1) ℝ)
    (hT : 2 ≤ T) {kmax : ℕ} (hkmax : 1 < kmax) {δ ε c : ℝ} (hc : 0 ≤ c)
    (hε : ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ)
      (c • (F * Fᵀ) - dccEdgeGram U)‖ ≤ ε)
    (hFirst : δ + 2 * ε ≤ c * ∑ t : Fin T, F t 0 ^ 2)
    (hRest : 2 * ε < δ) : dccEdgeRank U kmax δ = 1 := by
  apply (dccEdgeRank_eq_one_of_separated_gaps U _ (scaled_spatial_gram_posSemidef F hc).isHermitian
    hT hkmax hε ?_ ?_).2
  · have hSecond := singleColumnGram_tail_zero F hc ⟨1, by omega⟩ (by change 0 < 1; omega)
    simpa [dccEdgeGap, hSecond, singleColumnGram_leading_eq_energy (by omega : 0 < T) F hc]
      using hFirst
  · intro i hi _
    have hThis := singleColumnGram_tail_zero F hc ⟨i.val, by omega⟩ hi
    have hNext := singleColumnGram_tail_zero F hc ⟨i.val + 1, by omega⟩
      (by change 0 < i.val + 1; omega)
    unfold dccEdgeGap
    rw [hThis, hNext]
    simpa using hRest

/-- Controls the selection failure directly by the signal energy, the
remaining Gram matrix and the threshold, allowing a data-dependent threshold. -/
theorem dccEdgeRank_tendsto_one_under_singleColumnGram {N : ℕ → ℕ}
    (U : ∀ n, JointBiasPath → Matrix (Fin n) (Fin (N n)) ℝ)
    (F : ∀ n, JointBiasPath → Matrix (Fin n) (Fin 1) ℝ)
    (kmax : ℕ → ℕ) (δ : ℕ → JointBiasPath → ℝ)
    (c ε : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hkmax : ∀ᶠ n in atTop, 1 < kmax n)
    (hBad : Tendsto (fun n => jointBiasLaw.real {w |
      ε n < ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (c n • (F n w * (F n w)ᵀ) - dccEdgeGram (U n w))‖ ∨
      c n * (∑ t : Fin n, F n w t 0 ^ 2) < δ n w + 2 * ε n ∨
      δ n w ≤ 2 * ε n}) atTop (𝓝 0)) :
    Tendsto (fun n =>
      jointBiasLaw.real {w | dccEdgeRank (U n w) (kmax n) (δ n w) ≠ 1}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hBad
  filter_upwards [hkmax, eventually_ge_atTop 2] with n hk hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hWrong
  by_contra hGood
  simp only [Set.mem_ofPred_eq, not_or, not_lt, not_le] at hGood
  exact hWrong (dccEdgeRank_eq_one_of_singleColumnGram (U n w) (F n w) hn hk (hc n)
    hGood.1 hGood.2.1 hGood.2.2)

/-- Outside a set of vanishing probability, selecting rank one gives the
same forecast as the rank-one branch. The lower bound survives selection. -/
theorem dccEdgeSelectedForecast_terminal_risk {N : ℕ → ℕ}
    (U : ∀ n, JointBiasPath → Matrix (Fin n) (Fin (N n)) ℝ)
    (kmax : ℕ → ℕ) (δ : ℕ → JointBiasPath → ℝ)
    (rankOneForecast selectedForecast : ℕ → JointBiasPath → Matrix (Fin 2) (Fin 2) ℝ)
    (a : Fin 2 → ℝ)
    (hAgree : ∀ n w, dccEdgeRank (U n w) (kmax n) (δ n w) = 1 →
      selectedForecast n w = rankOneForecast n w)
    (hSelection : Tendsto (fun n =>
      jointBiasLaw.real {w | dccEdgeRank (U n w) (kmax n) (δ n w) ≠ 1}) atTop (𝓝 0))
    (hLower : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w |
      (1/16000 : ℝ) ≤ ‖rankOneForecast n w - jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖}) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w |
      (1/16000 : ℝ) ≤ ‖selectedForecast n w - jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖} := by
  obtain ⟨c, hc, hcLower⟩ := hLower
  have hSmall := hSelection.eventually (gt_mem_nhds (show 0 < c / 2 by positivity))
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hcLower, hSmall] with n hn hnSmall
  let B := {w | (1/16000 : ℝ) ≤ ‖selectedForecast n w -
    jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖}
  let E := {w | dccEdgeRank (U n w) (kmax n) (δ n w) ≠ 1}
  have hSub : {w | (1/16000 : ℝ) ≤ ‖rankOneForecast n w -
      jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖} ⊆ B ∪ E := by
    intro w hw
    by_cases h : dccEdgeRank (U n w) (kmax n) (δ n w) = 1
    · apply Or.inl
      simpa only [B, Set.mem_ofPred_eq, hAgree n w h] using hw
    · exact Or.inr h
  have hm := (measureReal_mono (μ := jointBiasLaw) hSub).trans
    (measureReal_union_le (μ := jointBiasLaw) B E)
  change jointBiasLaw.real E < c / 2 at hnSmall
  change c / 2 ≤ jointBiasLaw.real B
  linarith

end
end PoetFormal.DCC
