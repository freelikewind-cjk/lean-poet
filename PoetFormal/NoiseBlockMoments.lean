import PoetFormal.SelectionNoiseSpectrum
import PoetFormal.FixedFactorSource

/-! # Fourth-moment control of actual noise blocks

No independence of entries, columns, or blocks is assumed. The source input
is precisely the centered inner-product fourth moment in Assumption 3.4(ii).
-/
open MeasureTheory
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

def matrixEntryFourthSum {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 4

theorem matrix_frobenius_fourth_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    matrixFrobenius A ^ 4 ≤ (p : ℝ) * q * matrixEntryFourthSum A := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin q))
    (fun ij => A ij.1 ij.2 ^ 2) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, ← pow_mul,
    Fintype.sum_prod_type] at h
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, matrixFrobenius_sq]
  simpa only [matrixEntrySquareSum, matrixEntryFourthSum, mul_comm] using h

theorem matrix_frobenius_fourth_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p q : ℕ}
    (A : Ω → Matrix (Fin p) (Fin q) ℝ)
    (hi : ∀ i j, Integrable (fun ω => A ω i j ^ 4) μ)
    {L a : ℝ} (ha : 0 < a) (hm : ∀ i j, (∫ ω, A ω i j ^ 4 ∂μ) ≤ L) :
    μ.real {ω | a < matrixFrobenius (A ω)} ≤ ((p : ℝ) * q) ^ 2 * L / a ^ 4 := by
  let Q := fun ω => ((p : ℝ) * q) * matrixEntryFourthSum (A ω)
  have hint : Integrable Q μ :=
    (integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hi i j))).const_mul _
  have hpos : ∀ ω, 0 ≤ Q ω := by
    intro ω
    dsimp [Q, matrixEntryFourthSum]
    positivity
  have hmean : (∫ ω, Q ω ∂μ) ≤ ((p : ℝ) * q) ^ 2 * L := by
    dsimp [Q, matrixEntryFourthSum]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hm i j
    have hb := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (p : ℝ) * q by positivity)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      pow_two, mul_assoc] using hb
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hpos) hint (a ^ 4)
  apply (measureReal_mono (μ := μ) (s₂ := {ω | a ^ 4 ≤ Q ω}) ?_).trans
    ((le_div_iff₀ (pow_pos ha 4)).mpr (by nlinarith only [hmarkov, hmean]))
  intro ω hω
  exact (pow_le_pow_left₀ ha.le hω.le 4).trans (matrix_frobenius_fourth_le (A ω))

def noiseBlock {p T b : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) (t : Fin b → Fin T) :
    Matrix (Fin p) (Fin b) ℝ := Matrix.of fun i j => U i (t j)

def noiseBlockMeanGram {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p T b : ℕ} (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin b → Fin T) :
    Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j => ∫ ω, ∑ k, U ω k (t i) * U ω k (t j) ∂μ

theorem noise_block_centered_entry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p T b : ℕ} (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin b → Fin T)
    (ω : Ω) (i j : Fin b) :
    ((noiseBlock (U ω) t)ᵀ * noiseBlock (U ω) t - noiseBlockMeanGram μ U t) i j =
      residualGramFluctuation μ U (t i) (t j) ω := by
  simp only [noiseBlock, noiseBlockMeanGram, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, residualGramFluctuation]

theorem residualGramFluctuation_raw_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p T : ℕ} (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p)
    (s t : Fin T) {M : ℝ}
    (hi : Integrable (fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4) μ)
    (hm : (∫ ω, (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 ∂μ) ≤ M) :
    Integrable (fun ω => residualGramFluctuation μ U s t ω ^ 4) μ ∧
      (∫ ω, residualGramFluctuation μ U s t ω ^ 4 ∂μ) ≤ (p : ℝ) ^ 2 * M := by
  have hpR : (p : ℝ) ≠ 0 := by positivity
  have hs : (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  have he : (fun ω => residualGramFluctuation μ U s t ω ^ 4) =
      fun ω => (p : ℝ) ^ 2 * (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 := by
    funext ω
    rw [div_pow, hs]
    field_simp
  rw [he]
  exact ⟨hi.const_mul _, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)⟩

theorem noise_blocks_fluctuation_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p T b N : ℕ}
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (times : Fin N → Fin b → Fin T)
    (hi : ∀ s t, Integrable (fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4) μ)
    {M a : ℝ} (ha : 0 < a)
    (hm : ∀ s t, (∫ ω, (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 ∂μ) ≤ M) :
    μ.real {ω | ∃ k, a < matrixFrobenius
      ((noiseBlock (U ω) (times k))ᵀ * noiseBlock (U ω) (times k) - noiseBlockMeanGram μ U (times k))} ≤
      (N : ℝ) * b ^ 4 * p ^ 2 * M / a ^ 4 := by
  have htail (k : Fin N) : μ.real {ω | a < matrixFrobenius
      ((noiseBlock (U ω) (times k))ᵀ * noiseBlock (U ω) (times k) - noiseBlockMeanGram μ U (times k))} ≤
      ((b : ℝ) * b) ^ 2 * ((p : ℝ) ^ 2 * M) / a ^ 4 := by
    refine matrix_frobenius_fourth_tail μ _ ?_ ha ?_
    · intro i j
      simpa only [noise_block_centered_entry] using
        (residualGramFluctuation_raw_fourth μ U hp (times k i) (times k j) (hi _ _) (hm _ _)).1
    · intro i j
      simpa only [noise_block_centered_entry] using
        (residualGramFluctuation_raw_fourth μ U hp (times k i) (times k j) (hi _ _) (hm _ _)).2
  have he : {ω | ∃ k, a < matrixFrobenius
      ((noiseBlock (U ω) (times k))ᵀ * noiseBlock (U ω) (times k) - noiseBlockMeanGram μ U (times k))} =
      ⋃ k, {ω | a < matrixFrobenius
      ((noiseBlock (U ω) (times k))ᵀ * noiseBlock (U ω) (times k) - noiseBlockMeanGram μ U (times k))} := by
    ext ω; simp
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun k _ => htail k).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end
end PoetFormal
