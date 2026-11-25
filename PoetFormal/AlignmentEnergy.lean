import PoetFormal.FrobeniusEnergy
import PoetFormal.FactorPCA

/-! # Deterministic energy control of the factor alignment

Normalization and recovery error control the size of R. No boundedness or
orthogonality assumption on the unknown alignment matrix is introduced.
-/

open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {T K : ℕ}

def factorSampleGram (F : Matrix (Fin T) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (T : ℝ)⁻¹ • (Fᵀ * F)

theorem factorSampleGram_congruence (F : Matrix (Fin T) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) :
    Rᵀ * factorSampleGram F * R = factorSampleGram (F * R) := by
  simp only [factorSampleGram, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

theorem factorSampleGram_normalized (Q : Matrix (Fin T) (Fin K) ℝ) (hT : 0 < T)
    (hQ : Qᵀ * Q = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ)) : factorSampleGram Q = 1 := by
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hT
  simp only [factorSampleGram, hQ, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem factorSampleGram_energy_control (F : Matrix (Fin T) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) :
    |matrixFrobenius (F * R) ^ 2 / (T : ℝ) - matrixFrobenius R ^ 2| ≤
      matrixFrobenius (factorSampleGram F - 1) * matrixFrobenius R ^ 2 := by
  have he : (Rᵀ * (factorSampleGram F - 1) * R).trace =
      matrixFrobenius (F * R) ^ 2 / (T : ℝ) - matrixFrobenius R ^ 2 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub,
      factorSampleGram_congruence, factorSampleGram, Matrix.trace_smul,
      trace_transpose_mul_eq_energy, trace_transpose_mul_eq_energy]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have ht : (Rᵀ * (factorSampleGram F - 1) * R).trace =
      ((factorSampleGram F - 1) * (R * Rᵀ)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [← he, ht]
  have hi := frobenius_inner_bound (factorSampleGram F - 1)ᵀ (R * Rᵀ)
  simp only [Matrix.transpose_transpose, matrixFrobenius_transpose] at hi
  apply hi.trans
  have hm := matrixFrobenius_mul_le R Rᵀ
  rw [matrixFrobenius_transpose] at hm
  simpa only [pow_two] using mul_le_mul_of_nonneg_left hm (matrixFrobenius_nonneg _)

theorem alignment_energy_bound (F Q : Matrix (Fin T) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (hT : 0 < T)
    (hQ : Qᵀ * Q = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ))
    (hcov : matrixFrobenius (factorSampleGram F - 1) ≤ 1 / 2) :
    matrixFrobenius R ^ 2 ≤ 4 * (K : ℝ) + 4 * (matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ)) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have he := factorSampleGram_energy_control F R
  have hhalf : matrixFrobenius R ^ 2 / 2 ≤ matrixFrobenius (F * R) ^ 2 / (T : ℝ) := by
    have hl := (abs_le.mp he).1
    have hm := mul_le_mul_of_nonneg_right hcov (sq_nonneg (matrixFrobenius R))
    linarith
  have hn : matrixFrobenius (F * R) ≤ matrixFrobenius Q + matrixFrobenius (Q - F * R) := by
    simpa only [sub_sub_cancel] using matrixFrobenius_sub_le Q (Q - F * R)
  have hs : matrixFrobenius (F * R) ^ 2 ≤
      2 * matrixFrobenius Q ^ 2 + 2 * matrixFrobenius (Q - F * R) ^ 2 := by
    have hsq := pow_le_pow_left₀ (matrixFrobenius_nonneg _) hn 2
    nlinarith [sq_nonneg (matrixFrobenius Q - matrixFrobenius (Q - F * R))]
  have hdiv := div_le_div_of_nonneg_right hs ht.le
  rw [normalized_columns_energy Q hQ] at hdiv
  have hc : (2 * ((T : ℝ) * K) + 2 * matrixFrobenius (Q - F * R) ^ 2) / (T : ℝ) =
      2 * (K : ℝ) + 2 * (matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ)) := by
    field_simp
  rw [hc] at hdiv
  linarith

theorem normalized_cross_energy (q e : ℝ) (hq0 : 0 ≤ q) (he0 : 0 ≤ e)
    (hT : 0 < T) (hq : q ^ 2 = (T : ℝ) * K) :
    q * e / (T : ℝ) = Real.sqrt ((K : ℝ) * (e ^ 2 / (T : ℝ))) := by
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hT
  have hx : (q * e / (T : ℝ)) ^ 2 = (K : ℝ) * (e ^ 2 / (T : ℝ)) := by
    rw [div_pow, mul_pow, hq]
    field_simp
  rw [← hx, Real.sqrt_sq (by positivity)]

theorem rotated_sample_gram_error (F Q : Matrix (Fin T) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (hT : 0 < T)
    (hQ : Qᵀ * Q = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ)) :
    matrixFrobenius (Rᵀ * factorSampleGram F * R - 1) ≤
      2 * Real.sqrt ((K : ℝ) * (matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ))) +
        matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  rw [factorSampleGram_congruence, ← factorSampleGram_normalized Q hT hQ]
  have he : factorSampleGram (F * R) - factorSampleGram Q =
      (T : ℝ)⁻¹ • ((F * R)ᵀ * (F * R) - Qᵀ * Q) := by
    simp only [factorSampleGram, smul_sub]
  rw [he, matrixFrobenius_smul, abs_of_nonneg (inv_nonneg.mpr ht.le)]
  have hg := gram_difference_frobenius_le (F * R) Q
  rw [matrixFrobenius_sub_rev (F * R) Q] at hg
  have hn : matrixFrobenius (F * R) ≤ matrixFrobenius Q + matrixFrobenius (Q - F * R) := by
    simpa only [sub_sub_cancel] using matrixFrobenius_sub_le Q (Q - F * R)
  have hm := mul_le_mul_of_nonneg_right
    (add_le_add hn (le_refl (matrixFrobenius Q))) (matrixFrobenius_nonneg (Q - F * R))
  have h := mul_le_mul_of_nonneg_left (hg.trans hm) (inv_nonneg.mpr ht.le)
  have hcross := normalized_cross_energy (matrixFrobenius Q) (matrixFrobenius (Q - F * R))
    (matrixFrobenius_nonneg _) (matrixFrobenius_nonneg _) hT (normalized_columns_energy Q hQ)
  calc
    _ ≤ (T : ℝ)⁻¹ * ((matrixFrobenius Q + matrixFrobenius (Q - F * R) + matrixFrobenius Q) *
      matrixFrobenius (Q - F * R)) := h
    _ = 2 * (matrixFrobenius Q * matrixFrobenius (Q - F * R) / (T : ℝ)) +
        matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ) := by ring
    _ = _ := by rw [hcross]

end
end PoetFormal
