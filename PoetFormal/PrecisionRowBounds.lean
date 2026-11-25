import PoetFormal.PrecisionPerturbation
import PoetFormal.RelativeCovarianceBounds

/-! # Dimension-free precision bound from row loading errors

Inverse-loading products carry inverse-sqrt(p) factors, exactly cancelling
the sqrt(p) row-to-matrix conversion. Spectral source conditions are connected
separately; this finite theorem exposes each bound it consumes.
-/
open scoped Matrix Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

theorem full_precision_row_bound {p K : ℕ}
    (B L : Matrix (Fin p) (Fin K) ℝ) (R : Matrix (Fin K) (Fin K) ℝ)
    (N V : Matrix (Fin p) (Fin p) ℝ) (hp : 0 < p)
    (hA : (L * Lᵀ + V).PosDef) (hS : (B * Bᵀ + N).PosDef)
    {α β u v b l a r : ℝ} (hα : 0 ≤ α)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hAi : ‖(L * Lᵀ + V)⁻¹‖ ≤ α) (hSi : ‖(B * Bᵀ + N)⁻¹‖ ≤ β)
    (hAiL : ‖(L * Lᵀ + V)⁻¹ * L‖ ≤ u / Real.sqrt p)
    (hSiB : ‖(B * Bᵀ + N)⁻¹ * B‖ ≤ v / Real.sqrt p)
    (hB : ‖B‖ ≤ b * Real.sqrt p)
    (hE : ∀ i, ‖WithLp.toLp 2 ((L - B * R) i)‖ ≤ l)
    (hD : matrixFrobenius (R * Rᵀ - 1) ≤ a) (ha1 : a ≤ 1) (hV : ‖V - N‖ ≤ r) :
    ‖(L * Lᵀ + V)⁻¹ - (B * Bᵀ + N)⁻¹‖ ≤
      (u * β + 2 * α * v) * l + α * b * v * a + α * β * r := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have he := (matrix_opNorm_le_frobenius (L - B * R)).trans
    (matrixFrobenius_le_sqrt_rows (L - B * R) hl hE)
  have hd := (matrix_opNorm_le_frobenius (R * Rᵀ - 1)).trans hD
  have hR := alignment_opNorm_le_two R (hD.trans ha1)
  have hr : 0 ≤ r := (norm_nonneg _).trans hV
  have hx := mul_le_mul (mul_le_mul hAiL he (norm_nonneg _) (div_nonneg hu hs.le)) hSi
    (norm_nonneg _) (by positivity)
  have hy := mul_le_mul (mul_le_mul (mul_le_mul hAi he (norm_nonneg _) hα) hR
    (norm_nonneg _) (by positivity)) hSiB (norm_nonneg _) (by positivity)
  have hz := mul_le_mul (mul_le_mul (mul_le_mul hAi hB (norm_nonneg _) hα) hd
    (norm_nonneg _) (by positivity)) hSiB (norm_nonneg _) (by positivity)
  have hq := mul_le_mul (mul_le_mul hAi hV (norm_nonneg _) hα) hSi (norm_nonneg _) (by positivity)
  apply (full_precision_factor_error_bound B L R N V hA hS).trans
  apply (add_le_add (add_le_add (add_le_add hx hy) hz) hq).trans_eq
  field_simp

end
end PoetFormal
