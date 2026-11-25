import PoetFormal.FactorMeanSquareSource

/-! # The four source contributions in the actual PCA factor error

This module connects the matrix recovery identity to the gamma, zeta, eta
and xi columns controlled in C.7 and C.8. A sample eigenvalue lower bound
is still a separate statistical obligation; it is not proved by this algebra.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

def factorRows (F : Ω → Matrix (Fin T) (Fin K) ℝ) (t : Fin T) (ω : Ω) :
    EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (F ω t)

omit [MeasurableSpace Ω] in
theorem factorEta_eq_sum (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (s t : Fin T) (ω : Ω) :
    factorEta B (factorRows F) U s t ω =
      (∑ j, F ω s j * (∑ i, B i j * U ω i t)) / (p : ℝ) := by
  simp [factorEta, factorRows, loadingNoise, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

omit [MeasurableSpace Ω] in
theorem factorXi_eq_sum (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (s t : Fin T) (ω : Ω) :
    factorXi B (factorRows F) U s t ω =
      (∑ j, F ω t j * (∑ i, B i j * U ω i s)) / (p : ℝ) := by
  simp [factorXi, factorRows, loadingNoise, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

theorem gram_mul_entry (U : Matrix (Fin p) (Fin T) ℝ) (Q : Matrix (Fin T) (Fin K) ℝ)
    (t : Fin T) (k : Fin K) :
    (Uᵀ * U * Q) t k = ∑ s, Q s k * (∑ i, U i s * U i t) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_comm]

theorem eta_mul_entry (B : Matrix (Fin p) (Fin K) ℝ)
    (F Q : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (t : Fin T) (k : Fin K) :
    (Uᵀ * B * Fᵀ * Q) t k = ∑ s, Q s k * (∑ j, F s j * (∑ i, B i j * U i t)) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem xi_mul_entry (B : Matrix (Fin p) (Fin K) ℝ)
    (F Q : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (t : Fin T) (k : Fin K) :
    (F * Bᵀ * U * Q) t k = ∑ s, Q s k * (∑ j, F t j * (∑ i, B i j * U i s)) := by
  rw [Matrix.mul_assoc F Bᵀ U]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem weighted_div_sum (w f g : Fin T → ℝ) (a b : ℝ)
    (h : ∀ s, f s = g s / a) :
    (∑ s, w s * f s) / b = (∑ s, w s * g s) / (a * b) := by
  simp_rw [h, ← mul_div_assoc]
  rw [← Finset.sum_div]
  ring

private theorem weighted_pair_sum (w f g h : Fin T → ℝ) (a b : ℝ)
    (heq : ∀ s, f s + g s = h s / a) :
    (∑ s, w s * f s) / b + (∑ s, w s * g s) / b = (∑ s, w s * h s) / (a * b) := by
  rw [← add_div, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  exact weighted_div_sum w (fun s => f s + g s) h a b heq

theorem weighted_residual_pair (μ : Measure Ω) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (t : Fin T) (k : Fin K) (ω : Ω) :
    pcaWeightedColumn Y hK (fun s => meanResidualGram μ U s t) k +
      pcaWeightedColumn Y hK (fun s => residualZeta μ U s t ω) k =
      ((U ω)ᵀ * U ω * pcaFactors Y hK) t k / ((p : ℝ) * T) := by
  change (∑ s, pcaFactors Y hK s k * meanResidualGram μ U s t) / (T : ℝ) +
    (∑ s, pcaFactors Y hK s k * residualZeta μ U s t ω) / (T : ℝ) = _
  rw [gram_mul_entry]
  exact weighted_pair_sum _ _ _ _ _ _ (fun s => (residual_gram_split μ U s t ω).symm)

omit [MeasurableSpace Ω] in
theorem weighted_eta_entry (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (t : Fin T) (k : Fin K) (ω : Ω) :
    pcaWeightedColumn Y hK (fun s => factorEta B (factorRows F) U s t ω) k =
      ((U ω)ᵀ * B * (F ω)ᵀ * pcaFactors Y hK) t k / ((p : ℝ) * T) := by
  change (∑ s, pcaFactors Y hK s k * factorEta B (factorRows F) U s t ω) / (T : ℝ) = _
  rw [eta_mul_entry]
  exact weighted_div_sum _ _ _ _ _ (fun s => factorEta_eq_sum B F U s t ω)

omit [MeasurableSpace Ω] in
theorem weighted_xi_entry (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (t : Fin T) (k : Fin K) (ω : Ω) :
    pcaWeightedColumn Y hK (fun s => factorXi B (factorRows F) U s t ω) k =
      (F ω * Bᵀ * U ω * pcaFactors Y hK) t k / ((p : ℝ) * T) := by
  change (∑ s, pcaFactors Y hK s k * factorXi B (factorRows F) U s t ω) / (T : ℝ) = _
  rw [xi_mul_entry]
  exact weighted_div_sum _ _ _ _ _ (fun s => factorXi_eq_sum B F U s t ω)

def pcaSourceSum (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (t : Fin T) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  let Y := B * (F ω)ᵀ + U ω
  pcaWeightedColumn Y hK (fun s => meanResidualGram μ U s t) +
    pcaWeightedColumn Y hK (fun s => residualZeta μ U s t ω) +
    pcaWeightedColumn Y hK (fun s => factorEta B (factorRows F) U s t ω) +
    pcaWeightedColumn Y hK (fun s => factorXi B (factorRows F) U s t ω)

theorem pca_source_sum_entry (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (t : Fin T) (k : Fin K) (ω : Ω) :
    pcaSourceSum μ B F U hK t ω k =
      let Q := pcaFactors (B * (F ω)ᵀ + U ω) hK
      (((U ω)ᵀ * U ω * Q) t k + ((U ω)ᵀ * B * (F ω)ᵀ * Q) t k +
        (F ω * Bᵀ * U ω * Q) t k) / ((p : ℝ) * T) := by
  change pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => meanResidualGram μ U s t) k +
    pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => residualZeta μ U s t ω) k +
    pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => factorEta B (factorRows F) U s t ω) k +
    pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => factorXi B (factorRows F) U s t ω) k = _
  rw [weighted_residual_pair, weighted_eta_entry, weighted_xi_entry]
  ring

def pcaFactorErrorRow (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (t : Fin T) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => pcaFactors (B * Fᵀ + U) hK t k -
    (F * pcaAlignmentTranspose B F U hK) t k)

/-- Exact coordinate form of source equation C.2. The inverse factor is
p divided by the actual (unscaled) selected sample eigenvalue. -/
theorem pca_factor_error_four_terms (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T) (ω : Ω)
    (heig : ∀ k, pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k ≠ 0)
    (t : Fin T) (k : Fin K) :
    pcaFactorErrorRow B (F ω) (U ω) hK t k =
      ((p : ℝ) / pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k) * pcaSourceSum μ B F U hK t ω k := by
  have h := congrArg (fun A : Matrix (Fin T) (Fin K) ℝ => A t k)
    (pca_factor_error_decomposition B (F ω) (U ω) hK heig)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal] at h
  change pcaFactors (B * (F ω)ᵀ + U ω) hK t k -
    (F ω * pcaAlignmentTranspose B (F ω) (U ω) hK) t k = _
  rw [h, pca_source_sum_entry]
  have hpR : (p : ℝ) ≠ 0 := by positivity
  have htR : (T : ℝ) ≠ 0 := by positivity
  dsimp only
  field_simp
  ring

end
end PoetFormal
