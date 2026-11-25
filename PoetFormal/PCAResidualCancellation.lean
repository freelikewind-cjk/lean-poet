import PoetFormal.ProjectedCovarianceBounds

/-! # Quadratic common-component leakage in PCA residual covariance

On the existing spectrum/loading/alignment events, sample covariance error
enters linearly, population noise costs 1/p, and recovery errors enter only
quadratically. This is the deterministic route to a fixed threshold margin.
-/
open MeasureTheory
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

def spatialProjectionMass (K : ℕ) (C d : ℝ) : ℝ :=
  (K : ℝ) * (2 * (K : ℝ) * C + 1) ^ 2 / d

theorem spatialProjectionMass_nonneg (K : ℕ) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    0 ≤ spatialProjectionMass K C d := by unfold spatialProjectionMass; positivity

theorem pca_spatial_projection_bounds {p T K : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (hp : 0 < p)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (hL : ∀ i k, |pcaLoadings Y hK i k| ≤ b)
    (hval : ∀ k, d * (p : ℝ) ≤ pcaEigenvalues Y hK k) :
    (∀ i j, |pcaSpatialProjection Y hK i j| ≤ ((K : ℝ) * b ^ 2 / d) / p) ∧
      (∀ i, ∑ j, |pcaSpatialProjection Y hK i j| ≤ (K : ℝ) * b ^ 2 / d) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hdp : 0 < d * (p : ℝ) := mul_pos hd hp'
  have hinv (k : Fin K) : |(pcaEigenvalues Y hK k)⁻¹| ≤ (d * (p : ℝ))⁻¹ := by
    rw [abs_inv,abs_of_pos (hdp.trans_le (hval k))]
    simpa only [one_div] using one_div_le_one_div_of_le hdp (hval k)
  have hentry (i j : Fin p) := loadingProjection_entry_bound (pcaLoadings Y hK)
    (pcaEigenvalues Y hK) hb (inv_nonneg.mpr hdp.le) hL hinv i j
  have he (i j : Fin p) : |pcaSpatialProjection Y hK i j| ≤ ((K : ℝ) * b ^ 2 / d) / p := by
    calc
      _ ≤ (K : ℝ) * b ^ 2 * (d * (p : ℝ))⁻¹ := hentry i j
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  refine ⟨he,fun i => ?_⟩
  calc
    _ ≤ ∑ _j : Fin p, ((K : ℝ) * b ^ 2 / d) / p := Finset.sum_le_sum fun j _ => he i j
    _ = _ := by simp; field_simp

def projectedResidualRadius (p K : ℕ) (C N d e l a : ℝ) : ℝ :=
  let D := spatialProjectionMass K C d
  (1 + D) ^ 2 * e + (D / p) * N * (2 + D) +
    (K : ℝ) * ((1 + D) * K * (2 * l + C * a)) ^ 2

theorem pca_residual_covariance_cancellation_bound {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (N : Matrix (Fin p) (Fin p) ℝ)
    (hK : K ≤ T) (hp : 0 < p) (hT : 0 < T)
    {C v d e l a : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v) (hd : 0 < d)
    (he : 0 ≤ e) (hl : 0 ≤ l) (ha : 0 ≤ a) (hl1 : l ≤ 1) (ha1 : a ≤ 1)
    (hB : ∀ i k, |B i k| ≤ C) (hN : ∀ i, ∑ j, |N i j| ≤ v) (hNs : Nᵀ = N)
    (hval : ∀ k, d * (p : ℝ) ≤ pcaEigenvalues (B * Fᵀ + U) hK k)
    (hE : ∀ i k, |(pcaLoadings (B * Fᵀ + U) hK - B * pcaAlignmentTranspose B F U hK) i k| ≤ l)
    (hA : matrixFrobenius ((pcaAlignmentTranspose B F U hK)ᵀ * pcaAlignmentTranspose B F U hK - 1) ≤ a)
    (hS : ∀ i j, |(residualSampleCovariance (B * Fᵀ + U) - (B * Bᵀ + N)) i j| ≤ e)
    (i j : Fin p) :
    |(residualSampleCovariance (pcaResidual (B * Fᵀ + U) hK) - N) i j| ≤
      projectedResidualRadius p K C v d e l a := by
  let Y := B * Fᵀ + U
  let L := pcaLoadings Y hK
  let R := pcaAlignmentTranspose B F U hK
  let P := pcaSpatialProjection Y hK
  let D := spatialProjectionMass K C d
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hnz (k : Fin K) : pcaEigenvalues Y hK k ≠ 0 := ne_of_gt ((mul_pos hd hp').trans_le (hval k))
  have hR : ∀ k j, |R k j| ≤ 2 := alignment_entry_le_two R (hA.trans ha1)
  have hL : ∀ i k, |L i k| ≤ 2 * (K : ℝ) * C + 1 := by
    intro i k
    have h := abs_sub_le (L i k) ((B * R) i k) 0
    simp only [sub_zero] at h
    have hbr := matrix_product_entry_bound B R hC hB hR i k
    have herr := hE i k
    change |L i k - (B * R) i k| ≤ l at herr
    linarith
  have hP := pca_spatial_projection_bounds Y hK hp (by positivity) hd hL hval
  change (∀ i j, |P i j| ≤ D / p) ∧ (∀ i, ∑ j, |P i j| ≤ D) at hP
  have hPL : P * L = L := loadingProjection_fix L _ (pcaLoadings_gram Y hK hT) hnz
  have hAt (k j : Fin K) : |(R * Rᵀ - 1) k j| ≤ a := by
    apply (matrix_entry_abs_le_frobenius _ k j).trans
    rw [← gram_identity_defects_equal]
    exact hA
  have hleak := projected_factor_entry_bound P B L R hPL hC (by norm_num) hl ha hP.2 hB hR hE hAt
  have hD : 0 ≤ D := spatialProjectionMass_nonneg K C hd
  have hbound := projected_covariance_error_bound P (residualSampleCovariance Y) N B hD
    (div_nonneg hD hp'.le) hv he (by positivity) hP.1 hP.2 hN hNs hS hleak i j
  rw [pca_residual_covariance_spatial_projection Y hK hT hnz]
  convert hbound using 1
  dsimp [projectedResidualRadius,D]
  ring

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K : ℕ} {S : FactorSourceParameters}

def observedCovarianceError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  residualSampleCovariance (G.observed ω) - (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)

def fixedResidualCovarianceError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  residualSampleCovariance (pcaResidual (G.observed ω) G.hKT) - processPopulationSecondMoment μ G.Z G.u

theorem residual_covariance_cancellation_bound (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {e l a : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (ha : 0 ≤ a) (hl1 : l ≤ 1) (ha1 : a ≤ 1)
    (hval : ∀ k, S.d * (p : ℝ) ≤ pcaEigenvalues (G.observed ω) G.hKT k)
    (hE : ∀ i k, |G.loadingError ω i k| ≤ l) (hA : G.alignmentError ω ≤ a)
    (hS : ∀ i j, |G.observedCovarianceError ω i j| ≤ e) (i j : Fin p) :
    |G.fixedResidualCovarianceError ω i j| ≤ projectedResidualRadius p K S.C S.N S.d e l a := by
  apply pca_residual_covariance_cancellation_bound G.B (G.factors ω) (G.residuals ω)
    (processPopulationSecondMoment μ G.Z G.u) G.hKT G.hp G.hT
    S.hC S.hN S.hd he hl ha hl1 ha1 G.loading_bound G.noise_row_bound _ hval hE hA hS i j
  ext a b
  simp only [processPopulationSecondMoment,Matrix.transpose_apply,Matrix.of_apply,mul_comm]

end FixedFactorSource
end
end PoetFormal
