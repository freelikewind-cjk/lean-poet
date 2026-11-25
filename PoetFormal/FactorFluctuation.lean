import PoetFormal.FactorPCA
import PoetFormal.FactorMoments

/-!
# POET C.8(ii): actual PCA applied to centered residual inner products

Assumption 3.4(ii) bounds the fourth moment of
`(u_sᵀ u_t - E[u_sᵀ u_t]) / sqrt(p)`. We derive the fourth moment
of zeta, then its column average tail, and finally the actual PCA-weighted
vector tail. The factors can depend arbitrarily on the same residual data.

`Measure.real` below is an outer-measure bound when estimator measurability
has not yet been supplied. This module does not settle the separate measurable
eigenbasis obligation or any of the other C.8 terms.
-/

open MeasureTheory
open scoped BigOperators Matrix

namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

def residualGramFluctuation (μ : Measure Ω) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (s t : Fin T) (ω : Ω) : ℝ :=
  (∑ i, U ω i s * U ω i t) - ∫ x, ∑ i, U x i s * U x i t ∂μ

def residualZeta (μ : Measure Ω) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (s t : Fin T) (ω : Ω) : ℝ := residualGramFluctuation μ U s t ω / (p : ℝ)

theorem fourth_rescaling {d x : ℝ} (hd : 0 < d) :
    (x / d) ^ 4 = (x / Real.sqrt d) ^ 4 / d ^ 2 := by
  have hs : (Real.sqrt d) ^ 4 = d ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hd.le]
  rw [div_pow, div_pow, hs]
  field_simp

/-- Assumption 3.4(ii) implies the zeta fourth moment required by C.8(ii). -/
theorem residualZeta_fourth_moment (μ : Measure Ω)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p)
    (s t : Fin T) {M : ℝ}
    (hi : Integrable (fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4) μ)
    (hm : ∫ ω, (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 ∂μ ≤ M) :
    Integrable (fun ω => residualZeta μ U s t ω ^ 4) μ ∧
      (∫ ω, residualZeta μ U s t ω ^ 4 ∂μ) ≤ M / (p : ℝ) ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have heq : (fun ω => residualZeta μ U s t ω ^ 4) =
      fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 / (p : ℝ) ^ 2 := by
    funext ω
    exact fourth_rescaling hpR
  rw [heq]
  constructor
  · exact hi.div_const _
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hm (sq_nonneg _)

theorem pcaFactors_column_energy (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (k : Fin K) : ∑ s, pcaFactors Y hK s k ^ 2 = (T : ℝ) := by
  have h := congrArg (fun A : Matrix (Fin K) (Fin K) ℝ => A k k)
    (pcaFactors_gram Y hK)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, pow_two] using h

theorem normalized_weighted_average_sq_le {n : ℕ} (hn : 0 < n)
    (q z : Fin n → ℝ) (hq : ∑ s, q s ^ 2 = (n : ℝ)) :
    ((∑ s, q s * z s) / (n : ℝ)) ^ 2 ≤ (∑ s, z s ^ 2) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q z
  rw [hq] at hcs
  rw [div_pow, div_le_div_iff₀ (pow_pos hnR 2) hnR]
  nlinarith

def pcaWeightedColumn (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (z : Fin T → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => (∑ s, pcaFactors Y hK s k * z s) / (T : ℝ))

theorem pcaWeightedColumn_norm_sq_le (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (z : Fin T → ℝ) :
    ‖pcaWeightedColumn Y hK z‖ ^ 2 ≤ (K : ℝ) * ((∑ s, z s ^ 2) / (T : ℝ)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin K, (∑ s, z s ^ 2) / (T : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact normalized_weighted_average_sq_le hT (fun s => pcaFactors Y hK s k) z
        (pcaFactors_column_energy Y hK k)
    _ = _ := by simp

/-- Concrete finite-sample C.8(ii) for the actual PCA factors. The only
statistical input is the primitive fourth-moment bound of Assumption 3.4(ii),
not an assumed factor recovery or residual estimation rate. -/
theorem pca_residual_fluctuation_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (hT : 0 < T)
    (hK : K ≤ T) {M C : ℝ} (hC : 0 < C)
    (hint : ∀ s t, Integrable
      (fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4) μ)
    (hmoment : ∀ s t,
      (∫ ω, (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 ∂μ) ≤ M) :
    μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (C * Real.sqrt T / (p : ℝ))) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => residualZeta μ U s t ω)‖} ≤ M / C ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hz := fun s t => residualZeta_fourth_moment μ U hp s t (hint s t) (hmoment s t)
  have htail := column_square_average_scaled_tail μ hT hT hp (residualZeta μ U)
    (fun s t => (hz s t).1) hC (fun s t => (hz s t).2)
  apply le_trans (measureReal_mono (μ := μ) ?_) htail
  intro ω hω
  obtain ⟨t, ht⟩ := hω
  refine ⟨t, ?_⟩
  by_contra hbad
  have hcol : (∑ s, residualZeta μ U s t ω ^ 2) / (T : ℝ) ≤
      C * Real.sqrt T / (p : ℝ) := le_of_not_gt hbad
  have hnorm := pcaWeightedColumn_norm_sq_le (Y ω) hK hT
    (fun s => residualZeta μ U s t ω)
  have hu := mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg K)
  have hrad : 0 ≤ (K : ℝ) * (C * Real.sqrt T / (p : ℝ)) := by positivity
  have hs := Real.sq_sqrt hrad
  have hle : ‖pcaWeightedColumn (Y ω) hK (fun s => residualZeta μ U s t ω)‖ ≤
      Real.sqrt ((K : ℝ) * (C * Real.sqrt T / (p : ℝ))) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hs]
    exact hnorm.trans hu
  exact (not_lt_of_ge hle) ht

end
end PoetFormal
