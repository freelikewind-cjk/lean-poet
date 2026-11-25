import PoetFormal.PrecisionRowBounds
import PoetFormal.PrecisionSpectrum
import PoetFormal.RelativeCovarianceSource

/-! # Full precision bounds from primitive source constants and good events -/
open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

namespace FactorSourceParameters
def precisionLoadingScale (S : FactorSourceParameters) (K : ℕ) : ℝ := Real.sqrt K * S.C
def precisionPopulationScale (S : FactorSourceParameters) (K : ℕ) (κ : ℝ) : ℝ :=
  (1 + S.N / κ) * S.precisionLoadingScale K / S.d
def precisionEstimatedScale (S : FactorSourceParameters) (K : ℕ) (κ : ℝ) : ℝ :=
  (1 + (S.N + 1) / (κ / 2)) * (2 * S.precisionLoadingScale K + 1) / S.d
def precisionRadius (S : FactorSourceParameters) (K : ℕ) (κ l a r : ℝ) : ℝ :=
  (S.precisionEstimatedScale K κ * (1 / κ) + 2 * (1 / (κ / 2)) * S.precisionPopulationScale K κ) * l +
    (1 / (κ / 2)) * S.precisionLoadingScale K * S.precisionPopulationScale K κ * a +
    (1 / (κ / 2)) * (1 / κ) * r

theorem precisionRadius_nonneg (S : FactorSourceParameters) (K : ℕ) {κ l a r : ℝ}
    (hκ : 0 < κ) (hl : 0 ≤ l) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    0 ≤ S.precisionRadius K κ l a r := by
  have hC := S.hC
  have hN := S.hN
  have hd := S.hd
  unfold precisionRadius precisionEstimatedScale precisionPopulationScale precisionLoadingScale
  positivity

theorem precisionRadius_mono (S : FactorSourceParameters) (K : ℕ) {κ l a r L A R : ℝ}
    (hκ : 0 < κ) (hl : l ≤ L) (ha : a ≤ A) (hr : r ≤ R) :
    S.precisionRadius K κ l a r ≤ S.precisionRadius K κ L A R := by
  have hC := S.hC
  have hN := S.hN
  have hd := S.hd
  unfold precisionRadius
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left hl
      unfold precisionEstimatedScale precisionPopulationScale precisionLoadingScale
      positivity
    · apply mul_le_mul_of_nonneg_left ha
      unfold precisionPopulationScale precisionLoadingScale
      positivity
  · exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem precisionRadius_scale (S : FactorSourceParameters) (K : ℕ) (κ l a r t : ℝ) :
    S.precisionRadius K κ (l * t) (a * t) (r * t) = S.precisionRadius K κ l a r * t := by
  unfold precisionRadius
  ring
end FactorSourceParameters

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

theorem population_loading_row_bound (G : FixedFactorSource Ω E μ p T K S) (i : Fin p) :
    ‖WithLp.toLp 2 (G.B i)‖ ≤ S.precisionLoadingScale K := by
  have hC := S.hC
  have hb k : G.B i k ^ 2 ≤ S.C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (G.loading_bound i k) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold FactorSourceParameters.precisionLoadingScale; positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold FactorSourceParameters.precisionLoadingScale
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  exact (Finset.sum_le_sum fun k _ => hb k).trans_eq (by simp)

theorem population_loading_opNorm_bound (G : FixedFactorSource Ω E μ p T K S) :
    ‖G.B‖ ≤ S.precisionLoadingScale K * Real.sqrt p := by
  have hC := S.hC
  have hb := matrixFrobenius_le_sqrt_rows G.B
    (by unfold FactorSourceParameters.precisionLoadingScale; positivity) G.population_loading_row_bound
  simpa only [mul_comm] using (matrix_opNorm_le_frobenius G.B).trans hb

theorem population_noise_opNorm_bound (G : FixedFactorSource Ω E μ p T K S) :
    ‖processPopulationSecondMoment μ G.Z G.u‖ ≤ S.N := by
  apply symmetric_opNorm_le_of_row_bound _ S.hN _ G.noise_row_bound
  intro i j
  simp only [processPopulationSecondMoment, Matrix.of_apply, mul_comm]

theorem population_loading_gram_coercive (G : FixedFactorSource Ω E μ p T K S) :
    Coercive (G.Bᵀ * G.B) (S.d * p) := by
  apply coercive_of_ordered_eigenvalues _ (loadingGram_isHermitian G.B)
  intro k
  have hd := S.hd
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h := G.strong_factor k
  nlinarith only [h, mul_nonneg hd.le hp]

theorem selected_thresholded_residual_isHermitian (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) :
    (G.selectedThresholdedResidualCovariance hM g C s ω).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  exact offDiagonalThreshold_symmetric s _ _ (G.selectedAdaptiveThreshold_symmetric hM g C ω)
    (residualSampleCovariance_symmetric _) j i

theorem selected_full_precision_on_events (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) {κ l a r : ℝ}
    (hκ : 0 < κ) (hNc : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hrκ : r ≤ κ / 2) (hr1 : r ≤ 1) (ω : Ω)
    (hc : G.selectedCount hM g ω = K)
    (hload : G.loadingMaxError ω ≤ l) (halign : G.alignmentError ω ≤ a)
    (hres : G.selectedResidualOperatorError hM g C s ω ≤ r)
    (hspec : ∀ k, S.d * p ≤ pcaEigenvalues (G.observed ω) G.hKT k) :
    (G.selectedPOETCovariance hM g C s ω).PosDef ∧
      ‖(G.selectedPOETCovariance hM g C s ω)⁻¹ -
        (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)⁻¹‖ ≤ S.precisionRadius K κ l a r := by
  let N := processPopulationSecondMoment μ G.Z G.u
  let V := G.selectedThresholdedResidualCovariance hM g C s ω
  let L := pcaLoadings (G.observed ω) G.hKT
  let R := pcaAlignmentTranspose G.B (G.factors ω) (G.residuals ω) G.hKT
  let b := S.precisionLoadingScale K
  have hC := S.hC
  have hNv := S.hN
  have hd := S.hd
  have hb : 0 ≤ b := by dsimp [b, FactorSourceParameters.precisionLoadingScale]; positivity
  have hN : N.IsHermitian := processPopulationSecondMoment_isHermitian μ G.Z G.u
  have hV : V.IsHermitian := G.selected_thresholded_residual_isHermitian hM g C s ω
  have he : ‖V - N‖ ≤ r := hres
  have hVc : Coercive V (κ / 2) := coercive_mono (coercive_perturbation hNc he) (by linarith)
  have hAc := coercive_signal_add L V hVc
  have hSc := coercive_signal_add G.B N hNc
  have hAh := (signalGram_isHermitian L).add hV
  have hSh := (signalGram_isHermitian G.B).add hN
  have hAp := posDef_of_coercive hAh (half_pos hκ) hAc
  have hSp := posDef_of_coercive hSh hκ hSc
  have hE i : ‖WithLp.toLp 2 ((L - G.B * R) i)‖ ≤ l := by
    change ‖WithLp.toLp 2 (G.loadingError ω i)‖ ≤ l
    exact (Finset.le_sup' (fun j => ‖WithLp.toLp 2 (G.loadingError ω j)‖) (Finset.mem_univ i)).trans hload
  have hD : matrixFrobenius (R * Rᵀ - 1) ≤ a := by rw [← gram_identity_defects_equal]; exact halign
  have hR := alignment_opNorm_le_two R (hD.trans ha1)
  have hL : ‖L‖ ≤ (2 * b + 1) * Real.sqrt p := by
    have heop := (matrix_opNorm_le_frobenius (L - G.B * R)).trans (matrixFrobenius_le_sqrt_rows _ hl hE)
    have hbr := (Matrix.l2_opNorm_mul G.B R).trans
      (mul_le_mul G.population_loading_opNorm_bound hR (norm_nonneg _) (by positivity))
    have hsum : ‖L‖ ≤ ‖L - G.B * R‖ + ‖G.B * R‖ := by
      simpa only [sub_add_cancel] using norm_add_le (L - G.B * R) (G.B * R)
    have hl' := mul_le_mul_of_nonneg_left hl1 (Real.sqrt_nonneg (p : ℝ))
    change ‖G.B * R‖ ≤ b * Real.sqrt p * 2 at hbr
    nlinarith only [heop, hbr, hsum, hl']
  have hVnorm : ‖V‖ ≤ S.N + 1 := by
    have hn := G.population_noise_opNorm_bound
    have hh : ‖V‖ ≤ ‖V - N‖ + ‖N‖ := by simpa only [sub_add_cancel] using norm_add_le (V - N) N
    linarith
  have hLG : Coercive (Lᵀ * L) (S.d * p) := by
    dsimp [L]
    rw [pcaLoadings_gram _ G.hKT G.hT]
    exact coercive_diagonal _ hspec
  have hu := inverse_loading_sqrt_dimension_bound L V hV G.hp (half_pos hκ) hd hVc hLG hL hVnorm
  have hv := inverse_loading_sqrt_dimension_bound G.B N hN G.hp hκ hd hNc
    G.population_loading_gram_coercive G.population_loading_opNorm_bound G.population_noise_opNorm_bound
  have hbound := full_precision_row_bound G.B L R N V G.hp hAp hSp
    (by positivity : 0 ≤ 1 / (κ / 2))
    (by dsimp [FactorSourceParameters.precisionEstimatedScale, FactorSourceParameters.precisionLoadingScale]; positivity :
      0 ≤ S.precisionEstimatedScale K κ) hb hl ha
    (inverse_opNorm_le_of_coercive hAh (half_pos hκ) hAc)
    (inverse_opNorm_le_of_coercive hSh hκ hSc) hu hv G.population_loading_opNorm_bound hE hD ha1 he
  rw [G.selectedPOETCovariance_eq_fixed_loading_on_count hM g C s ω hc]
  exact ⟨hAp, hbound⟩

end FixedFactorSource
end
end PoetFormal
