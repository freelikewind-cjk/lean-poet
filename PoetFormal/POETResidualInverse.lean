import PoetFormal.POETResidualExact

/-! # Residual precision consistency for the actual selected POET estimator

The population lower spectral bound is a source assumption. Invertibility of
the estimator is proved on the covariance good event, never assumed.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi
local instance {p T : ℕ} : BorelSpace (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin T → ℝ))

theorem real_matrix_inverse_measurable {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact continuous_id.matrix_det.measurable.inv.mul
    ((continuous_id.matrix_adjugate.measurable.eval (a := i)).eval (a := j))

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

def selectedResidualInverseError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  ‖(G.selectedThresholdedResidualCovariance hM g C s ω)⁻¹ -
    (processPopulationSecondMoment μ G.Z G.u)⁻¹‖

theorem selectedResidualInverseError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedResidualInverseError hM g C s) := by
  have hm := real_matrix_inverse_measurable.comp
    (G.selectedThresholdedResidualCovariance_measurable hM g C s hs)
  have hd : Measurable fun ω => (G.selectedThresholdedResidualCovariance hM g C s ω)⁻¹ -
      (processPopulationSecondMoment μ G.Z G.u)⁻¹ :=
    .of_eval fun i => .of_eval fun j => ((hm.eval (a := i)).eval (a := j)).sub_const _
  exact hd.norm

theorem selected_residual_singular_event_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    MeasurableSet {ω | ¬ IsUnit (G.selectedThresholdedResidualCovariance hM g C s ω)} := by
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not]
  exact measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp
    (G.selectedThresholdedResidualCovariance_measurable hM g C s hs)) measurable_const

theorem selected_residual_inverse_good_of_error (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) {κ ε : ℝ}
    (hκ : 0 < κ) (hc : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (hε : 0 ≤ ε) (hsmall : ε ≤ κ / 2) (ω : Ω)
    (he : G.selectedResidualOperatorError hM g C s ω ≤ ε) :
    (G.selectedThresholdedResidualCovariance hM g C s ω).PosDef ∧
    IsUnit (G.selectedThresholdedResidualCovariance hM g C s ω) ∧
    G.selectedResidualInverseError hM g C s ω ≤ 2 * ε / κ ^ 2 := by
  have hA : (processPopulationSecondMoment μ G.Z G.u).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial,processPopulationSecondMoment,Matrix.of_apply,mul_comm]
  have hB : (G.selectedThresholdedResidualCovariance hM g C s ω).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    exact offDiagonalThreshold_symmetric s _ _ (G.selectedAdaptiveThreshold_symmetric hM g C ω)
      (residualSampleCovariance_symmetric _) j i
  have ht := inverse_stability hA hB hκ hε (by linarith) hc he
  refine ⟨ht.2.1,ht.2.2.2.1,ht.2.2.2.2.trans ?_⟩
  apply (div_le_div_iff₀ (mul_pos hκ (by linarith)) (sq_pos_of_pos hκ)).mpr
  have h := mul_nonneg hε (mul_nonneg hκ.le (show 0 ≤ κ - 2 * ε by linarith))
  nlinarith

end FixedFactorSource

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_residual_inverse_transfer
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B)
    (hcoerce : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (rate : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ rate n) (hr : Tendsto rate atTop (𝓝 0))
    (htail : Tendsto (fun n => (μ n).real {ω |
      B * rate n < (G n).selectedResidualOperatorError (hM n) (g n) C s ω}) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {ω |
      ¬ IsUnit ((G n).selectedThresholdedResidualCovariance (hM n) (g n) C s ω)}) atTop (𝓝 0) ∧
    IsBigOInProbability μ (fun n => (G n).selectedResidualInverseError (hM n) (g n) C s) rate ∧
    ConvergesToZeroInProbability μ (fun n => (G n).selectedResidualInverseError (hM n) (g n) C s) := by
  let D := 2 * B / κ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hsmall : ∀ᶠ n in atTop, B * rate n ≤ κ / 2 := by
    have h := hr.const_mul B
    simp only [mul_zero] at h
    exact h.eventually_le_const (half_pos hκ)
  have hjoint : ∀ᶠ n in atTop, (μ n).real {ω |
      ¬ IsUnit ((G n).selectedThresholdedResidualCovariance (hM n) (g n) C s ω) ∨
      D * rate n < |(G n).selectedResidualInverseError (hM n) (g n) C s ω|} ≤
      (μ n).real {ω | B * rate n < (G n).selectedResidualOperatorError (hM n) (g n) C s ω} := by
    filter_upwards [hsmall] with n hn
    apply measureReal_mono (μ := μ n)
    intro ω hω
    by_contra hbad
    have hb := (G n).selected_residual_inverse_good_of_error (hM n) (g n) C s hκ (hcoerce n)
      (mul_nonneg hB.le (hr0 n)) hn ω (le_of_not_gt hbad)
    rcases hω with hω | hω
    · exact hω hb.2.1
    · have he : |(G n).selectedResidualInverseError (hM n) (g n) C s ω| ≤ D * rate n := by
        simp only [selectedResidualInverseError,abs_norm]
        calc
          _ ≤ 2 * (B * rate n) / κ ^ 2 := hb.2.2
          _ = _ := by dsimp [D]; ring
      exact (not_lt_of_ge he) hω
  have hi : ∀ᶠ n in atTop, (μ n).real {ω |
      D * rate n < |(G n).selectedResidualInverseError (hM n) (g n) C s ω|} ≤
      (μ n).real {ω | B * rate n < (G n).selectedResidualOperatorError (hM n) (g n) C s ω} := by
    filter_upwards [hjoint] with n hn
    exact (measureReal_mono (μ := μ n) (fun _ h => Or.inr h)).trans hn
  refine ⟨?_,isBigOInProbability_of_tail μ _ _ _ hD hi htail,?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ htail
    filter_upwards [hjoint] with n hn
    exact (measureReal_mono (μ := μ n) (fun _ h => Or.inl h)).trans hn
  · apply convergenceInProbability_of_tail μ _ _ _ hi _ htail
    simpa only [mul_zero] using hr.const_mul D

theorem selected_residual_precision_approximate_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v q : ℝ} (hc : 0 < c) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (m : ℕ → ℝ) (hm0 : ∀ n, 0 ≤ m n)
    (hm : ∀ n i, ∑ j, |processPopulationSecondMoment (μ n) (G n).Z (G n).u i j| ^ q ≤ m n)
    {κ : ℝ} (hκ : 0 < κ)
    (hcoerce : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (hrate : Tendsto (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) atTop (𝓝 0))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω |
        ¬ IsUnit ((G n).selectedThresholdedResidualCovariance (hM n) (g n) C s ω)}) atTop (𝓝 0) ∧
      IsBigOInProbability μ (fun n => (G n).selectedResidualInverseError (hM n) (g n) C s)
        (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) ∧
      ConvergesToZeroInProbability μ (fun n => (G n).selectedResidualInverseError (hM n) (g n) C s) := by
  obtain ⟨C₀,hC₀,ht⟩ := selected_residual_operator_fixed_confidence μ G hM hKM hp hT hgrowth hTp
    hc hv hq0 hq1 hpop hvar g hg m hm0 hm hs
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  have hCp : 0 < C := hC₀.trans_le hC
  have hJ := S.residualFourth_nonneg
  have hB : 0 < 3 * (C * Real.sqrt (2 * S.residualFourth + 1)) ^ (1 - q) := by positivity
  apply selected_residual_inverse_transfer μ G hM g C s hκ hB hcoerce
    (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) _ hrate (ht C hC)
  intro n
  exact mul_nonneg (hm0 n) (Real.rpow_nonneg (loadingRate_nonneg _ _) _)

theorem selected_residual_precision_exact_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (k : ℕ → ℕ)
    (hk : ∀ n i, (Finset.univ.filter fun j =>
      processPopulationSecondMoment (μ n) (G n).Z (G n).u i j ≠ 0).card ≤ k n)
    {κ : ℝ} (hκ : 0 < κ)
    (hcoerce : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (hrate : Tendsto (fun n => (k n : ℝ) * loadingRate (p n) (T n)) atTop (𝓝 0))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω |
        ¬ IsUnit ((G n).selectedThresholdedResidualCovariance (hM n) (g n) C s ω)}) atTop (𝓝 0) ∧
      IsBigOInProbability μ (fun n => (G n).selectedResidualInverseError (hM n) (g n) C s)
        (fun n => (k n : ℝ) * loadingRate (p n) (T n)) ∧
      ConvergesToZeroInProbability μ (fun n => (G n).selectedResidualInverseError (hM n) (g n) C s) := by
  obtain ⟨C₀,hC₀,ht⟩ := selected_residual_operator_exact_fixed_confidence μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg k hk hs
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  have hCp : 0 < C := hC₀.trans_le hC
  have hJ := S.residualFourth_nonneg
  have hB : 0 < 2 * (C * Real.sqrt (2 * S.residualFourth + 1)) := by positivity
  apply selected_residual_inverse_transfer μ G hM g C s hκ hB hcoerce
    (fun n => (k n : ℝ) * loadingRate (p n) (T n)) _ hrate (ht C hC)
  intro n
  exact mul_nonneg (Nat.cast_nonneg _) (loadingRate_nonneg _ _)

end FixedFactorSource
end
end PoetFormal
