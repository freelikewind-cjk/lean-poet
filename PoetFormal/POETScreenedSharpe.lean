import PoetFormal.ScreenedSharpe
import PoetFormal.POETPortfolio

/-! # Applying the POET precision theorem on the target block of a screened portfolio -/
open MeasureTheory Filter
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace PoetFormal.FixedFactorSource
open ScreenedSharpe
noncomputable section

/-- Insert the target precision block in the common ordering. Entries
outside the target come from the specified screening extension. -/
private def extendTarget {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (outside : ℕ → ℕ → ℝ)
    (i j : ℕ) : ℝ :=
  if hi : i < d then if hj : j < d then A ⟨i, hi⟩ ⟨j, hj⟩ else outside i j else outside i j

private theorem block_extend {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (outside : ℕ → ℕ → ℝ) :
    block (extendTarget A outside) d = A := by
  ext i j
  simp [block, extendTarget, i.isLt, j.isLt]

/-- Outside the target, the caller supplies the remaining blocks from
(A.1). Undershooting restricts the same estimated matrix as in (A.2). -/
def screenedObservation {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K M : ℕ} {S : FactorSourceParameters}
    (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g C : ℝ)
    (s : ℝ → ℝ → ℝ) (w : Ω) (h : ℕ) (outside : ℕ → ℕ → ℝ) (m fitted : ℕ → ℝ) : Observation where
  targetSize := p
  screenedSize := h
  precision := extendTarget G.portfolioPopulationCovariance⁻¹ (fun _ _ => 0)
  estimated := extendTarget (G.selectedPOETCovariance hM g C s w)⁻¹ outside
  mean := m
  estimatedMean := fitted

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_POET_screened_sharpe_approximate_sparse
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
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (hrate : Tendsto (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) atTop (𝓝 0))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    (h : ∀ n, Ω n → ℕ) (outside : ∀ n, Ω n → ℕ → ℕ → ℝ)
    (mean : ℕ → ℕ → ℝ) (fitted : ∀ n, Ω n → ℕ → ℝ) :

    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      let x := fun n w => (G n).screenedObservation (hM n) (g n) C s w (h n w)
        (outside n w) (mean n) (fitted n w)
      ∀ (e : ∀ n, Ω n → ℝ) (L B η : ℝ), 0 < η → 0 ≤ B → (∀ n w, 0 ≤ e n w) →
        Tendsto (fun n => (μ n).real {w | ¬ Controls (x n w) L B η (e n w)}) atTop (𝓝 0) →
        ConvergesToZeroInProbability μ (fun n w => (x n w).countError) →
        ConvergesToZeroInProbability μ e →
        ConvergesToZeroInProbability μ (fun n w => (x n w).fittedSharpeSq / (x n w).sharpeSq - 1) := by
  obtain ⟨C₀,hC₀,hprec⟩ := selected_POET_precision_approximate_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hq0 hq1 hpop hvar g hg m hm0 hm hκ hNc hrate hs
  refine ⟨C₀,hC₀,?_⟩
  intro C hC x e L B η hη hB he hcontrol hcount hmean
  apply screened_sharpe_spectral μ x e hη hB he hcontrol hcount _ hmean
  have hpoint (n : ℕ) (w : Ω n) : (x n w).spectralError =
      (G n).selectedPOETInverseError (hM n) (g n) C s w := by
    simp only [x, Observation.spectralError, screenedObservation, block_extend,
      portfolioPopulationCovariance, selectedPOETInverseError]
    all_goals rfl
  simpa only [hpoint] using (hprec C hC).2.2

end
end PoetFormal.FixedFactorSource
