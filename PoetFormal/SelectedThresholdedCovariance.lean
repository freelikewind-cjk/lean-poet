import PoetFormal.SelectedAdaptiveThreshold
import PoetFormal.MatrixNorm

/-! # Actual POET residual covariance, retaining the diagonal

The deterministic operator bound consumes explicit variance-band and
half-threshold-margin events. Their joint high probability for a single
fixed threshold multiplier is a separate statistical obligation.
-/
open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi

def offDiagonalThreshold {ι : Type*} [DecidableEq ι]
    (s : ℝ → ℝ → ℝ) (L Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then Z i j else s (L i j) (Z i j)

theorem offDiagonalThreshold_diagonal {ι : Type*} [DecidableEq ι]
    (s : ℝ → ℝ → ℝ) (L Z : Matrix ι ι ℝ) (i : ι) :
    offDiagonalThreshold s L Z i i = Z i i := by simp [offDiagonalThreshold]

theorem offDiagonalThreshold_symmetric {ι : Type*} [DecidableEq ι]
    (s : ℝ → ℝ → ℝ) (L Z : Matrix ι ι ℝ)
    (hL : ∀ i j, L i j = L j i) (hZ : ∀ i j, Z i j = Z j i) :
    ∀ i j, offDiagonalThreshold s L Z i j = offDiagonalThreshold s L Z j i := by
  intro i j
  simp only [offDiagonalThreshold,Matrix.of_apply,hL i j,hZ i j,eq_comm]

theorem offDiagonalThreshold_margin_entry_bound {ι : Type*} [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (A Z L : Matrix ι ι ℝ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i j : ι)
    (hl : 0 ≤ L i j) (he : |Z i j - A i j| ≤ L i j / 2)
    (hd : i = j → L i j ≤ |A i j|) :
    |offDiagonalThreshold s L Z i j - A i j| ≤
      3 * (L i j ^ (1 - q) * |A i j| ^ q) := by
  by_cases hij : i = j
  · simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_left hij]
    have hb := large_entry_bound hl (hd hij) hq0.le
    have hn : 0 ≤ L i j ^ (1 - q) * |A i j| ^ q := by positivity
    linarith
  · simpa only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij] using
      threshold_margin_entry_bound hs hl he hq0 hq1

theorem offDiagonalThreshold_margin_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i) {q Λ m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m)
    (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j / 2)
    (hd : ∀ i, L i i ≤ |A i i|) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    ‖offDiagonalThreshold s L Z - A‖ ≤ 3 * (Λ ^ (1 - q) * m) := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply,offDiagonalThreshold_symmetric s L Z hLs hZ i j,hA i j]
  · intro i
    calc
      _ ≤ ∑ j, 3 * (L i j ^ (1 - q) * |A i j| ^ q) := by
        apply Finset.sum_le_sum
        intro j _
        exact offDiagonalThreshold_margin_entry_bound hs A Z L hq0 hq1 i j (hL i j) (he i j)
          (by intro hij; subst j; exact hd i)
      _ ≤ ∑ j, 3 * (Λ ^ (1 - q) * |A i j| ^ q) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hL i j) (hLU i j) (by linarith)) (by positivity)) (by norm_num)
      _ = 3 * (Λ ^ (1 - q) * ∑ j, |A i j| ^ q) := by simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm i) (by positivity)) (by norm_num)

theorem residualSampleCovariance_symmetric {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ) :
    ∀ i j, residualSampleCovariance V i j = residualSampleCovariance V j i := by
  intro i j
  simp only [residualSampleCovariance_entry,empiricalMoment,mul_comm]

theorem empiricalProductVariance_symmetric {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ) :
    ∀ i j, empiricalProductVariance V i j = empiricalProductVariance V j i := by
  intro i j
  simp only [empiricalProductVariance,residualSampleCovariance_symmetric V i j,mul_comm]

theorem offDiagonalThreshold_measurable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (s : ℝ → ℝ → ℝ) (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2)
    (L Z : Ω → Matrix (Fin p) (Fin p) ℝ) (hL : Measurable L) (hZ : Measurable Z) :
    Measurable fun ω => offDiagonalThreshold s (L ω) (Z ω) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases hij : i = j
  · simpa only [offDiagonalThreshold,Matrix.of_apply,ite_eq_left hij] using (hZ.eval (a := i)).eval (a := j)
  · simpa only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij,Function.comp_def] using
      hs.comp (((hL.eval (a := i)).eval (a := j)).prodMk ((hZ.eval (a := i)).eval (a := j)))

theorem hardThreshold_measurable : Measurable fun x : ℝ × ℝ => hardThreshold x.1 x.2 := by
  unfold hardThreshold
  exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst) measurable_const measurable_snd

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

def selectedThresholdedResidualCovariance (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  offDiagonalThreshold s (G.selectedAdaptiveThreshold hM g C ω)
    (residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g))

theorem selectedThresholdedResidualCovariance_diagonal (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) (i : Fin p) :
    G.selectedThresholdedResidualCovariance hM g C s ω i i =
      residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g) i i :=
  offDiagonalThreshold_diagonal _ _ _ _

theorem selectedThresholdedResidualCovariance_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedThresholdedResidualCovariance hM g C s) := by
  apply offDiagonalThreshold_measurable s hs _ _ (G.selectedAdaptiveThreshold_measurable hM g C)
  exact residualSampleCovariance_measurable _
    ((selectedPcaResidual_measurable hM G.hT g).comp G.observed_measurable)

theorem selectedAdaptiveThreshold_symmetric (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (ω : Ω) :
    ∀ i j, G.selectedAdaptiveThreshold hM g C ω i j = G.selectedAdaptiveThreshold hM g C ω j i := by
  intro i j
  simp only [selectedAdaptiveThreshold,selectedProductVariance,Matrix.of_apply,
    empiricalProductVariance_symmetric _ i j]

theorem selected_thresholded_covariance_opNorm_on_events (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) {C v c q m : ℝ} (hC : 0 ≤ C)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (ω : Ω)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hvar : ∀ i j, v / 2 ≤ G.selectedProductVariance hM g ω i j ∧
      G.selectedProductVariance hM g ω i j ≤ 2 * S.residualFourth + 1)
    (herr : ∀ i j, |G.selectedResidualCovarianceError hM g ω i j| ≤
      C * Real.sqrt (v / 2) * loadingRate p T / 2)
    (hpop : ∀ i, c ≤ processPopulationSecondMoment μ G.Z G.u i i)
    (hsmall : C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate p T ≤ c)
    (hm : ∀ i, ∑ j, |processPopulationSecondMoment μ G.Z G.u i j| ^ q ≤ m) :
    ‖G.selectedThresholdedResidualCovariance hM g C s ω - processPopulationSecondMoment μ G.Z G.u‖ ≤
      3 * ((C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate p T) ^ (1 - q) * m) := by
  have hb := G.selected_adaptive_threshold_band hM g hC ω hvar
  apply offDiagonalThreshold_margin_opNorm_bound hs _ _ _ _
    (residualSampleCovariance_symmetric _) (G.selectedAdaptiveThreshold_symmetric hM g C ω)
    hq0 hq1 (by exact mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (loadingRate_nonneg _ _)) hm0
    (G.selectedAdaptiveThreshold_nonneg hM g hC ω) (fun i j => (hb i j).2) _ _ hm
  · intro i j
    simp only [processPopulationSecondMoment,Matrix.of_apply,mul_comm]
  · intro i j
    exact (herr i j).trans (div_le_div_of_nonneg_right (hb i j).1 (by norm_num))
  · intro i
    exact (hb i i).2.trans (hsmall.trans ((hpop i).trans (le_abs_self _)))

end FixedFactorSource
end
end PoetFormal
