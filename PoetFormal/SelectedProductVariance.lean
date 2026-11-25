import PoetFormal.ProductVarianceMeasurable

/-! # Uniform consistency and nondegeneracy of the actual product variance

The only new lower-bound input is the primitive product variance condition in
POET Assumption 3.2(ii). No empirical variance or residual rate is assumed.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal.FixedFactorSource
noncomputable section
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_product_variance_error_tendsto_zero
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ∃ i j,
      ε < |(G n).selectedProductVarianceError (hM n) (g n) ω i j|}) atTop (𝓝 0) := by
  let D := 27 * (1 + 2 * (S.residualFourth + 1)) + 1 + (2 * S.N + 1)
  have hD : 0 ≤ D := by dsimp [D]; have := S.residualFourth_nonneg; have := S.hN; positivity
  let η := min 1 (ε / (D + 1))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hrad : productVarianceRadius S.N S.residualFourth η η η ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < D + 1 by positivity)).mp (min_le_right 1 (ε / (D + 1)))
    change η * (D + 1) ≤ ε at hh
    unfold productVarianceRadius
    dsimp [D] at hh
    nlinarith only [hh,hη.le]
  have hr := selected_residual_entries_tendsto_zero μ G hM hKM hp hT hgrowth hTp hc hpop g hg hη
  have hf := residual_fourth_error_tendsto_zero μ G hp hT hgrowth hη
  have hcov := selected_residual_covariance_entries_tendsto_zero μ G hM hKM hp hT hgrowth hTp hc hpop g hg hη
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using (hr.add hf).add hcov)
  apply Eventually.of_forall
  intro n
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
    productVarianceRadius S.N S.residualFourth η η η <
      |(G n).selectedProductVarianceError (hM n) (g n) ω i j|}) ?_).trans
    ((G n).selected_product_variance_error_tail (hM n) (g n) hη.le hη1 hη1 hη.le hη1)
  rintro ω ⟨i,j,hij⟩
  exact ⟨i,j,hrad.trans_lt hij⟩

theorem selected_product_variance_band_failure_tendsto_zero
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto (fun n => (μ n).real {ω | ∃ i j,
      (G n).selectedProductVariance (hM n) (g n) ω i j < v / 2 ∨
      2 * S.residualFourth + 1 < (G n).selectedProductVariance (hM n) (g n) ω i j}) atTop (𝓝 0) := by
  have hε : 0 < min (v / 2) 1 := lt_min (by positivity) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (selected_product_variance_error_tendsto_zero μ G hM hKM hp hT hgrowth hTp hc hpop g hg hε)
  apply Eventually.of_forall
  intro n
  apply measureReal_mono (μ := μ n)
  rintro ω ⟨i,j,hij⟩
  refine ⟨i,j,?_⟩
  change min (v / 2) 1 < |(G n).selectedProductVariance (hM n) (g n) ω i j -
    (G n).residualProductVariance i j|
  rcases hij with hlo | hup
  · have hb := hvar n i j
    have ha := neg_le_abs ((G n).selectedProductVariance (hM n) (g n) ω i j - (G n).residualProductVariance i j)
    linarith [min_le_left (v / 2) 1]
  · have hb := ((G n).residual_product_variance_bounds i j).2
    have ha := le_abs_self ((G n).selectedProductVariance (hM n) (g n) ω i j - (G n).residualProductVariance i j)
    linarith [min_le_right (v / 2) 1]

theorem selected_product_variance_band_probability_tendsto_one
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto (fun n => (μ n).real {ω | ∀ i j,
      v / 2 ≤ (G n).selectedProductVariance (hM n) (g n) ω i j ∧
      (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1})
      atTop (𝓝 1) := by
  have h := selected_product_variance_band_failure_tendsto_zero μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg
  have he n : (μ n).real {ω | ∀ i j,
      v / 2 ≤ (G n).selectedProductVariance (hM n) (g n) ω i j ∧
      (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1} =
      1 - (μ n).real {ω | ∃ i j,
        (G n).selectedProductVariance (hM n) (g n) ω i j < v / 2 ∨
        2 * S.residualFourth + 1 < (G n).selectedProductVariance (hM n) (g n) ω i j} := by
    have hm := (G n).selected_product_variance_band_measurable (hM n) (g n) (v / 2) (2 * S.residualFourth + 1)
    have hcompl := measureReal_compl hm (μ := μ n)
    simp at hcompl
    have hs : {ω | ∀ i j,
        v / 2 ≤ (G n).selectedProductVariance (hM n) (g n) ω i j ∧
        (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1}ᶜ =
        {ω | ∃ i j,
          (G n).selectedProductVariance (hM n) (g n) ω i j < v / 2 ∨
          2 * S.residualFourth + 1 < (G n).selectedProductVariance (hM n) (g n) ω i j} := by
      ext ω
      simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_forall,not_and_or,not_le]
    rw [hs] at hcompl
    linarith
  simp_rw [he]
  simpa only [sub_zero] using tendsto_const_nhds.sub h

end
end PoetFormal.FixedFactorSource
