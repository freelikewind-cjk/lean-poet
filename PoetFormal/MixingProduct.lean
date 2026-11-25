import PoetFormal.LaplaceBounds

/-! # Finite product comparison without independence

Bounded scalar factors are peeled in time order. This is the scalar comparison
needed after expanding and regrouping a matrix trace polynomial by time block.
-/
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_abs_le_one {f : Ω → ℝ} (hf : ∀ᵐ ω ∂μ, |f ω| ≤ 1) :
    |∫ ω, f ω ∂μ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
    (by simpa only [Real.norm_eq_abs] using hf)
  simpa using h

omit [IsProbabilityMeasure μ] in
theorem product_abs_le_one (F : ℕ → Ω → ℝ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |F i ω| ≤ 1) (n : ℕ) :
    ∀ᵐ ω ∂μ, |∏ i ∈ Finset.range n, F i ω| ≤ 1 := by
  have ha := (ae_all_iff.mpr hb)
  filter_upwards [ha] with ω hω
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hω i)

/-- The error grows linearly in the number of blocks, not exponentially in it.
Unused blocks may have the factor identically one. -/
theorem mixing_product_integral_comparison
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (F : ℕ → Ω → ℝ)
    (hP : ∀ i j, j < i → Measurable[m₁ i] (F j))
    (hF : ∀ i, Measurable[m₂ i] (F i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, |F i ω| ≤ 1)
    {α : ℝ} (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α)
    (n : ℕ) :
    |(∫ ω, ∏ i ∈ Finset.range n, F i ω ∂μ) -
      ∏ i ∈ Finset.range n, ∫ ω, F i ω ∂μ| ≤ 4 * n * α := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P := fun ω => ∏ i ∈ Finset.range n, F i ω
    have hp : Measurable[m₁ n] P := by
      exact Finset.measurable_prod (Finset.range n) fun i hi => hP n i (Finset.mem_range.mp hi)
    have hpb : ∀ᵐ ω ∂μ, |P ω| ≤ 1 := product_abs_le_one F hb n
    have hpLp := bounded_memLp μ (hp.mono (h₁ n) le_rfl) hpb 2
    have hfLp := bounded_memLp μ ((hF n).mono (h₂ n) le_rfl) (hb n) 2
    have hc := Mixing.abs_covariance_le_of_bounded (h₁ n) (h₂ n) hp (hF n) hpb (hb n)
    rw [covariance_eq_sub hpLp hfLp] at hc
    simp only [Pi.mul_apply, mul_one] at hc
    have hc' : |(∫ ω, P ω * F n ω ∂μ) - (∫ ω, P ω ∂μ) * ∫ ω, F n ω ∂μ| ≤ 4 * α :=
      hc.trans (mul_le_mul_of_nonneg_left (hmix n) (by norm_num))
    have hfint := integral_abs_le_one (hb n)
    have hi' : |((∫ ω, P ω ∂μ) - ∏ i ∈ Finset.range n, ∫ ω, F i ω ∂μ) *
        ∫ ω, F n ω ∂μ| ≤ 4 * n * α := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hfint (abs_nonneg _)).trans (by simpa [P] using ih)
    simp only [Finset.prod_range_succ]
    have he : (∫ ω, P ω * F n ω ∂μ) -
        (∏ i ∈ Finset.range n, ∫ ω, F i ω ∂μ) * (∫ ω, F n ω ∂μ) =
        ((∫ ω, P ω * F n ω ∂μ) - (∫ ω, P ω ∂μ) * ∫ ω, F n ω ∂μ) +
        ((∫ ω, P ω ∂μ) - ∏ i ∈ Finset.range n, ∫ ω, F i ω ∂μ) * ∫ ω, F n ω ∂μ := by ring
    change |(∫ ω, P ω * F n ω ∂μ) - _| ≤ _
    rw [he]
    have ha := (abs_add_le _ _).trans (add_le_add hc' hi')
    push_cast
    nlinarith

end
end PoetFormal
