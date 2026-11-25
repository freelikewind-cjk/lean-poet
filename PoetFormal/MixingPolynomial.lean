import PoetFormal.MixingProduct
import Mathlib.Probability.Independence.Integration

/-! # Finite polynomial comparison for dependent blocks

Repeated occurrences of a block must be grouped before independence is used.
The finite-sum estimate keeps the number of scalar monomials explicit.
No matrix trace expansion is assumed or claimed here.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

def groupedWordFactor {Q : Type*} [Fintype Q] (block : Q → ℕ)
    (value : Q → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => block i = j), value i

theorem word_product_eq_grouped {Q : Type*} [Fintype Q] (block : Q → ℕ)
    (value : Q → ℝ) {N : ℕ} (hblock : ∀ i, block i < N) :
    (∏ i, value i) = ∏ j ∈ Finset.range N, groupedWordFactor block value j := by
  classical
  exact (Finset.prod_fiberwise_of_maps_to
    (fun i (_ : i ∈ (Finset.univ : Finset Q)) => Finset.mem_range.mpr (hblock i)) value).symm

theorem grouped_word_abs_le_one {Q : Type*} [Fintype Q] (block : Q → ℕ)
    (value : Q → ℝ) (hb : ∀ i, |value i| ≤ 1) (j : ℕ) :
    |groupedWordFactor block value j| ≤ 1 := by
  unfold groupedWordFactor
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hb i)

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Type*} [Fintype W]

theorem mixing_polynomial_integral_comparison
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (F : W → ℕ → Ω → ℝ)
    (hP : ∀ w i j, j < i → Measurable[m₁ i] (F w j))
    (hF : ∀ w i, Measurable[m₂ i] (F w i))
    (hb : ∀ w i, ∀ᵐ ω ∂μ, |F w i ω| ≤ 1)
    {α : ℝ} (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α) (N : ℕ) :
    |(∫ ω, ∑ w, ∏ i ∈ Finset.range N, F w i ω ∂μ) -
      ∑ w, ∏ i ∈ Finset.range N, ∫ ω, F w i ω ∂μ| ≤
      4 * Fintype.card W * N * α := by
  classical
  have hi (w : W) : Integrable (fun ω => ∏ i ∈ Finset.range N, F w i ω) μ := by
    apply (bounded_memLp μ _ (product_abs_le_one (F w) (hb w) N) 1).integrable le_rfl
    exact Finset.measurable_prod (Finset.range N) fun i _ => (hF w i).mono (h₂ i) le_rfl
  rw [integral_finsetSum _ (fun w _ => hi w), ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mixing_product_integral_comparison m₁ m₂ h₁ h₂ (F w) (hP w) (hF w) (hb w) hmix N
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
    mul_assoc, mul_comm] using h

/-- Comparison against actual independent copies, with all marginal expectations explicit. -/
theorem mixing_polynomial_independent_comparison
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (F : W → ℕ → Ω → ℝ) (Y : W → ℕ → Ω' → ℝ)
    (hP : ∀ w i j, j < i → Measurable[m₁ i] (F w j))
    (hF : ∀ w i, Measurable[m₂ i] (F w i))
    (hb : ∀ w i, ∀ᵐ ω ∂μ, |F w i ω| ≤ 1)
    {α : ℝ} (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α) (N : ℕ)
    (hY : ∀ w i, Measurable (Y w i))
    (hYb : ∀ w i, ∀ᵐ ω ∂ν, |Y w i ω| ≤ 1)
    (hYi : ∀ w, iIndepFun (fun i : Fin N => Y w i) ν)
    (hmean : ∀ w i, i < N → (∫ ω, F w i ω ∂μ) = ∫ ω, Y w i ω ∂ν) :
    |(∫ ω, ∑ w, ∏ i ∈ Finset.range N, F w i ω ∂μ) -
      (∫ ω, ∑ w, ∏ i ∈ Finset.range N, Y w i ω ∂ν)| ≤
      4 * Fintype.card W * N * α := by
  classical
  have hi (w : W) : Integrable (fun ω => ∏ i ∈ Finset.range N, Y w i ω) ν := by
    apply (bounded_memLp ν _ (product_abs_le_one (Y w) (hYb w) N) 1).integrable le_rfl
    exact Finset.measurable_prod (Finset.range N) fun i _ => hY w i
  have he (w : W) : (∫ ω, ∏ i ∈ Finset.range N, Y w i ω ∂ν) =
      ∏ i ∈ Finset.range N, ∫ ω, F w i ω ∂μ := by
    have h := (hYi w).integral_fun_prod_eq_prod_integral (fun i => (hY w i).aestronglyMeasurable)
    calc
      _ = ∫ ω, ∏ i : Fin N, Y w i ω ∂ν := integral_congr_ae (.of_forall fun ω =>
        (Fin.prod_univ_eq_prod_range (fun i => Y w i ω) N).symm)
      _ = ∏ i : Fin N, ∫ ω, Y w i ω ∂ν := h
      _ = ∏ i ∈ Finset.range N, ∫ ω, Y w i ω ∂ν :=
        Fin.prod_univ_eq_prod_range (fun i => ∫ ω, Y w i ω ∂ν) N
      _ = _ := Finset.prod_congr rfl fun i hi => (hmean w i (Finset.mem_range.mp hi)).symm
  rw [integral_finsetSum _ (fun w _ => hi w)]
  simp_rw [he]
  exact mixing_polynomial_integral_comparison m₁ m₂ h₁ h₂ F hP hF hb hmix N

end Probability
end
end PoetFormal
