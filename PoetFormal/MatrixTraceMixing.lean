import PoetFormal.MatrixTraceWords
import PoetFormal.MixingPolynomial
import Mathlib.Probability.IdentDistrib

/-! # Matrix trace moment comparison with independent block copies

The error includes the full word count. Independence is required only on the
comparison space; the source family is controlled by its past/future mixing.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

def matrixTraceFactor {Ω : Type*} {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ) (k : ℕ)
    (w : MatrixTraceWord p N k) (j : ℕ) (ω : Ω) : ℝ :=
  if h : j < N then matrixWordBlockFactor (X ⟨j,h⟩ ω) ⟨j,h⟩ k w.val.1 w.val.2 else 1

@[simp] theorem matrixTraceFactor_fin {Ω : Type*} {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ) (k : ℕ)
    (w : MatrixTraceWord p N k) (j : Fin N) (ω : Ω) :
    matrixTraceFactor X k w j ω = matrixWordBlockFactor (X j ω) j k w.val.1 w.val.2 := by
  simp [matrixTraceFactor, j.isLt]

theorem matrix_trace_power_factor_sum {Ω : Type*} {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (ω : Ω) :
    Matrix.trace ((∑ b, X b ω) ^ k) =
      ∑ w : MatrixTraceWord p N k, ∏ j ∈ Finset.range N, matrixTraceFactor X k w j ω := by
  rw [matrix_trace_power_closed_word_sum]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∏ j : Fin N, matrixTraceFactor X k w j ω := by simp only [matrixTraceFactor_fin]
    _ = _ := Fin.prod_univ_eq_prod_range (fun j => matrixTraceFactor X k w j ω) N

theorem matrix_trace_mixing_independent_comparison
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p N : ℕ} (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin N → Ω' → Matrix (Fin p) (Fin p) ℝ)
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (hP : ∀ i (b : Fin N), b.val < i → Measurable[m₁ i] (X b))
    (hF : ∀ b : Fin N, Measurable[m₂ b.val] (X b))
    (hXb : ∀ b, ∀ᵐ ω ∂μ, ∀ i j, |X b ω i j| ≤ 1)
    (hY : ∀ b, Measurable (Y b))
    (hYb : ∀ b, ∀ᵐ ω ∂ν, ∀ i j, |Y b ω i j| ≤ 1)
    (hind : RMT.MatrixBernsteinIndependent Y ν)
    (hlaw : ∀ b, IdentDistrib (X b) (Y b) μ ν)
    {α : ℝ} (hα : 0 ≤ α) (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α)
    (k : ℕ) :
    |(∫ ω, Matrix.trace ((∑ b, X b ω) ^ k) ∂μ) -
      (∫ ω, Matrix.trace ((∑ b, Y b ω) ^ k) ∂ν)| ≤
      4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * α := by
  let F := matrixTraceFactor X k
  let G := matrixTraceFactor Y k
  have hcont (w : MatrixTraceWord p N k) (b : Fin N) :=
    (matrixWordBlockFactor_continuous b k w.val.1 w.val.2).measurable
  have hFP : ∀ w i j, j < i → Measurable[m₁ i] (F w j) := by
    intro w i j hji
    change Measurable[m₁ i] (fun ω => F w j ω)
    by_cases hj : j < N
    · simpa only [F, matrixTraceFactor, dite_eq_left hj, Function.comp_def] using (hcont w ⟨j,hj⟩).comp (hP i ⟨j,hj⟩ hji)
    · simpa only [F, matrixTraceFactor, dite_eq_right hj] using (measurable_const : Measurable[m₁ i] (fun _ : Ω => (1 : ℝ)))
  have hFF : ∀ w i, Measurable[m₂ i] (F w i) := by
    intro w i
    change Measurable[m₂ i] (fun ω => F w i ω)
    by_cases hi : i < N
    · simpa only [F, matrixTraceFactor, dite_eq_left hi, Function.comp_def] using (hcont w ⟨i,hi⟩).comp (hF ⟨i,hi⟩)
    · simpa only [F, matrixTraceFactor, dite_eq_right hi] using (measurable_const : Measurable[m₂ i] (fun _ : Ω => (1 : ℝ)))
  have hFb : ∀ w i, ∀ᵐ ω ∂μ, |F w i ω| ≤ 1 := by
    intro w i
    by_cases hi : i < N
    · filter_upwards [hXb ⟨i,hi⟩] with ω hω
      simpa only [F, matrixTraceFactor, dite_eq_left hi] using
        matrixWordBlockFactor_abs_le_one _ hω ⟨i,hi⟩ k w.val.1 w.val.2
    · simp [F, matrixTraceFactor, hi]
  have hGM : ∀ w i, Measurable (G w i) := by
    intro w i
    change Measurable (fun ω => G w i ω)
    by_cases hi : i < N
    · simpa only [G, matrixTraceFactor, dite_eq_left hi, Function.comp_def] using (hcont w ⟨i,hi⟩).comp (hY ⟨i,hi⟩)
    · simpa only [G, matrixTraceFactor, dite_eq_right hi] using (measurable_const : Measurable (fun _ : Ω' => (1 : ℝ)))
  have hGb : ∀ w i, ∀ᵐ ω ∂ν, |G w i ω| ≤ 1 := by
    intro w i
    by_cases hi : i < N
    · filter_upwards [hYb ⟨i,hi⟩] with ω hω
      simpa only [G, matrixTraceFactor, dite_eq_left hi] using
        matrixWordBlockFactor_abs_le_one _ hω ⟨i,hi⟩ k w.val.1 w.val.2
    · simp [G, matrixTraceFactor, hi]
  have hGI : ∀ w, iIndepFun (fun i : Fin N => G w i) ν := by
    intro w
    unfold RMT.MatrixBernsteinIndependent at hind
    have h := hind.comp (fun b A => matrixWordBlockFactor A b k w.val.1 w.val.2) (hcont w)
    change iIndepFun (fun i : Fin N => fun ω => G w i ω) ν
    simpa only [Function.comp_def, G, matrixTraceFactor_fin] using h
  have hmean : ∀ w i, i < N → (∫ ω, F w i ω ∂μ) = ∫ ω, G w i ω ∂ν := by
    intro w i hi
    have h := ((hlaw ⟨i,hi⟩).comp (hcont w ⟨i,hi⟩)).integral_eq
    simpa only [F, G, matrixTraceFactor, dite_eq_left hi, Function.comp_def] using h
  have h := mixing_polynomial_independent_comparison m₁ m₂ h₁ h₂ F G hFP hFF hFb
    hmix N hGM hGb hGI hmean
  dsimp only [F, G] at h
  simp_rw [← matrix_trace_power_factor_sum] at h
  apply h.trans
  have hc : (Fintype.card (MatrixTraceWord p N k) : ℝ) ≤ (p : ℝ) * ((N : ℝ) * p) ^ k := by
    exact_mod_cast matrixTraceWord_card_le p N k
  nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 * (N : ℝ) * α by positivity)]

end
end PoetFormal
