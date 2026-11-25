import PoetFormal.AverageLinear

/-! # The actual factor-model second-moment error

The identity centers every product by its own expectation. Factor-noise
uncorrelatedness is not needed for this algebra, and no estimator-error
assumption is substituted for the observed sample matrix.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

theorem factor_pair_expansion (b c f : Fin K → ℝ) (u v : ℝ) :
    ((∑ k, b k * f k) + u) * ((∑ l, c l * f l) + v) =
      (∑ kl : Fin K × Fin K, (b kl.1 * c kl.2) * (f kl.1 * f kl.2)) +
      (∑ k, b k * (f k * v)) + (∑ l, c l * (u * f l)) + u * v := by
  have hff : (∑ k, b k * f k) * (∑ l, c l * f l) =
      ∑ kl : Fin K × Fin K, (b kl.1 * c kl.2) * (f kl.1 * f kl.2) := by
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hfv : (∑ k, b k * f k) * v = ∑ k, b k * (f k * v) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have huf : u * (∑ l, c l * f l) = ∑ l, c l * (u * f l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [add_mul, mul_add, mul_add, hff, hfv, huf]
  ring

theorem centeredAverage_pair_expansion (μ : Measure Ω)
    (f : Fin K → Fin T → Ω → ℝ) (u v : Fin T → Ω → ℝ) (b c : Fin K → ℝ)
    (hff : ∀ k l t, Integrable (fun ω => f k t ω * f l t ω) μ)
    (hfv : ∀ k t, Integrable (fun ω => f k t ω * v t ω) μ)
    (huf : ∀ l t, Integrable (fun ω => u t ω * f l t ω) μ)
    (huv : ∀ t, Integrable (fun ω => u t ω * v t ω) μ) (ω : Ω) :
    centeredAverage μ (fun t ω => ((∑ k, b k * f k t ω) + u t ω) *
      ((∑ l, c l * f l t ω) + v t ω)) ω =
      (∑ kl : Fin K × Fin K, (b kl.1 * c kl.2) *
        centeredAverage μ (fun t ω => f kl.1 t ω * f kl.2 t ω) ω) +
      (∑ k, b k * centeredAverage μ (fun t ω => f k t ω * v t ω) ω) +
      (∑ l, c l * centeredAverage μ (fun t ω => u t ω * f l t ω) ω) +
      centeredAverage μ (fun t ω => u t ω * v t ω) ω := by
  let A : Fin T → Ω → ℝ := fun t ω =>
    ∑ kl : Fin K × Fin K, (b kl.1 * c kl.2) * (f kl.1 t ω * f kl.2 t ω)
  let B : Fin T → Ω → ℝ := fun t ω => ∑ k, b k * (f k t ω * v t ω)
  let C : Fin T → Ω → ℝ := fun t ω => ∑ l, c l * (u t ω * f l t ω)
  let D : Fin T → Ω → ℝ := fun t ω => u t ω * v t ω
  have hA t : Integrable (A t) μ := integrable_finsetSum Finset.univ
    (fun kl _ => (hff kl.1 kl.2 t).const_mul (b kl.1 * c kl.2))
  have hB t : Integrable (B t) μ := integrable_finsetSum Finset.univ
    (fun k _ => (hfv k t).const_mul (b k))
  have hC t : Integrable (C t) μ := integrable_finsetSum Finset.univ
    (fun l _ => (huf l t).const_mul (c l))
  have hAB t : Integrable (fun ω => A t ω + B t ω) μ := (hA t).add (hB t)
  have hABC t : Integrable (fun ω => A t ω + B t ω + C t ω) μ := (hAB t).add (hC t)
  have hfun : (fun t ω => ((∑ k, b k * f k t ω) + u t ω) *
      ((∑ l, c l * f l t ω) + v t ω)) = (fun t ω => A t ω + B t ω + C t ω + D t ω) := by
    funext t ω
    exact factor_pair_expansion b c (fun k => f k t ω) (u t ω) (v t ω)
  rw [hfun, centeredAverage_add μ (fun t ω => A t ω + B t ω + C t ω) D hABC huv ω,
    centeredAverage_add μ (fun t ω => A t ω + B t ω) C hAB hC ω,
    centeredAverage_add μ A B hA hB ω]
  have ha : centeredAverage μ A ω =
      ∑ kl : Fin K × Fin K, (b kl.1 * c kl.2) *
        centeredAverage μ (fun t ω => f kl.1 t ω * f kl.2 t ω) ω := by
    rw [centeredAverage_sum μ
      (fun (kl : Fin K × Fin K) t ω => (b kl.1 * c kl.2) * (f kl.1 t ω * f kl.2 t ω))
      (fun kl t => (hff kl.1 kl.2 t).const_mul (b kl.1 * c kl.2)) ω]
    exact Finset.sum_congr rfl fun kl _ => centeredAverage_const_mul μ _ _ ω
  have hb : centeredAverage μ B ω =
      ∑ k, b k * centeredAverage μ (fun t ω => f k t ω * v t ω) ω := by
    rw [centeredAverage_sum μ (fun k t ω => b k * (f k t ω * v t ω))
      (fun k t => (hfv k t).const_mul (b k)) ω]
    exact Finset.sum_congr rfl fun k _ => centeredAverage_const_mul μ _ _ ω
  have hc : centeredAverage μ C ω =
      ∑ l, c l * centeredAverage μ (fun t ω => u t ω * f l t ω) ω := by
    rw [centeredAverage_sum μ (fun l t ω => c l * (u t ω * f l t ω))
      (fun l t => (huf l t).const_mul (c l)) ω]
    exact Finset.sum_congr rfl fun l _ => centeredAverage_const_mul μ _ _ ω
  rw [ha, hb, hc]

def factorObservation {E : Type*} (B : Matrix (Fin p) (Fin K) ℝ)
    (f : Fin K → E → ℝ) (u : Fin p → E → ℝ) (i : Fin p) (z : E) : ℝ :=
  (∑ k, B i k * f k z) + u i z

theorem measurable_factorObservation {E : Type*} [MeasurableSpace E]
    (B : Matrix (Fin p) (Fin K) ℝ) (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hf : ∀ k, Measurable (f k)) (hu : ∀ i, Measurable (u i)) (i : Fin p) :
    Measurable (factorObservation B f u i) :=
  (Finset.measurable_sum _ (fun k _ => (hf k).const_mul (B i k))).add (hu i)

theorem observed_product_error_expansion {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) (Z : ℤ → Ω → E) (B : Matrix (Fin p) (Fin K) ℝ)
    (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hff : ∀ k l (t : Fin T), Integrable (fun ω => f k (Z (t : ℤ) ω) * f l (Z (t : ℤ) ω)) μ)
    (hfu : ∀ k j (t : Fin T), Integrable (fun ω => f k (Z (t : ℤ) ω) * u j (Z (t : ℤ) ω)) μ)
    (huf : ∀ i k (t : Fin T), Integrable (fun ω => u i (Z (t : ℤ) ω) * f k (Z (t : ℤ) ω)) μ)
    (huu : ∀ i j (t : Fin T), Integrable (fun ω => u i (Z (t : ℤ) ω) * u j (Z (t : ℤ) ω)) μ)
    (ω : Ω) (i j : Fin p) :
    sampleProductError μ Z (factorObservation B f u) (factorObservation B f u) T ω i j =
      (∑ kl : Fin K × Fin K, (B i kl.1 * B j kl.2) * sampleProductError μ Z f f T ω kl.1 kl.2) +
      (∑ k, B i k * sampleProductError μ Z f u T ω k j) +
      (∑ l, B j l * sampleProductError μ Z u f T ω i l) + sampleProductError μ Z u u T ω i j :=
  centeredAverage_pair_expansion μ (fun k t ω => f k (Z (t : ℤ) ω))
    (fun t ω => u i (Z (t : ℤ) ω)) (fun t ω => u j (Z (t : ℤ) ω)) (B i) (B j)
    hff (fun k t => hfu k j t) (fun l t => huf i l t) (huu i j) ω

end
end PoetFormal
