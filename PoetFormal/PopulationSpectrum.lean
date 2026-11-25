import PoetFormal.GramSpectrum

/-! # Population factor covariance and the strong-factor spectral gap

The normalized factor second moments and zero factor-noise cross moments
are the source model's covariance conditions when the coordinates have mean
zero. Integrability is explicit here; the source-tail wrapper derives it.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {p K : ℕ}

theorem loadingGram_isHermitian (B : Matrix (Fin p) (Fin K) ℝ) : (Bᵀ * B).IsHermitian := by
  simpa using Matrix.isHermitian_conjTranspose_mul_self B

theorem signalGram_isHermitian (B : Matrix (Fin p) (Fin K) ℝ) : (B * Bᵀ).IsHermitian := by
  simpa using Matrix.isHermitian_mul_conjTranspose_self B

omit [MeasurableSpace E] in
theorem factor_population_decomposition (μ : Measure Ω) (Z : ℤ → Ω → E)
    (B : Matrix (Fin p) (Fin K) ℝ) (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hff : ∀ k l, Integrable (fun ω => f k (Z 0 ω) * f l (Z 0 ω)) μ)
    (hfu : ∀ k j, Integrable (fun ω => f k (Z 0 ω) * u j (Z 0 ω)) μ)
    (huu : ∀ i j, Integrable (fun ω => u i (Z 0 ω) * u j (Z 0 ω)) μ)
    (hfactor : ∀ k l, (∫ ω, f k (Z 0 ω) * f l (Z 0 ω) ∂μ) = if k = l then 1 else 0)
    (hcross : ∀ k j, (∫ ω, f k (Z 0 ω) * u j (Z 0 ω) ∂μ) = 0) :
    processPopulationSecondMoment μ Z (factorObservation B f u) =
      B * Bᵀ + processPopulationSecondMoment μ Z u := by
  ext i j
  let A : Ω → ℝ := fun ω => ∑ kl : Fin K × Fin K,
    (B i kl.1 * B j kl.2) * (f kl.1 (Z 0 ω) * f kl.2 (Z 0 ω))
  let D : Ω → ℝ := fun ω => ∑ k, B i k * (f k (Z 0 ω) * u j (Z 0 ω))
  let C : Ω → ℝ := fun ω => ∑ k, B j k * (u i (Z 0 ω) * f k (Z 0 ω))
  have huf k i : Integrable (fun ω => u i (Z 0 ω) * f k (Z 0 ω)) μ := by
    simpa only [mul_comm] using hfu k i
  have hA : Integrable A μ := integrable_finsetSum _ fun kl _ =>
    (hff kl.1 kl.2).const_mul _
  have hD : Integrable D μ := integrable_finsetSum _ fun k _ => (hfu k j).const_mul _
  have hC : Integrable C μ := integrable_finsetSum _ fun k _ => (huf k i).const_mul _
  have hAD : Integrable (fun ω => A ω + D ω) μ := hA.add hD
  have hADC : Integrable (fun ω => A ω + D ω + C ω) μ := hAD.add hC
  have he : (fun ω => factorObservation B f u i (Z 0 ω) * factorObservation B f u j (Z 0 ω)) =
      (fun ω => A ω + D ω + C ω + u i (Z 0 ω) * u j (Z 0 ω)) := by
    funext ω
    exact factor_pair_expansion (B i) (B j) (fun k => f k (Z 0 ω)) _ _
  change (∫ ω, factorObservation B f u i (Z 0 ω) * factorObservation B f u j (Z 0 ω) ∂μ) = _
  rw [he, integral_add hADC (huu i j), integral_add hAD hC, integral_add hA hD]
  have ha : (∫ ω, A ω ∂μ) = ∑ k, B i k * B j k := by
    rw [show (∫ ω, A ω ∂μ) = ∑ kl : Fin K × Fin K,
        (B i kl.1 * B j kl.2) * (∫ ω, f kl.1 (Z 0 ω) * f kl.2 (Z 0 ω) ∂μ) from by
      rw [integral_finsetSum _ fun kl _ => (hff kl.1 kl.2).const_mul _]
      simp only [integral_const_mul]]
    simp [hfactor, Fintype.sum_prod_type]
  have hd : (∫ ω, D ω ∂μ) = 0 := by
    rw [integral_finsetSum _ fun k _ => (hfu k j).const_mul _]
    simp only [integral_const_mul, hcross, mul_zero, Finset.sum_const_zero]
  have hcc : (∫ ω, C ω ∂μ) = 0 := by
    rw [integral_finsetSum _ fun k _ => (huf k i).const_mul _]
    simp only [integral_const_mul]
    have hc0 k : (∫ ω, u i (Z 0 ω) * f k (Z 0 ω) ∂μ) = 0 := by
      simpa only [mul_comm] using hcross k i
    simp only [hc0, mul_zero, Finset.sum_const_zero]
  rw [ha, hd, hcc]
  simp [Matrix.mul_apply, processPopulationSecondMoment]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- Strong-factor eigenvalues lose at most the residual operator norm.
This derives the spatial population gap instead of postulating it. -/
theorem strong_factor_population_eigenvalue_lower
    (B : Matrix (Fin p) (Fin K) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.IsHermitian) (hKp : K ≤ p) {a C : ℝ}
    (hstrong : ∀ k : Fin K, a * (p : ℝ) ≤
      orderedMatrixEigenvalues (Bᵀ * B) (loadingGram_isHermitian B) k)
    (hnoise : ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) R‖ ≤ C) (k : Fin K) :
    a * (p : ℝ) - C ≤ orderedMatrixEigenvalues (B * Bᵀ + R)
      ((signalGram_isHermitian B).add hR)
      (Fin.castLE hKp k) := by
  have hBB : (B * Bᵀ).IsHermitian := by simpa using Matrix.isHermitian_mul_conjTranspose_self B
  have hbt : (Bᵀ * B).IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self B
  have he : orderedMatrixEigenvalues (B * Bᵀ) hBB (Fin.castLE hKp k) =
      orderedMatrixEigenvalues (Bᵀ * B) hbt k := by
    simpa using scaled_gram_ordered_eigenvalues_eq B (show (0 : ℝ) ≤ 1 by norm_num) hKp le_rfl k
  have hw := orderedMatrixEigenvalues_sub_le_norm (B * Bᵀ) (B * Bᵀ + R) hBB (hBB.add hR)
    (Fin.castLE hKp k)
  have hn : ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (B * Bᵀ - (B * Bᵀ + R))‖ =
      ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) R‖ := by
    rw [sub_add_cancel_left, map_neg, norm_neg]
  rw [hn, he] at hw
  linarith [hstrong k]

end
end PoetFormal
