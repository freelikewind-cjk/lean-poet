import PoetFormal.FactorRecoveryIdentity

/-! # Combining PCA error contributions on a sample spectral event

These are deterministic implications on the event lambda_K >= d*p.
Deriving that event's probability from the source model remains necessary;
none of these lemmas claims the unconditional factor-recovery theorem.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

theorem norm_add_four_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have ht : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc
      _ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := add_le_add (norm_add_le (a + b) c) le_rfl
      _ ≤ _ := add_le_add (add_le_add (norm_add_le a b) le_rfl) le_rfl
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖c‖ - ‖d‖),
    sq_nonneg ((‖a‖ + ‖b‖) - (‖c‖ + ‖d‖))]

/-- The inverse selected-eigenvalue action is bounded on its spectral event.
The lower bound is explicitly a sample event, not a population assumption. -/
theorem pca_factor_error_norm_sq_le (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T) (ω : Ω) {d : ℝ} (hd : 0 < d)
    (heig : ∀ k, d * (p : ℝ) ≤ pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k)
    (t : Fin T) :
    ‖pcaFactorErrorRow B (F ω) (U ω) hK t‖ ^ 2 ≤
      (1 / d) ^ 2 * ‖pcaSourceSum μ B F U hK t ω‖ ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos k : 0 < pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k :=
    (mul_pos hd hpR).trans_le (heig k)
  have hscale k : (p : ℝ) / pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k ≤ 1 / d := by
    apply (div_le_div_iff₀ (hpos k) hd).mpr
    simpa only [one_mul, mul_comm] using heig k
  simp only [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ k, ((p : ℝ) / pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k) ^ 2 *
        (pcaSourceSum μ B F U hK t ω k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pca_factor_error_four_terms μ B F U hp hT hK ω (fun j => (hpos j).ne') t k,
        mul_pow]
    _ ≤ ∑ k, (1 / d) ^ 2 * (pcaSourceSum μ B F U hK t ω k) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hpR.le (hpos k).le) (hscale k) 2) (sq_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- C.2 -> pointwise squared error, after bounding the four source columns. -/
theorem pca_factor_error_components_bound (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T) (ω : Ω) {d : ℝ} (hd : 0 < d)
    (heig : ∀ k, d * (p : ℝ) ≤ pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k)
    (t : Fin T) :
    let Y := B * (F ω)ᵀ + U ω
    ‖pcaFactorErrorRow B (F ω) (U ω) hK t‖ ^ 2 ≤ 4 / d ^ 2 *
      (‖pcaWeightedColumn Y hK (fun s => meanResidualGram μ U s t)‖ ^ 2 +
       ‖pcaWeightedColumn Y hK (fun s => residualZeta μ U s t ω)‖ ^ 2 +
       ‖pcaWeightedColumn Y hK (fun s => factorEta B (factorRows F) U s t ω)‖ ^ 2 +
       ‖pcaWeightedColumn Y hK (fun s => factorXi B (factorRows F) U s t ω)‖ ^ 2) := by
  have h := pca_factor_error_norm_sq_le μ B F U hp hT hK ω hd heig t
  have hn := norm_add_four_sq_le
    (pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => meanResidualGram μ U s t))
    (pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => residualZeta μ U s t ω))
    (pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => factorEta B (factorRows F) U s t ω))
    (pcaWeightedColumn (B * (F ω)ᵀ + U ω) hK (fun s => factorXi B (factorRows F) U s t ω))
  have hh := h.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg (1 / d)))
  convert hh using 1
  ring

def pcaFactorMeanError (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) : ℝ :=
  (∑ t, ‖pcaFactorErrorRow B F U hK t‖ ^ 2) / (T : ℝ)

/-- The mean factor error is controlled by the four C.7 contributions,
with the sample spectral-event condition still explicit. -/
theorem pca_factor_mean_error_components (μ : Measure Ω) (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ T) (ω : Ω) {d : ℝ} (hd : 0 < d)
    (heig : ∀ k, d * (p : ℝ) ≤ pcaEigenvalues (B * (F ω)ᵀ + U ω) hK k) :
    let Y := B * (F ω)ᵀ + U ω
    pcaFactorMeanError B (F ω) (U ω) hK ≤ 4 / d ^ 2 *
      (pcaMeanSquare Y hK (fun s t => meanResidualGram μ U s t) +
       pcaMeanSquare Y hK (fun s t => residualZeta μ U s t ω) +
       pcaMeanSquare Y hK (fun s t => factorEta B (factorRows F) U s t ω) +
       pcaMeanSquare Y hK (fun s t => factorXi B (factorRows F) U s t ω)) := by
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) =>
    pca_factor_error_components_bound μ B F U hp hT hK ω hd heig t)
  have h := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg T)
  dsimp only at h ⊢
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  unfold pcaFactorMeanError pcaMeanSquare
  convert h using 1
  ring

end
end PoetFormal
