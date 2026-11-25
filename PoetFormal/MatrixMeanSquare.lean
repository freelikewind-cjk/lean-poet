import PoetFormal.MatrixNorm
import PoetFormal.FactorMoments

/-! # Dimension-normalized matrix mean-square bounds

Entrywise second moments imply a Frobenius bound and hence an actual
Euclidean operator-norm bound, without a union bound over entries.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

def matrixEntrySquareSum {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem matrixEntrySquareSum_nonneg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ matrixEntrySquareSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The norm is of the actual Euclidean continuous linear map. -/
theorem matrix_euclidean_norm_le_sqrt_entries {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) A‖ ≤ Real.sqrt (matrixEntrySquareSum A) := by
  apply (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) A).opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow, Real.sq_sqrt (matrixEntrySquareSum_nonneg A),
    EuclideanSpace.real_norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => x j)
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem matrix_euclidean_norm_sq_le_entries {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) A‖ ^ 2 ≤ matrixEntrySquareSum A := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (matrix_euclidean_norm_le_sqrt_entries A) 2
  simpa only [Real.sq_sqrt (matrixEntrySquareSum_nonneg A)] using h

variable {Ω : Type*} [MeasurableSpace Ω] {p q T : ℕ}

theorem matrix_entry_square_integral_le (μ : Measure Ω)
    (A : Ω → Matrix (Fin p) (Fin q) ℝ) {L : ℝ}
    (hi : ∀ i j, Integrable (fun ω => A ω i j ^ 2) μ)
    (hm : ∀ i j, ∫ ω, A ω i j ^ 2 ∂μ ≤ L / (T : ℝ)) :
    Integrable (fun ω => matrixEntrySquareSum (A ω)) μ ∧
      (∫ ω, matrixEntrySquareSum (A ω) ∂μ) ≤ (p : ℝ) * q * L / T := by
  have hint := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hi i j))
  refine ⟨hint, ?_⟩
  unfold matrixEntrySquareSum
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  calc
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin q, L / (T : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hm i j
    _ = _ := by simp; ring

/-- Dividing by p*q cancels the number of entries. This is not a maximum-entry bound. -/
theorem matrix_entry_square_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix (Fin p) (Fin q) ℝ) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T)
    {L a : ℝ} (ha : 0 < a)
    (hi : ∀ i j, Integrable (fun ω => A ω i j ^ 2) μ)
    (hm : ∀ i j, ∫ ω, A ω i j ^ 2 ∂μ ≤ L / (T : ℝ)) :
    μ.real {ω | (p : ℝ) * q * a < matrixEntrySquareSum (A ω)} ≤ L / ((T : ℝ) * a) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have htR : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨hint, hmean⟩ := matrix_entry_square_integral_le μ A hi hm
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => matrixEntrySquareSum_nonneg (A ω)) hint ((p : ℝ) * q * a)
  have htail : μ.real {ω | (p : ℝ) * q * a ≤ matrixEntrySquareSum (A ω)} ≤
      ((p : ℝ) * q * L / T) / ((p : ℝ) * q * a) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [hmark.trans hmean]
  have hid : ((p : ℝ) * q * L / T) / ((p : ℝ) * q * a) = L / ((T : ℝ) * a) := by
    field_simp
  rw [hid] at htail
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | (p : ℝ) * q * a ≤ matrixEntrySquareSum (A ω)}) ?_) htail
  intro ω hω
  change (p : ℝ) * q * a < matrixEntrySquareSum (A ω) at hω
  exact hω.le

/-- Square matrices: a p-normalized spectral error has a dimension-free
failure bound when each entry has mean-square error L/T. -/
theorem matrix_euclidean_norm_scaled_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix (Fin p) (Fin p) ℝ) (hp : 0 < p) (hT : 0 < T)
    {L ε : ℝ} (hε : 0 < ε)
    (hi : ∀ i j, Integrable (fun ω => A ω i j ^ 2) μ)
    (hm : ∀ i j, ∫ ω, A ω i j ^ 2 ∂μ ≤ L / (T : ℝ)) :
    μ.real {ω | ε * (p : ℝ) < ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (A ω)‖} ≤ L / ((T : ℝ) * ε ^ 2) := by
  have htail := matrix_entry_square_tail μ A hp hp hT (sq_pos_of_pos hε) hi hm
  apply le_trans (measureReal_mono (μ := μ) ?_) htail
  intro ω hω
  change ε * (p : ℝ) < ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (A ω)‖ at hω
  have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ ε * (p : ℝ)) (norm_nonneg _)).mpr hω
  have hbound := hsq.trans_le (matrix_euclidean_norm_sq_le_entries (A ω))
  change (p : ℝ) * p * ε ^ 2 < matrixEntrySquareSum (A ω)
  convert hbound using 1
  ring

end
end PoetFormal
