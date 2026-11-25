import PoetFormal.ObservationCovarianceBounds
import PoetFormal.SampleCovarianceBasic
import StatsMLlib.LinearAlgebra.Matrix.Perturbation

/-! # Observed sample matrices and spatial eigenvalue perturbations

Weyl's theorem is reused from the pinned StatsMLlib. The population signal
gap and the spatial/time-Gram nonzero-spectrum correspondence are separate
obligations; this file does not claim they follow from perturbation alone.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {p T K : ℕ}

def spatialSampleSecondMoment (Y : Matrix (Fin p) (Fin T) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (T : ℝ)⁻¹ • (Y * Yᵀ)

/-- The matrix orientation used here agrees with the baseline sample-moment
definition after moving the observation-time index to the first position. -/
theorem spatialSampleSecondMoment_eq_sampleSecondMoment (Y : Matrix (Fin p) (Fin T) ℝ) :
    spatialSampleSecondMoment Y = sampleSecondMoment (fun t (_ : Unit) i => Y i t) () := by
  ext i j
  simp only [spatialSampleSecondMoment, sampleSecondMoment, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  ring

def processPopulationSecondMoment (μ : Measure Ω) (Z : ℤ → Ω → E) (g : Fin p → E → ℝ) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => ∫ ω, g i (Z 0 ω) * g j (Z 0 ω) ∂μ

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem factorObservation_window (Z : ℤ → Ω → E) (B : Matrix (Fin p) (Fin K) ℝ)
    (f : Fin K → E → ℝ) (u : Fin p → E → ℝ) (ω : Ω) :
    processWindow (fun i s ω => factorObservation B f u i (Z s ω)) T ω =
      B * (Matrix.of fun (t : Fin T) k => f k (Z (t : ℤ) ω))ᵀ +
        processWindow (fun i s ω => u i (Z s ω)) T ω := by
  ext i t
  simp [processWindow, factorObservation, Matrix.mul_apply, Matrix.transpose_apply]

theorem sampleProductError_eq_matrix_difference (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → E) (g : Fin p → E → ℝ)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hg : ∀ i, Measurable (g i)) (hT : 0 < T) (ω : Ω) :
    sampleProductError μ Z g g T ω =
      spatialSampleSecondMoment (processWindow (fun i s ω => g i (Z s ω)) T ω) -
        processPopulationSecondMoment μ Z g := by
  ext i j
  rw [sampleProductError_eq μ Z g g hstat hZ hg hg hT ω i j]
  simp only [spatialSampleSecondMoment, processPopulationSecondMoment, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, processWindow]
  ring

theorem spatialSampleSecondMoment_isHermitian (Y : Matrix (Fin p) (Fin T) ℝ) :
    (spatialSampleSecondMoment Y).IsHermitian := by
  apply Matrix.IsHermitian.smul
  · simpa using Matrix.isHermitian_mul_conjTranspose_self Y
  · exact isSelfAdjoint_iff.mpr rfl

omit [MeasurableSpace E] in
theorem processPopulationSecondMoment_isHermitian (μ : Measure Ω) (Z : ℤ → Ω → E)
    (g : Fin p → E → ℝ) : (processPopulationSecondMoment μ Z g).IsHermitian := by
  ext i j
  simp only [processPopulationSecondMoment, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  apply integral_congr_ae
  exact .of_forall fun ω => mul_comm _ _

def orderedMatrixEigenvalues (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian) : Fin p → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues (by simp)

theorem orderedMatrixEigenvalues_sub_le_norm (A B : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin p) :
    orderedMatrixEigenvalues A hA k - orderedMatrixEigenvalues B hB k ≤
      ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (A - B)‖ := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_sub_le_opNorm
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) (by simp) k
  have he : (Matrix.toEuclideanLin A - Matrix.toEuclideanLin B).toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (A - B) := by
    rw [← map_sub]
    rfl
  rw [he] at h
  exact h

omit [MeasurableSpace Ω] in
/-- A small selected sample eigenvalue forces a large covariance error,
provided the explicitly displayed population eigenvalue gap holds. -/
theorem spatial_bad_spectrum_subset (Y : Ω → Matrix (Fin p) (Fin T) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.IsHermitian) (hK : K ≤ p) {d : ℝ}
    (hgap : ∀ k : Fin K, 2 * d * (p : ℝ) ≤ orderedMatrixEigenvalues S hS (Fin.castLE hK k)) :
    {ω | ∃ k : Fin K, orderedMatrixEigenvalues (spatialSampleSecondMoment (Y ω))
      (spatialSampleSecondMoment_isHermitian (Y ω)) (Fin.castLE hK k) < d * (p : ℝ)} ⊆
    {ω | d * (p : ℝ) < ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (spatialSampleSecondMoment (Y ω) - S)‖} := by
  rintro ω ⟨k, hk⟩
  have hw := orderedMatrixEigenvalues_sub_le_norm S (spatialSampleSecondMoment (Y ω)) hS
    (spatialSampleSecondMoment_isHermitian (Y ω)) (Fin.castLE hK k)
  have hn : ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (S - spatialSampleSecondMoment (Y ω))‖ =
      ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (spatialSampleSecondMoment (Y ω) - S)‖ := by
    rw [map_sub, map_sub, norm_sub_rev]
  rw [hn] at hw
  change d * (p : ℝ) < _
  linarith [hgap k]

/-- Source-model sampling bound for spatial eigenvalues. The population
gap is displayed explicitly and still has to be derived from pervasiveness. -/
theorem observed_spatial_bad_spectrum_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (B : Matrix (Fin p) (Fin K) ℝ) (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hp : 0 < p) (hT : 0 < T) (hK : K ≤ p)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hf : ∀ k, Measurable (f k)) (hu : ∀ i, Measurable (u i))
    {C bf rf bu ru c r d : ℝ} (hC : 0 ≤ C) (hB : ∀ i k, |B i k| ≤ C)
    (hbf : 0 < bf) (hrf : 0 < rf) (hbu : 0 < bu) (hru : 0 < ru)
    (hc : 0 < c) (hr : 0 < r) (hd : 0 < d)
    (htf : ∀ k s (x : ℝ), 0 < x → μ {ω | x < |f k (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bf) ^ rf)))
    (htu : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bu) ^ ru)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-c * (n : ℝ) ^ r))
    (hgap : ∀ k : Fin K, 2 * d * (p : ℝ) ≤
      orderedMatrixEigenvalues (processPopulationSecondMoment μ Z (factorObservation B f u))
        (processPopulationSecondMoment_isHermitian μ Z (factorObservation B f u)) (Fin.castLE hK k)) :
    let Y := processWindow (fun i s ω => factorObservation B f u i (Z s ω)) T
    μ.real {ω | ∃ k : Fin K, orderedMatrixEigenvalues (spatialSampleSecondMoment (Y ω))
      (spatialSampleSecondMoment_isHermitian (Y ω)) (Fin.castLE hK k) < d * (p : ℝ)} ≤
      observationSamplingBudget K C
        (productSamplingConstant bf rf bf rf c r) (productSamplingConstant bf rf bu ru c r)
        (productSamplingConstant bu ru bf rf c r) (productSamplingConstant bu ru bu ru c r) /
        ((T : ℝ) * d ^ 2) := by
  let g := factorObservation B f u
  have hg := measurable_factorObservation B f u hf hu
  have htail := observed_second_moment_norm_tail_of_source μ Z B f u hstat hZ hf hu hC hB
    hbf hrf hbu hru hc hr htf htu hmix hp hT hd
  have he ω := sampleProductError_eq_matrix_difference μ Z g hstat hZ hg hT ω
  have hsub := spatial_bad_spectrum_subset
    (processWindow (fun i s ω => g i (Z s ω)) T) (processPopulationSecondMoment μ Z g)
    (processPopulationSecondMoment_isHermitian μ Z g) hK hgap
  apply le_trans (measureReal_mono (μ := μ) hsub)
  dsimp only [g] at he ⊢
  simpa only [he] using htail

end
end PoetFormal
