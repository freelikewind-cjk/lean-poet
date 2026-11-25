import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import PoetFormal.CanonicalEigenbasis

/-!
# Data-derived principal components for POET

Y has variables in rows and observation times in columns. The time Gram matrix
is YᵀY/T. Its eigenvalues are sorted decreasingly BEFORE selecting K directions.
The eigenbasis uses explicit spectral projections and ordered Gram--Schmidt.
Repeated eigenvalues are allowed. Its data measurability is proved in
`PCAMeasurable`, after the continuity of the sorted eigenvalues.
-/

open scoped BigOperators Matrix

namespace PoetFormal

noncomputable section

variable {p T K : ℕ}

def timeGram (Y : Matrix (Fin p) (Fin T) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (T : ℝ)⁻¹ • (Yᵀ * Y)

theorem timeGram_isHermitian (Y : Matrix (Fin p) (Fin T) ℝ) :
    (timeGram Y).IsHermitian := by
  apply Matrix.IsHermitian.smul
  · simpa using Matrix.isHermitian_conjTranspose_mul_self Y
  · exact isSelfAdjoint_iff.mpr rfl

theorem timeGramSymmetric (Y : Matrix (Fin p) (Fin T) ℝ) :
    (Matrix.toEuclideanLin (timeGram Y)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (timeGram_isHermitian Y)

def timeEigenbasis (Y : Matrix (Fin p) (Fin T) ℝ) :
    OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)) :=
  canonicalEigenbasis (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram Y))
    (timeGramSymmetric Y) (by simp) (EuclideanSpace.basisFun (Fin T) ℝ)

def timeEigenvalues (Y : Matrix (Fin p) (Fin T) ℝ) : Fin T → ℝ :=
  (timeGramSymmetric Y).eigenvalues (by simp)

theorem timeEigenvalues_antitone (Y : Matrix (Fin p) (Fin T) ℝ) :
    Antitone (timeEigenvalues Y) :=
  (timeGramSymmetric Y).eigenvalues_antitone _

/-- The estimator selects the K largest eigenvalues, not an arbitrary subspace. -/
def pcaFactors (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    Matrix (Fin T) (Fin K) ℝ :=
  fun t k => Real.sqrt T * timeEigenbasis Y (Fin.castLE hK k) t

def pcaEigenvalues (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) : Fin K → ℝ :=
  fun k => timeEigenvalues Y (Fin.castLE hK k)

def pcaLoadings (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    Matrix (Fin p) (Fin K) ℝ := (T : ℝ)⁻¹ • (Y * pcaFactors Y hK)

def pcaResidual (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    Matrix (Fin p) (Fin T) ℝ := Y - pcaLoadings Y hK * (pcaFactors Y hK)ᵀ

theorem pcaFactors_gram (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    (pcaFactors Y hK)ᵀ * pcaFactors Y hK = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  ext i j
  have hb := (timeEigenbasis Y).inner_eq_ite (Fin.castLE hK i) (Fin.castLE hK j)
  have hs : (Real.sqrt (T : ℝ)) ^ 2 = T := Real.sq_sqrt (Nat.cast_nonneg T)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hb
  simp_rw [mul_comm] at hb
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pcaFactors, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  calc
    _ = (Real.sqrt (T : ℝ)) ^ 2 * ∑ t, timeEigenbasis Y (Fin.castLE hK i) t *
        timeEigenbasis Y (Fin.castLE hK j) t := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    _ = _ := by rw [hs, hb]; simp

theorem pcaFactors_normalized (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (hT : 0 < T) :
    (T : ℝ)⁻¹ • ((pcaFactors Y hK)ᵀ * pcaFactors Y hK) = 1 := by
  rw [pcaFactors_gram, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hT.ne')]
  exact one_smul _ _

theorem pcaFactors_eigen_equation (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    timeGram Y * pcaFactors Y hK =
      pcaFactors Y hK * Matrix.diagonal (pcaEigenvalues Y hK) := by
  ext t k
  have he := canonicalEigenbasis_eigen (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram Y))
    (timeGramSymmetric Y) (by simp) (EuclideanSpace.basisFun (Fin T) ℝ) (Fin.castLE hK k)
  have het := congrArg (fun v : EuclideanSpace ℝ (Fin T) => v t) he
  change (∑ s, timeGram Y t s * timeEigenbasis Y (Fin.castLE hK k) s) =
    timeEigenvalues Y (Fin.castLE hK k) * timeEigenbasis Y (Fin.castLE hK k) t at het
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, pcaFactors, pcaEigenvalues]
  calc
    _ = Real.sqrt T * (∑ s, timeGram Y t s * timeEigenbasis Y (Fin.castLE hK k) s) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    _ = _ := by rw [het]; ring

/-- Normal equations for the actual PCA residual. -/
theorem pcaResidual_normal_equation (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (hT : 0 < T) : pcaResidual Y hK * pcaFactors Y hK = 0 := by
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [pcaResidual, Matrix.sub_mul, Matrix.mul_assoc, pcaFactors_gram,
    Matrix.mul_smul, Matrix.mul_one, pcaLoadings, smul_smul]
  rw [mul_inv_cancel₀ ht, one_smul, sub_self]

/-- Matrix form of Appendix (C.4). The alignment H is NOT assumed orthogonal. -/
theorem loading_error_decomposition
    (B : Matrix (Fin p) (Fin K) ℝ) (F Fhat : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (R : Matrix (Fin K) (Fin K) ℝ) (c : ℝ) :
    c • ((B * Fᵀ + U) * Fhat) - B * R =
      c • (U * F * R) + c • ((B * Fᵀ + U) * (Fhat - F * R)) +
        B * (c • (Fᵀ * F) - 1) * R := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub, smul_add]
  abel

/-- The algebraic recovery identity behind (C.2), with R = Hᵀ.
The eigen-equation is proved for the concrete estimator above; the inverse
condition will follow on the sample eigenvalue good event, not be assumed as
a statistical recovery bound. -/
theorem factor_error_decomposition
    (B : Matrix (Fin p) (Fin K) ℝ) (F Fhat : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (V W : Matrix (Fin K) (Fin K) ℝ) (c : ℝ)
    (heigen : (c • ((B * Fᵀ + U)ᵀ * (B * Fᵀ + U))) * Fhat = Fhat * V)
    (hinv : V * W = 1) :
    Fhat - F * (c • (Bᵀ * B * Fᵀ * Fhat * W)) =
      c • (Uᵀ * U * Fhat * W) + c • (F * Bᵀ * U * Fhat * W) +
        c • (Uᵀ * B * Fᵀ * Fhat * W) := by
  have hrec : Fhat = (c • ((B * Fᵀ + U)ᵀ * (B * Fᵀ + U))) * Fhat * W := by
    rw [heigen, Matrix.mul_assoc, hinv, Matrix.mul_one]
  conv_lhs => lhs; rw [hrec]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul, smul_add]
  abel

/-- Alignment Hᵀ from the paper, using the actual sample eigenvalues. This is
defined even at zero eigenvalues; recovery below requires them to be nonzero. -/
def pcaAlignmentTranspose (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    Matrix (Fin K) (Fin K) ℝ :=
  (T : ℝ)⁻¹ • (Bᵀ * B * Fᵀ * pcaFactors (B * Fᵀ + U) hK *
    Matrix.diagonal (fun k => (pcaEigenvalues (B * Fᵀ + U) hK k)⁻¹))

theorem pca_factor_error_decomposition
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (heig_ne : ∀ k, pcaEigenvalues (B * Fᵀ + U) hK k ≠ 0) :
    let Fhat := pcaFactors (B * Fᵀ + U) hK
    let W := Matrix.diagonal (fun k => (pcaEigenvalues (B * Fᵀ + U) hK k)⁻¹)
    Fhat - F * pcaAlignmentTranspose B F U hK =
      (T : ℝ)⁻¹ • (Uᵀ * U * Fhat * W) +
      (T : ℝ)⁻¹ • (F * Bᵀ * U * Fhat * W) +
      (T : ℝ)⁻¹ • (Uᵀ * B * Fᵀ * Fhat * W) := by
  apply factor_error_decomposition B F _ U
    (Matrix.diagonal (pcaEigenvalues (B * Fᵀ + U) hK)) _ (T : ℝ)⁻¹
  · exact pcaFactors_eigen_equation _ hK
  · rw [Matrix.diagonal_mul_diagonal]
    simp [heig_ne]

theorem pca_loading_error_decomposition
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    let R := pcaAlignmentTranspose B F U hK
    pcaLoadings (B * Fᵀ + U) hK - B * R =
      (T : ℝ)⁻¹ • (U * F * R) +
      (T : ℝ)⁻¹ • ((B * Fᵀ + U) * (pcaFactors (B * Fᵀ + U) hK - F * R)) +
      B * ((T : ℝ)⁻¹ • (Fᵀ * F) - 1) * R :=
  loading_error_decomposition B F _ U _ _

/-- Residual covariance equals sample second moment minus the fitted low-rank
part. This generic identity is instantiated with data-derived PCA below. -/
theorem residual_gram_identity
    (Y : Matrix (Fin p) (Fin T) ℝ) (Q : Matrix (Fin T) (Fin K) ℝ) (c : ℝ)
    (hQ : c • (Qᵀ * Q) = 1) :
    let L := c • (Y * Q)
    c • ((Y - L * Qᵀ) * (Y - L * Qᵀ)ᵀ) = c • (Y * Yᵀ) - L * Lᵀ := by
  dsimp only
  let L := c • (Y * Q)
  change c • ((Y - L * Qᵀ) * (Y - L * Qᵀ)ᵀ) = c • (Y * Yᵀ) - L * Lᵀ
  have h1 : c • (Y * (L * Qᵀ)ᵀ) = L * Lᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      ← Matrix.smul_mul]
  have h2 : c • ((L * Qᵀ) * Yᵀ) = L * Lᵀ := by
    have ht := congrArg Matrix.transpose h1
    simpa only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose] using ht
  have h3 : c • ((L * Qᵀ) * (L * Qᵀ)ᵀ) = L * Lᵀ := by
    calc
      _ = L * (c • (Qᵀ * Q)) * Lᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hQ, Matrix.mul_one]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    smul_sub, smul_sub, smul_sub, h1, h2, h3]
  abel

theorem pcaResidual_covariance (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (hT : 0 < T) :
    (T : ℝ)⁻¹ • (pcaResidual Y hK * (pcaResidual Y hK)ᵀ) =
      (T : ℝ)⁻¹ • (Y * Yᵀ) - pcaLoadings Y hK * (pcaLoadings Y hK)ᵀ :=
  residual_gram_identity Y (pcaFactors Y hK) _ (pcaFactors_normalized Y hK hT)

/-- Estimated loadings have the correct diagonal Gram matrix. -/
theorem pcaLoadings_gram (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (hT : 0 < T) :
    (pcaLoadings Y hK)ᵀ * pcaLoadings Y hK =
      Matrix.diagonal (pcaEigenvalues Y hK) := by
  let Q := pcaFactors Y hK
  let V := Matrix.diagonal (pcaEigenvalues Y hK)
  calc
    _ = (T : ℝ)⁻¹ • (Qᵀ * (timeGram Y * Q)) := by
      simp only [pcaLoadings, Q, timeGram, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = (T : ℝ)⁻¹ • (Qᵀ * (Q * V)) := by rw [pcaFactors_eigen_equation]
    _ = ((T : ℝ)⁻¹ • (Qᵀ * Q)) * V := by rw [Matrix.smul_mul, Matrix.mul_assoc]
    _ = V := by rw [pcaFactors_normalized Y hK hT, Matrix.one_mul]

/-- The fitted loading columns are sample-covariance eigendirections. -/
theorem pcaLoadings_eigen_equation (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    ((T : ℝ)⁻¹ • (Y * Yᵀ)) * pcaLoadings Y hK =
      pcaLoadings Y hK * Matrix.diagonal (pcaEigenvalues Y hK) := by
  calc
    _ = (T : ℝ)⁻¹ • (Y * (timeGram Y * pcaFactors Y hK)) := by
      simp only [pcaLoadings, timeGram, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc]
    _ = _ := by rw [pcaFactors_eigen_equation];
                simp only [pcaLoadings, Matrix.smul_mul, Matrix.mul_assoc]

theorem pcaEigenvalues_nonneg (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (hT : 0 < T) (k : Fin K) : 0 ≤ pcaEigenvalues Y hK k := by
  have h := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ => M k k)
    (pcaLoadings_gram Y hK hT)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h
  rw [← h]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

end

end PoetFormal
