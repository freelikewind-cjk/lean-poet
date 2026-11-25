import PoetFormal.FactorSelection
import PoetFormal.FactorRecoveryRates

/-! # Actual random-dimensional PCA estimates and their recovery errors

The estimates have precisely the number of columns chosen by the criterion.
A rectangular alignment makes errors meaningful even when this count is wrong.
No error is replaced by zero on the selection-failure event.
-/
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {p T K J M : ℕ}

def selectedPcaFactors (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (g : ℝ) :
    Matrix (Fin T) (Fin (pcaSelectedCount Y hM g : ℕ)) ℝ :=
  pcaFactors Y ((pcaSelectedCount_le Y hM g).trans hM)

def selectedPcaLoadings (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (g : ℝ) :
    Matrix (Fin p) (Fin (pcaSelectedCount Y hM g : ℕ)) ℝ :=
  pcaLoadings Y ((pcaSelectedCount_le Y hM g).trans hM)

def selectedPcaResidual (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (g : ℝ) :
    Matrix (Fin p) (Fin T) ℝ := Y - selectedPcaLoadings Y hM g * (selectedPcaFactors Y hM g)ᵀ

theorem selectedPcaResidual_eq (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (g : ℝ) :
    selectedPcaResidual Y hM g = pcaResidual Y ((pcaSelectedCount_le Y hM g).trans hM) := rfl

theorem selectedPcaResidual_eq_of_count (Y : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hK : K ≤ T) (hc : (pcaSelectedCount Y hM g : ℕ) = K) :
    selectedPcaResidual Y hM g = pcaResidual Y hK := by
  have he (j : ℕ) (hj : j ≤ T) (h : j = K) : pcaResidual Y hj = pcaResidual Y hK := by
    subst j
    rfl
  exact he _ _ hc

/-- H transpose with K true coordinates and J actually estimated coordinates. -/
def pcaRectangularAlignment (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hJ : J ≤ T) :
    Matrix (Fin K) (Fin J) ℝ :=
  (T : ℝ)⁻¹ • (Bᵀ * B * Fᵀ * pcaFactors (B * Fᵀ + U) hJ *
    Matrix.diagonal (fun j => (pcaEigenvalues (B * Fᵀ + U) hJ j)⁻¹))

theorem pcaRectangularAlignment_true_count (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    pcaRectangularAlignment B F U hK = pcaAlignmentTranspose B F U hK := rfl

def pcaFactorMaxErrorAt (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hJ : J ≤ T) (hT : 0 < T) : ℝ :=
  Finset.univ.sup' (observation_times_nonempty hT) (fun t =>
    ‖WithLp.toLp 2 ((pcaFactors (B * Fᵀ + U) hJ - F * pcaRectangularAlignment B F U hJ) t)‖)

def pcaLoadingMaxErrorAt (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hJ : J ≤ T) (hp : 0 < p) : ℝ :=
  Finset.univ.sup' (observation_times_nonempty hp) (fun i =>
    ‖WithLp.toLp 2 ((pcaLoadings (B * Fᵀ + U) hJ - B * pcaRectangularAlignment B F U hJ) i)‖)

def selectedFactorMaxError (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hT : 0 < T) : ℝ :=
  pcaFactorMaxErrorAt B F U ((pcaSelectedCount_le (B * Fᵀ + U) hM g).trans hM) hT

def selectedLoadingMaxError (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hp : 0 < p) : ℝ :=
  pcaLoadingMaxErrorAt B F U ((pcaSelectedCount_le (B * Fᵀ + U) hM g).trans hM) hp

theorem selectedFactorMaxError_nonneg (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hT : 0 < T) : 0 ≤ selectedFactorMaxError B F U hM g hT := by
  unfold selectedFactorMaxError pcaFactorMaxErrorAt
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨0,hT⟩ : Fin T)))
  exact norm_nonneg _

theorem selectedLoadingMaxError_nonneg (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hp : 0 < p) : 0 ≤ selectedLoadingMaxError B F U hM g hp := by
  unfold selectedLoadingMaxError pcaLoadingMaxErrorAt
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨0,hp⟩ : Fin p)))
  exact norm_nonneg _

theorem selectedFactorMaxError_eq_of_count (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hK : K ≤ T) (hT : 0 < T)
    (hc : (pcaSelectedCount (B * Fᵀ + U) hM g : ℕ) = K) :
    selectedFactorMaxError B F U hM g hT = pcaFactorMaxError B F U hK hT := by
  have he (j : ℕ) (hj : j ≤ T) (h : j = K) :
      pcaFactorMaxErrorAt B F U hj hT = pcaFactorMaxError B F U hK hT := by
    subst j
    rfl
  exact he _ _ hc

theorem selectedLoadingMaxError_eq_of_count (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hM : M ≤ T) (g : ℝ) (hK : K ≤ T) (hp : 0 < p)
    (hc : (pcaSelectedCount (B * Fᵀ + U) hM g : ℕ) = K) :
    selectedLoadingMaxError B F U hM g hp =
      Finset.univ.sup' (observation_times_nonempty hp) (fun i =>
        ‖WithLp.toLp 2 ((pcaLoadings (B * Fᵀ + U) hK - B * pcaAlignmentTranspose B F U hK) i)‖) := by
  have he (j : ℕ) (hj : j ≤ T) (h : j = K) :
      pcaLoadingMaxErrorAt B F U hj hp = pcaLoadingMaxErrorAt B F U hK hp := by
    subst j
    rfl
  exact he _ _ hc

end
end PoetFormal
