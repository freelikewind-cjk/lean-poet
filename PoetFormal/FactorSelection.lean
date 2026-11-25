import PoetFormal.FactorPCA
import PoetFormal.FrobeniusEnergy
import Mathlib.Data.Fintype.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The actual POET information-criterion selector

The loss is the squared Frobenius energy of the actual PCA residual divided
by pT. We minimize loss * exp(k*g), which is order-equivalent to (2.14) when
losses are positive. This definition also handles exact zero residuals without
using Lean's totalized log 0 = 0: zero losses win and ties select the smallest k.
No consistency claim or stochastic spectral estimate is assumed here.
-/

open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {p T M K : ℕ}

/-- Smallest minimizer, with a fixed and explicit rule for ties. -/
def leastScoreMin {m : ℕ} (score : Fin (m + 1) → ℝ) : Fin (m + 1) :=
  (Finset.univ.filter fun k => ∀ j, score k ≤ score j).min' (by
    classical
    obtain ⟨k, hk, h⟩ := Finset.univ.exists_min_image score Finset.univ_nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, fun j => h j (Finset.mem_univ j)⟩⟩)

theorem leastScoreMin_le {m : ℕ} (score : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    score (leastScoreMin score) ≤ score j := by
  classical
  have h : leastScoreMin score ∈ Finset.univ.filter (fun k => ∀ i, score k ≤ score i) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2 j

theorem leastScoreMin_le_of_min {m : ℕ} (score : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (hk : ∀ j, score k ≤ score j) : leastScoreMin score ≤ k := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)

theorem leastScoreMin_eq_of_strict {m : ℕ} (score : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (hk : ∀ j, j ≠ k → score k < score j) :
    leastScoreMin score = k := by
  by_contra h
  exact (not_lt_of_ge (leastScoreMin_le score k)) (hk _ h)

def pcaResidualLoss (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) : ℝ :=
  matrixFrobenius (pcaResidual Y hK) ^ 2 / ((p : ℝ) * T)

theorem pcaResidualLoss_nonneg (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    0 ≤ pcaResidualLoss Y hK :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Exact residual loss, expressed through the selected sample eigenvalues. -/
theorem pcaResidualLoss_eq_energy_sub (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) :
    pcaResidualLoss Y hK =
      (matrixFrobenius Y ^ 2 / T - ∑ k, pcaEigenvalues Y hK k) / p := by
  have h := congrArg Matrix.trace (pcaResidual_covariance Y hK hT)
  have he (A : Matrix (Fin p) (Fin T) ℝ) :
      (A * Aᵀ).trace = matrixFrobenius A ^ 2 := by
    rw [Matrix.trace_mul_comm, trace_transpose_mul_eq_energy]
  have hl : (pcaLoadings Y hK * (pcaLoadings Y hK)ᵀ).trace =
      ∑ k, pcaEigenvalues Y hK k := by
    rw [Matrix.trace_mul_comm, pcaLoadings_gram Y hK hT, Matrix.trace_diagonal]
  simp only [Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, he, hl] at h
  rw [pcaResidualLoss, mul_comm (p : ℝ), div_mul_eq_div_div]
  congr 1
  simpa only [div_eq_mul_inv, mul_comm] using h

def pcaSelectionScore (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T)
    (g : ℝ) (k : Fin (M + 1)) : ℝ :=
  pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM) * Real.exp ((k : ℝ) * g)

def pcaSelectedCount (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T)
    (g : ℝ) : Fin (M + 1) := leastScoreMin (pcaSelectionScore Y hM g)

theorem pcaSelectedCount_le (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T)
    (g : ℝ) : (pcaSelectedCount Y hM g : ℕ) ≤ M :=
  Nat.le_of_lt_succ (pcaSelectedCount Y hM g).isLt

theorem pcaSelectionScore_exp_log (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T)
    (g : ℝ) (k : Fin (M + 1))
    (hk : 0 < pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM)) :
    pcaSelectionScore Y hM g k = Real.exp
      (Real.log (pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM)) + (k : ℝ) * g) := by
  rw [Real.exp_add, Real.exp_log hk]
  rfl

/-- On positive losses the actual selected value minimizes precisely (2.14). -/
theorem pcaSelectedCount_log_min (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T)
    (g : ℝ) (hpos : ∀ k : Fin (M + 1),
      0 < pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM))
    (j : Fin (M + 1)) :
    Real.log (pcaResidualLoss Y
      ((pcaSelectedCount_le Y hM g).trans hM)) + (pcaSelectedCount Y hM g : ℝ) * g ≤
    Real.log (pcaResidualLoss Y ((Nat.le_of_lt_succ j.isLt).trans hM)) + (j : ℝ) * g := by
  have h := leastScoreMin_le (pcaSelectionScore Y hM g) j
  change pcaSelectionScore Y hM g (pcaSelectedCount Y hM g) ≤ _ at h
  rw [pcaSelectionScore_exp_log _ _ _ _ (hpos _),
    pcaSelectionScore_exp_log _ _ _ _ (hpos _), Real.exp_le_exp] at h
  exact h

/-- Adding one fitted component removes exactly its sample eigenvalue / p. -/
theorem pcaResidualLoss_step (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K + 1 ≤ T) (hT : 0 < T) :
    pcaResidualLoss Y ((Nat.le_succ K).trans hK) - pcaResidualLoss Y hK =
      timeEigenvalues Y ⟨K, hK⟩ / p := by
  rw [pcaResidualLoss_eq_energy_sub _ _ hT, pcaResidualLoss_eq_energy_sub _ _ hT]
  have hs : (∑ k, pcaEigenvalues Y hK k) =
      (∑ k, pcaEigenvalues Y ((Nat.le_succ K).trans hK) k) +
        timeEigenvalues Y ⟨K, hK⟩ := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hs]
  ring

theorem pcaResidualLoss_step_le (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K + 1 ≤ T) (hT : 0 < T) :
    pcaResidualLoss Y hK ≤ pcaResidualLoss Y ((Nat.le_succ K).trans hK) := by
  have he := pcaEigenvalues_nonneg Y hK hT (Fin.last K)
  have hn : 0 ≤ timeEigenvalues Y ⟨K, hK⟩ / (p : ℝ) :=
    div_nonneg he (Nat.cast_nonneg _)
  have hd := pcaResidualLoss_step Y hK hT
  linarith

/-- A zero residual wins over all positive residuals, even for negative penalties. -/
theorem pcaSelectedCount_zero_loss (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T)
    (g : ℝ) (k : Fin (M + 1))
    (hk : pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM) = 0) :
    pcaResidualLoss Y ((pcaSelectedCount_le Y hM g).trans hM) = 0 := by
  have h := leastScoreMin_le (pcaSelectionScore Y hM g) k
  change pcaResidualLoss Y _ * Real.exp _ ≤ pcaResidualLoss Y _ * Real.exp _ at h
  rw [hk, zero_mul] at h
  have he := Real.exp_pos ((pcaSelectedCount Y hM g : ℝ) * g)
  have hn := pcaResidualLoss_nonneg Y ((pcaSelectedCount_le Y hM g).trans hM)
  change pcaResidualLoss Y ((pcaSelectedCount_le Y hM g).trans hM) *
    Real.exp ((pcaSelectedCount Y hM g : ℝ) * g) ≤ 0 at h
  nlinarith

def poetPenaltyIC1 (p T : ℕ) : ℝ :=
  ((p : ℝ) + T) / ((p : ℝ) * T) * Real.log (((p : ℝ) * T) / ((p : ℝ) + T))

def poetPenaltyIC2 (p T : ℕ) : ℝ :=
  ((p : ℝ) + T) / ((p : ℝ) * T) * Real.log (min p T : ℕ)

end
end PoetFormal
