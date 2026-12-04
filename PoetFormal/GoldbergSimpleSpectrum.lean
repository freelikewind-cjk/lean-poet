import PoetFormal.GoldbergGaussianPolynomial
import PoetFormal.GoldbergRotation
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory Filter Set Polynomial
open scoped Matrix
namespace PoetFormal.Goldberg
noncomputable section

abbrev PanelIndex (p : ℕ) := Fin p × Fin 6
private abbrev R (p : ℕ) := MvPolynomial (PanelIndex p) ℝ
private def universalData (p : ℕ) : Matrix (Fin p) (Fin 6) (R p) := fun i t => MvPolynomial.X (i,t)
private def universalCov (p : ℕ) : Matrix (Fin 6) (Fin 6) (R p) :=
  (MvPolynomial.C ((6:ℝ)⁻¹) : R p) • ((universalData p)ᵀ * universalData p)
private def cert (p : ℕ) : R p := (universalCov p).charpoly.resultant (universalCov p).charpoly.derivative 6 5
private def temporal {p : ℕ} (y : Flat p) := (6:ℝ)⁻¹ • ((toPanel y)ᵀ * toPanel y)

private theorem universal_eval {p : ℕ} (y : Flat p) :
    (universalCov p).map (MvPolynomial.eval y) = temporal y := by
  ext i j
  simp [universalCov,universalData,temporal,toPanel,Matrix.mul_apply,Matrix.map_apply]

private theorem cert_eval {p : ℕ} (y : Flat p) :
    MvPolynomial.eval y (cert p) =
      let f := (temporal y).charpoly
      f.resultant f.derivative := by
  dsimp only
  rw [cert,← resultant_map_map, ← Polynomial.derivative_map, ← Matrix.charpoly_map, universal_eval]
  simp [Polynomial.natDegree_derivative]

private def diagData (p : ℕ) : Flat p := fun j => if j.1.val = j.2.val then (j.2.val+1 : ℝ) else 0
private def diagValue (i : Fin 6) : ℝ := ((i.val+1:ℝ)^2)/6

private theorem diag_cov {p : ℕ} (h6 : 6 ≤ p) : temporal (diagData p) = Matrix.diagonal diagValue := by
  ext i j
  let l := Fin.castLE h6 i
  have hsingle : (∑ r : Fin p, (diagData p (r,i)) * (diagData p (r,j))) =
      diagData p (l,i) * diagData p (l,j) := by
    apply Finset.sum_eq_single l
    · intro r _ hr
      have hr' : r.val ≠ i.val := fun hh => hr (Fin.ext hh)
      simp [diagData,hr']
    · simp
  change (6:ℝ)⁻¹ * (∑ r : Fin p, diagData p (r,i) * diagData p (r,j)) = _
  rw [hsingle]
  by_cases hij : i = j
  · subst j
    simp [l,diagData,diagValue]
    ring
  · have hv : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
    simp [l,diagData,hij,hv]

private theorem diagValue_injective : Function.Injective diagValue := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [diagValue] at *

private theorem cert_witness {p : ℕ} (h6 : 6 ≤ p) : MvPolynomial.eval (diagData p) (cert p) ≠ 0 := by
  rw [cert_eval]
  dsimp only
  rw [diag_cov h6,Matrix.charpoly_diagonal]
  have hsep := Polynomial.separable_prod_X_sub_C_iff.mpr diagValue_injective
  exact fun h => (Polynomial.resultant_eq_zero_iff.mp h).2 (hsep : IsCoprime _ _)

/-- The temporal Gram matrix has six distinct ordered eigenvalues almost surely.
Only its leading positive eigenvalue needs to be simple on the larger asset space. -/
theorem white_top_gap (k : ℕ) (hp : 6 ≤ k+2) :
    ∀ᵐ y ∂white (PanelIndex (k+2)),
      (∀ i, i ≠ 0 → spec y i < spec y 0) ∧ 0 < spec y 1 := by
  filter_upwards [polynomial_ae_nonzero _ _ (cert_witness hp)] with y hy
  rw [cert_eval] at hy
  let A := temporal y
  have hA : A.PosSemidef := scaled_time_gram_posSemidef _ (by norm_num : (0:ℝ) ≤ 6⁻¹)
  let timeSpec := orderedMatrixEigenvalues A hA.isHermitian
  have hs : A.charpoly.Separable :=
    (Polynomial.isUnit_resultant_iff_isCoprime A.charpoly_monic).mp (isUnit_iff_ne_zero.mpr hy)
  have hn := Polynomial.nodup_roots hs
  rw [orderedMatrixEigenvalues_roots _ hA.isHermitian] at hn
  have hinj : Function.Injective timeSpec := List.nodup_ofFn.mp hn
  have hanti : Antitone timeSpec :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues_antitone (by simp)
  have hstrict := hanti.strictAnti_of_injective hinj
  have he (i : Fin 6) : spec y (Fin.castLE hp i) = timeSpec i :=
    scaled_gram_ordered_eigenvalues_eq (toPanel y) (c := (6:ℝ)⁻¹) (by norm_num) hp le_rfl i
  have h0 : spec y 0 = timeSpec 0 := he 0
  have h1 : spec y 1 = timeSpec 1 := he 1
  have ha : Antitone (spec y) :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian (toPanel y))).eigenvalues_antitone (by simp)
  constructor
  · intro i hi
    have hmin : (1:Fin (k+2)) ≤ i := by
      have hn := Fin.pos_iff_ne_zero.mpr hi
      change 1 % (k+2) ≤ i.val
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hn
    apply (ha hmin).trans_lt
    rw [h0,h1]
    exact hstrict (by decide : (0:Fin 6) < 1)
  · rw [h1]
    exact (orderedMatrixEigenvalues_nonneg _ hA 2).trans_lt (hstrict (by decide : (1:Fin 6) < 2))

theorem gap_strict_of_top {k : ℕ} (y : Flat (k+2))
    (h : ∀ i, i ≠ 0 → spec y i < spec y 0) (h1 : 0 < spec y 1) :
    relativeGap (by omega : 0 < k+2) (toPanel y) ∈ Ioo (0:ℝ) 1 := by
  classical
  let ev := spec y
  let A := spatialSampleSecondMoment (toPanel y)
  have hp : A.PosSemidef := by
    apply Matrix.PosSemidef.smul (a := (6:ℝ)⁻¹) _ (by norm_num)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (toPanel y)
  have hn (i : Fin (k+2)) : 0 ≤ ev i := orderedMatrixEigenvalues_nonneg _ hp i
  have h0 : 0 < ev 0 := h1.trans (h 1 (by simp))
  let tail := Finset.univ.filter fun i : Fin (k+2) => i ≠ 0 ∧ ev i ≠ 0
  have hm : (1:Fin (k+2)) ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,h1.ne'⟩
  have hc : (0:ℝ) < tail.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,hm⟩
  have hsum : 0 < ∑ i ∈ tail, ev i := Finset.sum_pos' (fun i _ => hn i) ⟨1,hm,h1⟩
  have hl : (∑ i ∈ tail, ev i) < ∑ _ ∈ tail, ev 0 := by
    apply Finset.sum_lt_sum_of_nonempty ⟨_,hm⟩
    intro i hi
    exact h i (Finset.mem_filter.mp hi).2.1
  have havg : (∑ i ∈ tail, ev i) / tail.card < ev 0 := by
    apply (div_lt_iff₀ hc).mpr
    simpa [mul_comm] using hl
  change 0 < (ev 0 - (∑ i ∈ tail, ev i)/tail.card) / ev 0 ∧ _ < 1
  exact ⟨div_pos (sub_pos.mpr havg) h0, (div_lt_one h0).mpr (sub_lt_self _ (div_pos hsum hc))⟩

end
end PoetFormal.Goldberg
