import PoetFormal.Threshold
import PoetFormal.FrobeniusOperator
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! The exact rank-one specialization of the SOFAR objective (3.12).
The score has squared norm T. The loading Gram matrix is 1 by 1, so
its diagonal constraint imposes no additional restriction. -/

open scoped BigOperators Matrix

namespace PoetFormal.DCC

noncomputable section

private def scalarSoftLoss (z l u : ℝ) : ℝ := (z-u)^2/2+l*|u|

private theorem scalarSoftLoss_gap (z l u : ℝ) (hl : 0 ≤ l) :
    scalarSoftLoss z l (softThreshold l z)+(u-softThreshold l z)^2/2 ≤ scalarSoftLoss z l u := by
  unfold scalarSoftLoss softThreshold
  split_ifs with hneg hpos
  · rw [abs_of_neg (by linarith : z+l < 0)]
    have h := mul_le_mul_of_nonneg_left (neg_le_abs u) hl
    nlinarith only [h]
  · rw [abs_of_pos (by linarith : 0 < z-l)]
    have h := mul_le_mul_of_nonneg_left (le_abs_self u) hl
    nlinarith only [h]
  · have hz : |z| ≤ l := abs_le.mpr ⟨le_of_not_gt hneg,le_of_not_gt hpos⟩
    have h : z*u ≤ l*|u| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))
    simp only [sub_zero,abs_zero,mul_zero,add_zero]
    nlinarith only [h]

variable {T N : ℕ}

def rankOneScoreNormalized (f : Fin T → ℝ) : Prop :=
  (∑ t, (f t)^2) = (T : ℝ)

theorem rankOneScoreNormalized_iff_paper (hT : 0 < T) (f : Fin T → ℝ) :
    let F : Matrix (Fin T) (Fin 1) ℝ := Matrix.of (fun t _ => f t)
    rankOneScoreNormalized f ↔ (T : ℝ)⁻¹ • (Fᵀ*F) = 1 := by
  let F : Matrix (Fin T) (Fin 1) ℝ := Matrix.of (fun t _ => f t)
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hEntry (i j : Fin 1) : ((T : ℝ)⁻¹ • (Fᵀ*F)) i j =
      (T : ℝ)⁻¹*(∑ t, (f t)^2) := by
    simp [Matrix.smul_apply,Matrix.mul_apply,F,pow_two]
  change rankOneScoreNormalized f ↔ (T : ℝ)⁻¹ • (Fᵀ*F) = 1
  constructor
  · intro hf
    ext i j
    fin_cases i
    fin_cases j
    rw [hEntry,show (∑ t, (f t)^2) = (T : ℝ) from hf,inv_mul_cancel₀ hTr]
    simp
  · intro hf
    have h := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ => X 0 0) hf
    change ((T : ℝ)⁻¹ • (Fᵀ*F)) 0 0 = 1 at h
    rw [hEntry] at h
    unfold rankOneScoreNormalized
    calc
      _ = (T : ℝ)*((T : ℝ)⁻¹*(∑ t, (f t)^2)) := by
        rw [← mul_assoc,mul_inv_cancel₀ hTr,one_mul]
      _ = _ := by rw [h,mul_one]

theorem rankOneLoadingGram_isDiag (B : Matrix (Fin N) (Fin 1) ℝ) : (Bᵀ*B).IsDiag :=
  Matrix.isDiag_of_subsingleton _

def rankOneSofarLoss (U : Matrix (Fin T) (Fin N) ℝ) (η : ℝ)
    (b : Fin N → ℝ) (f : Fin T → ℝ) : ℝ :=
  ∑ i, ((∑ t, (U t i-f t*b i)^2/2)+η*|b i|)

theorem rankOneSofarLoss_eq_paper (U : Matrix (Fin T) (Fin N) ℝ) (η : ℝ)
    (b : Fin N → ℝ) (f : Fin T → ℝ) :
    rankOneSofarLoss U η b f =
      (matrixFrobenius (U-Matrix.vecMulVec f b))^2/2+η*∑ i, |b i| := by
  rw [matrixFrobenius_sq]
  unfold rankOneSofarLoss matrixEntrySquareSum
  simp only [Matrix.sub_apply,Matrix.vecMulVec_apply,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_div]
  rw [Finset.sum_comm]

def IsRankOneSofarMin (U : Matrix (Fin T) (Fin N) ℝ) (η : ℝ)
    (b : Fin N → ℝ) (f : Fin T → ℝ) : Prop :=
  rankOneScoreNormalized f ∧ ∀ b' f', rankOneScoreNormalized f' →
    rankOneSofarLoss U η b f ≤ rankOneSofarLoss U η b' f'

def rankOneSofarCross (U : Matrix (Fin T) (Fin N) ℝ) (f : Fin T → ℝ) (i : Fin N) : ℝ :=
  ∑ t, f t*U t i

def rankOneSofarLoading (U : Matrix (Fin T) (Fin N) ℝ) (η : ℝ)
    (f : Fin T → ℝ) (i : Fin N) : ℝ :=
  softThreshold (η/(T : ℝ)) (rankOneSofarCross U f i/(T : ℝ))

private theorem rankOneRowLoss_expand (U : Matrix (Fin T) (Fin N) ℝ) (η : ℝ)
    (f : Fin T → ℝ) (hf : rankOneScoreNormalized f) (i : Fin N) (b : ℝ) :
    (∑ t, (U t i-f t*b)^2/2)+η*|b| =
      (∑ t, (U t i)^2/2)-b*rankOneSofarCross U f i+(T : ℝ)*b^2/2+η*|b| := by
  have h := hf
  unfold rankOneScoreNormalized at h
  simp_rw [show ∀ t : Fin T, (U t i-f t*b)^2/2 =
    (U t i)^2/2-b*(f t*U t i)+(b^2/2)*(f t)^2 from fun t => by ring]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,h]
  unfold rankOneSofarCross
  ring

private theorem rankOneRowLoss_eq_scalar (hT : 0 < T)
    (U : Matrix (Fin T) (Fin N) ℝ) (η : ℝ) (f : Fin T → ℝ)
    (hf : rankOneScoreNormalized f) (i : Fin N) (b : ℝ) :
    (∑ t, (U t i-f t*b)^2/2)+η*|b| =
      (∑ t, (U t i)^2/2) - (T : ℝ)*(rankOneSofarCross U f i/(T : ℝ))^2/2 +
        (T : ℝ)*scalarSoftLoss (rankOneSofarCross U f i/(T : ℝ)) (η/(T : ℝ)) b := by
  rw [rankOneRowLoss_expand U η f hf i b]
  unfold scalarSoftLoss
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp [hTr]
  ring

/-- At fixed normalized scores the rowwise soft threshold has a quadratic
objective gap. This comparison uses the full SOFAR objective. -/
theorem rankOneSofar_loading_gap (hT : 0 < T) (U : Matrix (Fin T) (Fin N) ℝ)
    {η : ℝ} (hη : 0 ≤ η) (b : Fin N → ℝ) (f : Fin T → ℝ)
    (hf : rankOneScoreNormalized f) :
    rankOneSofarLoss U η (rankOneSofarLoading U η f) f +
        (T : ℝ)/2 * ∑ i, (b i-rankOneSofarLoading U η f i)^2 ≤
      rankOneSofarLoss U η b f := by
  unfold rankOneSofarLoss
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [rankOneRowLoss_eq_scalar hT U η f hf i,rankOneRowLoss_eq_scalar hT U η f hf i]
  have h := mul_le_mul_of_nonneg_left
    (scalarSoftLoss_gap (rankOneSofarCross U f i/(T : ℝ)) (η/(T : ℝ)) (b i)
      (div_nonneg hη (Nat.cast_nonneg T))) (Nat.cast_nonneg (α := ℝ) T)
  change (T : ℝ)*(scalarSoftLoss (rankOneSofarCross U f i/(T : ℝ)) (η/(T : ℝ))
      (rankOneSofarLoading U η f i)+(b i-rankOneSofarLoading U η f i)^2/2) ≤ _ at h
  linarith only [h]

/-- Every global minimizer of (3.12) at rank one has precisely these
soft-thresholded loadings, including at threshold ties. -/
theorem rankOneSofarMin_loading_eq (hT : 0 < T) {U : Matrix (Fin T) (Fin N) ℝ}
    {η : ℝ} (hη : 0 ≤ η) {b : Fin N → ℝ} {f : Fin T → ℝ}
    (hMin : IsRankOneSofarMin U η b f) :
    b = rankOneSofarLoading U η f := by
  have hGap := rankOneSofar_loading_gap hT U hη b f hMin.1
  have hOpt := hMin.2 (rankOneSofarLoading U η f) f hMin.1
  have hSum : (∑ i, (b i-rankOneSofarLoading U η f i)^2) ≤ 0 := by
    have hP : 0 < (T : ℝ)/2 := div_pos (by exact_mod_cast hT) (by norm_num)
    apply nonpos_of_mul_nonpos_right _ hP
    linarith only [hGap,hOpt]
  funext i
  have hi := Finset.single_le_sum (s := (Finset.univ : Finset (Fin N)))
    (f := fun j => (b j-rankOneSofarLoading U η f j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hZero := le_antisymm (hi.trans hSum) (sq_nonneg (b i-rankOneSofarLoading U η f i))
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hZero)

/-- A sufficiently small residual column is excluded for every feasible
score, hence also for any joint global minimizer. -/
theorem rankOneSofarMin_loading_eq_zero_of_energy (hT : 0 < T)
    {U : Matrix (Fin T) (Fin N) ℝ} {η : ℝ} (hη : 0 ≤ η)
    {b : Fin N → ℝ} {f : Fin T → ℝ} (hMin : IsRankOneSofarMin U η b f)
    (i : Fin N) (hEnergy : (T : ℝ)*∑ t, (U t i)^2 ≤ η^2) :
    b i = 0 := by
  have hf := hMin.1
  unfold rankOneScoreNormalized at hf
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun t => U t i)
  change (rankOneSofarCross U f i)^2 ≤ _ at h
  rw [hf] at h
  have hCross : |rankOneSofarCross U f i| ≤ η := by
    apply (sq_le_sq₀ (abs_nonneg _) hη).mp
    rw [sq_abs]
    exact h.trans hEnergy
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [rankOneSofarMin_loading_eq hT hη hMin]
  unfold rankOneSofarLoading
  apply softThreshold_rule.zero_of_le (div_nonneg hη hTp.le)
  rw [abs_div,abs_of_pos hTp]
  exact div_le_div_of_nonneg_right hCross hTp.le

private theorem softThreshold_eq_max_sub_max {l : ℝ} (hl : 0 ≤ l) (z : ℝ) :
    softThreshold l z = max (z-l) 0-max (-z-l) 0 := by
  unfold softThreshold
  split_ifs with hneg hpos
  · rw [max_eq_right (by linarith : z-l ≤ 0),max_eq_left (by linarith : 0 ≤ -z-l)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ z-l),max_eq_right (by linarith : -z-l ≤ 0),sub_zero]
  · rw [max_eq_right (by linarith [le_of_not_gt hpos] : z-l ≤ 0),
      max_eq_right (by linarith [le_of_not_gt hneg] : -z-l ≤ 0),sub_zero]

private theorem rankOneSofarLoading_continuous (U : Matrix (Fin T) (Fin N) ℝ)
    {η : ℝ} (hη : 0 ≤ η) (i : Fin N) :
    Continuous (fun f : Fin T → ℝ => rankOneSofarLoading U η f i) := by
  let z (f : Fin T → ℝ) := rankOneSofarCross U f i/(T : ℝ)
  let l := η/(T : ℝ)
  have hz : Continuous z := (continuous_finsetSum _ fun t _ =>
    (continuous_apply t).mul continuous_const).div_const _
  have hl : 0 ≤ l := div_nonneg hη (Nat.cast_nonneg _)
  change Continuous (fun f => softThreshold l (z f))
  simp_rw [softThreshold_eq_max_sub_max hl]
  exact (((hz.sub continuous_const).max continuous_const).sub
    ((hz.neg.sub continuous_const).max continuous_const))

private theorem rankOneNormalizedScore_compact (T : ℕ) :
    IsCompact {f : Fin T → ℝ | rankOneScoreNormalized f} := by
  have hsum : Continuous (fun f : Fin T → ℝ => ∑ j, (f j)^2) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  have hClosed : IsClosed {f : Fin T → ℝ | rankOneScoreNormalized f} :=
    isClosed_eq hsum continuous_const
  let a := Real.sqrt (T : ℝ)
  have hSub : {f : Fin T → ℝ | rankOneScoreNormalized f} ⊆ Set.Icc (fun _ => -a) (fun _ => a) := by
    intro f hf
    have hn : (∑ j, (f j)^2) = T := hf
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hi (j : Fin T) : |f j| ≤ a := by
      apply (sq_le_sq₀ (abs_nonneg (f j)) ha).mp
      rw [sq_abs,show a^2 = (T : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _),← hn]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (f i)) (Finset.mem_univ j)
    exact ⟨fun j => (abs_le.mp (hi j)).1,fun j => (abs_le.mp (hi j)).2⟩
  exact isCompact_Icc.of_isClosed_subset hClosed hSub

/-- The joint rank-one optimization has a global solution. Profiling over
the score alone is legitimate because the loading step has a unique optimum. -/
theorem rankOneSofar_exists_min (hT : 0 < T)
    (U : Matrix (Fin T) (Fin N) ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ b f, IsRankOneSofarMin U η b f := by
  let S := {f : Fin T → ℝ | rankOneScoreNormalized f}
  have hS : S.Nonempty := ⟨fun _ => 1,by simp [S,rankOneScoreNormalized]⟩
  have hCont : Continuous (fun f => rankOneSofarLoss U η (rankOneSofarLoading U η f) f) := by
    unfold rankOneSofarLoss
    apply continuous_finsetSum _
    intro i _
    have h := rankOneSofarLoading_continuous U hη i
    refine (continuous_finsetSum _ (fun t _ => ?_)).add (continuous_const.mul h.abs)
    exact (((continuous_const.sub ((continuous_apply t).mul h)).pow 2).div_const 2)
  obtain ⟨f,hf,hMin⟩ := (rankOneNormalizedScore_compact T).exists_isMinOn hS hCont.continuousOn
  refine ⟨rankOneSofarLoading U η f,f,hf,fun b g hg => (hMin hg).trans ?_⟩
  have hGap := rankOneSofar_loading_gap hT U hη b g hg
  have hN : 0 ≤ (T : ℝ)/2*∑ i, (b i-rankOneSofarLoading U η g i)^2 := by positivity
  linarith only [hGap,hN]

private theorem softThreshold_ne_zero_of_lt {l z : ℝ} (h : l < |z|) :
    softThreshold l z ≠ 0 := by
  unfold softThreshold
  split_ifs with hneg hpos
  · linarith
  · linarith
  · have hle : |z| ≤ l := abs_le.mpr ⟨le_of_not_gt hneg,le_of_not_gt hpos⟩
    exact False.elim ((not_le_of_gt h) hle)

/-- An above-threshold column prevents every joint minimizer from
discarding the factor altogether. -/
theorem rankOneSofarMin_loadings_ne_zero_of_witness (hT : 0 < T)
    {U : Matrix (Fin T) (Fin N) ℝ} {η : ℝ} (hη : 0 ≤ η)
    {b : Fin N → ℝ} {f : Fin T → ℝ} (hMin : IsRankOneSofarMin U η b f)
    (g : Fin T → ℝ) (hg : rankOneScoreNormalized g) (i : Fin N)
    (hCross : η < |rankOneSofarCross U g i|) : b ≠ 0 := by
  intro hb
  let c := rankOneSofarLoading U η g
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  have hc : c i ≠ 0 := by
    apply softThreshold_ne_zero_of_lt
    rw [abs_div,abs_of_pos hTp]
    exact div_lt_div_of_pos_right hCross hTp
  have hci : 0 < ((0 : Fin N → ℝ) i-c i)^2 := sq_pos_of_ne_zero (by simp [hc])
  have hSum : 0 < ∑ j, ((0 : Fin N → ℝ) j-c j)^2 := hci.trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ((0 : Fin N → ℝ) j-c j)) (Finset.mem_univ i))
  have hGap := rankOneSofar_loading_gap hT U hη (0 : Fin N → ℝ) g hg
  have hOpt := hMin.2 c g hg
  rw [hb] at hOpt
  have hEq : rankOneSofarLoss U η 0 g = rankOneSofarLoss U η 0 f := by simp [rankOneSofarLoss]
  rw [hEq] at hGap
  have hPos := mul_pos (div_pos hTp (by norm_num : (0 : ℝ) < 2)) hSum
  change 0 < (T : ℝ)/2*∑ j, ((0 : Fin N → ℝ) j-rankOneSofarLoading U η g j)^2 at hPos
  linarith only [hGap,hOpt,hPos]

/-- Columns on the two sides of the energy threshold can coexist in the
same global optimization. An above-threshold column is a witness that
the optimizer retains a nonzero rank-one signal somewhere. -/
theorem rankOneSofarMin_loadings_ne_zero_of_energy (hT : 0 < T)
    {U : Matrix (Fin T) (Fin N) ℝ} {η : ℝ} (hη : 0 ≤ η)
    {b : Fin N → ℝ} {f : Fin T → ℝ} (hMin : IsRankOneSofarMin U η b f)
    (i : Fin N) (hEnergy : η^2 < (T : ℝ)*(∑ t, (U t i)^2)) :
    b ≠ 0 := by
  let A := ∑ t : Fin T, (U t i)^2
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  have hA : 0 < A := pos_of_mul_pos_right ((sq_nonneg η).trans_lt hEnergy) hTp.le
  let c := Real.sqrt ((T : ℝ)/A)
  have hc : c^2 = (T : ℝ)/A := Real.sq_sqrt (div_nonneg hTp.le hA.le)
  let g (t : Fin T) := c*U t i
  have hg : rankOneScoreNormalized g := by
    unfold rankOneScoreNormalized
    simp_rw [g,mul_pow,← Finset.mul_sum]
    change c^2*A = (T : ℝ)
    rw [hc,div_mul_cancel₀ _ hA.ne']
  have hCross : rankOneSofarCross U g i = c*A := by
    unfold rankOneSofarCross
    simp_rw [g,mul_assoc,← pow_two,← Finset.mul_sum]
    rfl
  refine rankOneSofarMin_loadings_ne_zero_of_witness hT hη hMin g hg i ?_
  apply (sq_lt_sq₀ hη (abs_nonneg _)).mp
  rw [sq_abs,hCross,mul_pow,hc]
  have hEq : (T : ℝ)/A*A^2 = (T : ℝ)*A := by
    field_simp [hA.ne']
  rw [hEq]
  exact hEnergy

end
end PoetFormal.DCC
