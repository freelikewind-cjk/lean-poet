import PoetFormal.PortfolioPerturbation

/-! # Relative variance regret under fixed factor exposures -/

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

private theorem quadraticRisk_segment {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x d : V) (t : ℝ) :
    quadraticRisk A (x + t • d) =
      quadraticRisk A x + 2 * t * ⟪d, matrixOperator A x⟫ + t ^ 2 * quadraticRisk A d := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hswap : ⟪x, matrixOperator A d⟫ = ⟪d, matrixOperator A x⟫ := by
    change ⟪x, A.toEuclideanLin d⟫ = ⟪d, A.toEuclideanLin x⟫
    exact (hsym x d).symm.trans (real_inner_comm _ _)
  simp only [quadraticRisk, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hswap]
  ring

private theorem quadraticRisk_first_order {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {F : Set V} (hF : Convex ℝ F) {x y : V} (hx : x ∈ F) (hy : y ∈ F)
    (hmin : ∀ w ∈ F, quadraticRisk A x ≤ quadraticRisk A w) :
    0 ≤ ⟪y - x, matrixOperator A x⟫ := by
  by_contra! hnegative
  let a := ⟪y - x, matrixOperator A x⟫
  let b := quadraticRisk A (y - x)
  let t := min 1 (-a / (|b| + 1))
  have ha : a < 0 := hnegative
  have hb : 0 < |b| + 1 := by positivity
  have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hb)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htbound : t * (|b| + 1) ≤ -a :=
    (le_div_iff₀ hb).mp (min_le_right _ _)
  have htb : t * b ≤ -a := (mul_le_mul_of_nonneg_left
    ((le_abs_self b).trans (by linarith)) ht.le).trans htbound
  have hmem : (1 - t) • x + t • y ∈ F :=
    hF hx hy (sub_nonneg.mpr ht1) ht.le (by ring)
  have hid : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hid] at hmem
  have hle := hmin _ hmem
  rw [quadraticRisk_segment hA] at hle
  have hpos : 0 < t * -(2 * a + t * b) := mul_pos ht (by linarith)
  change quadraticRisk A x ≤ quadraticRisk A x + 2 * t * a + t ^ 2 * b at hle
  nlinarith only [hle, hpos]

/-- Relative regret over a convex feasible set, including optimizers on its boundary.
The multiplied form also applies when the oracle risk is zero. -/
theorem constrainedQuadratic_relative_regret {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {κ ε : ℝ}
    (hκ : 0 < κ) (hcoercive : Coercive A κ)
    (herr : ‖B - A‖ ≤ ε) {F : Set V} (hF : Convex ℝ F)
    {x y : V} (hx : x ∈ F) (hy : y ∈ F)
    (htrue : ∀ w ∈ F, quadraticRisk A x ≤ quadraticRisk A w)
    (hfit : ∀ w ∈ F, quadraticRisk B y ≤ quadraticRisk B w) :
    0 ≤ (quadraticRisk A y - quadraticRisk A x) ∧
      (κ ^ 2 - ε ^ 2) * (quadraticRisk A y - quadraticRisk A x) ≤
        ε ^ 2 * quadraticRisk A x := by
  let d := y - x
  have hfirst := quadraticRisk_first_order hB hF hy hx hfit
  have hfitInner : ⟪d, matrixOperator B y⟫ ≤ 0 := by
    simp only [d, inner_sub_left]
    simp only [inner_sub_left] at hfirst
    linarith
  have herrInner : ⟪d, matrixOperator A y⟫ ≤ ε * ‖d‖ * ‖y‖ := by
    have hnorm := matrixOperator_sub_apply_le B A y
    have h := (real_inner_le_norm (-d) (matrixOperator B y - matrixOperator A y)).trans
      (mul_le_mul_of_nonneg_left
        (hnorm.trans (mul_le_mul_of_nonneg_right herr (norm_nonneg y))) (norm_nonneg (-d)))
    simp only [norm_neg, inner_neg_left, inner_sub_right] at h
    linarith only [hfitInner, h, mul_assoc ε ‖d‖ ‖y‖, mul_left_comm ‖d‖ ε ‖y‖]
  have hsegment := quadraticRisk_segment hA y (-d) 1
  have hxy : y + (1 : ℝ) • (-d) = x := by simp [d, neg_sub, add_sub_cancel]
  simp only [hxy, one_pow, mul_one, one_mul, inner_neg_left] at hsegment
  have hnegRisk : quadraticRisk A (-d) = quadraticRisk A d := by
    simp only [quadraticRisk, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hnegRisk] at hsegment
  have hcurvature : κ * ‖d‖ ^ 2 ≤ quadraticRisk A d := hcoercive d
  have hgap : quadraticRisk A y - quadraticRisk A x ≤
      2 * (ε * ‖d‖ * ‖y‖) - κ * ‖d‖ ^ 2 := by
    linarith only [hsegment, herrInner, hcurvature]
  have hgapSq : κ * (quadraticRisk A y - quadraticRisk A x) ≤ ε ^ 2 * ‖y‖ ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hgap hκ.le,
      sq_nonneg (κ * ‖d‖ - ε * ‖y‖)]
  have hscale : κ ^ 2 * (quadraticRisk A y - quadraticRisk A x) ≤
      ε ^ 2 * quadraticRisk A y := by
    have hycurvature : κ * ‖y‖ ^ 2 ≤ quadraticRisk A y := hcoercive y
    nlinarith only [mul_le_mul_of_nonneg_left hgapSq hκ.le,
      mul_le_mul_of_nonneg_left hycurvature (sq_nonneg ε)]
  exact ⟨sub_nonneg.mpr (htrue _ hy), by nlinarith only [hscale]⟩

variable {f : Type*} [Fintype f]

theorem quadraticRisk_add_factor (L : Matrix ι f ℝ) (N : Matrix ι ι ℝ) (w : V) :
    quadraticRisk (L * Lᵀ + N) w =
      (Lᵀ *ᵥ w.ofLp) ⬝ᵥ (Lᵀ *ᵥ w.ofLp) + quadraticRisk N w := by
  simp only [quadraticRisk, matrixOperator, Matrix.inner_toEuclideanCLM,
    Matrix.add_mulVec, dotProduct_add]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- With fixed population exposures, the shared component of risk is constant
on the feasible set. Only the residual matrix needs to be estimated. -/
theorem fixedExposure_relative_regret (L : Matrix ι f ℝ) {N Nhat : Matrix ι ι ℝ}
    (hN : N.IsHermitian) (hNhat : Nhat.IsHermitian) {κ ε : ℝ}
    (hκ : 0 < κ) (hcoercive : Coercive N κ) (herr : ‖Nhat - N‖ ≤ ε)
    (hsmall : ε < κ) {F : Set V} (hF : Convex ℝ F) (target : f → ℝ)
    (hexposure : ∀ w ∈ F, Lᵀ *ᵥ w.ofLp = target)
    {x y : V} (hx : x ∈ F) (hy : y ∈ F)
    (htrue : ∀ w ∈ F, quadraticRisk (L * Lᵀ + N) x ≤ quadraticRisk (L * Lᵀ + N) w)
    (hfit : ∀ w ∈ F, quadraticRisk Nhat y ≤ quadraticRisk Nhat w) :
    0 ≤ (quadraticRisk (L * Lᵀ + N) y - quadraticRisk (L * Lᵀ + N) x) ∧
      (quadraticRisk (L * Lᵀ + N) y - quadraticRisk (L * Lᵀ + N) x) ≤
        (ε ^ 2 / (κ ^ 2 - ε ^ 2)) * quadraticRisk (L * Lᵀ + N) x := by
  have hc (w : V) (hw : w ∈ F) :=
    (quadraticRisk_add_factor L N w).trans (by rw [hexposure w hw])
  have htrue' (w : V) (hw : w ∈ F) : quadraticRisk N x ≤ quadraticRisk N w := by
    have h := htrue w hw
    rw [hc x hx, hc w hw] at h
    exact le_of_add_le_add_left h
  obtain ⟨h0, hbound⟩ := constrainedQuadratic_relative_regret
    hN hNhat hκ hcoercive herr hF hx hy htrue' hfit
  have hsum : 0 ≤ target ⬝ᵥ target := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hε := (norm_nonneg (Nhat - N)).trans herr
  have hd : 0 < κ ^ 2 - ε ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hsmall hε (by decide))
  have hscaled : quadraticRisk N y - quadraticRisk N x ≤
      ε ^ 2 * quadraticRisk N x / (κ ^ 2 - ε ^ 2) :=
    (le_div_iff₀ hd).mpr (by rw [mul_comm _ (κ ^ 2 - ε ^ 2)]; exact hbound)
  rw [hc y hy, hc x hx, add_sub_add_left_eq_sub]
  refine ⟨h0, ?_⟩
  rw [div_mul_eq_mul_div]
  exact hscaled.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsum) (sq_nonneg ε)) hd.le)

theorem fixedExposure_minimizers_exist (L : Matrix ι f ℝ) (N Nhat : Matrix ι ι ℝ)
    {F : Set V} (hF : IsCompact F) (hne : F.Nonempty) :
    (∃ x ∈ F, ∀ w ∈ F, quadraticRisk (L * Lᵀ + N) x ≤ quadraticRisk (L * Lᵀ + N) w) ∧
      ∃ y ∈ F, ∀ w ∈ F, quadraticRisk Nhat y ≤ quadraticRisk Nhat w :=
  ⟨exists_quadraticRisk_minimizer _ hF hne, exists_quadraticRisk_minimizer _ hF hne⟩

/-- A bound on the factor exposure of the fitted portfolio gives a relative
risk guarantee against any comparator in the same feasible set. -/
theorem residualFit_risk_with_factor_leakage (L : Matrix ι f ℝ) {N Nhat : Matrix ι ι ℝ}
    (hN : N.IsHermitian) (hNhat : Nhat.IsHermitian) {κ ε leakage : ℝ}
    (hκ : 0 < κ) (hcoercive : Coercive N κ) (herr : ‖Nhat - N‖ ≤ ε)
    (hsmall : ε < κ) (hleakage_nonneg : 0 ≤ leakage) {F : Set V} (hF : Convex ℝ F)
    {x z y : V} (hx : x ∈ F) (hz : z ∈ F) (hy : y ∈ F)
    (hres : ∀ w ∈ F, quadraticRisk N z ≤ quadraticRisk N w)
    (hfit : ∀ w ∈ F, quadraticRisk Nhat y ≤ quadraticRisk Nhat w)
    (hLeakage : (Lᵀ *ᵥ y.ofLp) ⬝ᵥ (Lᵀ *ᵥ y.ofLp) ≤ leakage * ‖y‖ ^ 2) :
    quadraticRisk (L * Lᵀ + N) y ≤
      (1 + leakage / κ) * (κ ^ 2 / (κ ^ 2 - ε ^ 2)) * quadraticRisk (L * Lᵀ + N) x := by
  obtain ⟨_, hregret⟩ := constrainedQuadratic_relative_regret hN hNhat hκ hcoercive
    herr hF hz hy hres hfit
  have hε := (norm_nonneg (Nhat - N)).trans herr
  have hdenom : 0 < κ ^ 2 - ε ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hsmall hε (by decide))
  have hcompare : quadraticRisk N z ≤ quadraticRisk (L * Lᵀ + N) x := by
    rw [quadraticRisk_add_factor]
    exact (hres x hx).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  have hresRate : quadraticRisk N y ≤
      (κ ^ 2 / (κ ^ 2 - ε ^ 2)) * quadraticRisk (L * Lᵀ + N) x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
    nlinarith only [hregret, mul_le_mul_of_nonneg_left hcompare (sq_nonneg κ)]
  have hLeakage' : (Lᵀ *ᵥ y.ofLp) ⬝ᵥ (Lᵀ *ᵥ y.ofLp) ≤ leakage / κ * quadraticRisk N y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    calc
      _ ≤ (leakage * ‖y‖ ^ 2) * κ := mul_le_mul_of_nonneg_right hLeakage hκ.le
      _ = leakage * (κ * ‖y‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoercive y) hleakage_nonneg
  calc
    quadraticRisk (L * Lᵀ + N) y ≤ (1 + leakage / κ) * quadraticRisk N y := by
      rw [quadraticRisk_add_factor, add_mul, one_mul]
      linarith only [hLeakage']
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hresRate (by positivity)

/-- Full investment, nonnegative weights, and a fixed factor target. The
coordinate upper bound is implied by the first two portfolio constraints. -/
def longOnlyFixedExposure (L : Matrix ι f ℝ) (target : f → ℝ) : Set V :=
  {w | (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∑ i, w i) = 1 ∧ Lᵀ *ᵥ w.ofLp = target}

omit [DecidableEq ι] [Fintype f] in
theorem longOnlyFixedExposure_convex (L : Matrix ι f ℝ) (target : f → ℝ) :
    Convex ℝ (longOnlyFixedExposure L target) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, x i) = 1 ∧
    Lᵀ *ᵥ x.ofLp = target at hx
  change (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, y i) = 1 ∧
    Lᵀ *ᵥ y.ofLp = target at hy
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact convex_Icc (0 : ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change a * (∑ i, x i) + b * (∑ i, y i) = 1
    rw [hx.2.1, hy.2.1, mul_one, mul_one, hab]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      hx.2.2, hy.2.2, ← add_smul, hab, one_smul]

omit [DecidableEq ι] [Fintype f] in
theorem longOnlyFixedExposure_isCompact (L : Matrix ι f ℝ) (target : f → ℝ) :
    IsCompact (longOnlyFixedExposure L target) := by
  let H := PiLp.homeomorph 2 (fun _ : ι => ℝ)
  have hbox : IsCompact (H ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) :=
    H.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsum : Continuous (fun w : V => ∑ i, w i) :=
    continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 (fun _ : ι => ℝ) i
  have hexposure : Continuous (fun w : V => Lᵀ *ᵥ w.ofLp) := by
    let exposure := (Lᵀ).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
    exact exposure.continuous_of_finiteDimensional
  have hclosed : IsClosed ({w : V | (∑ i, w i) = 1 ∧ Lᵀ *ᵥ w.ofLp = target}) :=
    (isClosed_eq hsum continuous_const).inter (isClosed_eq hexposure continuous_const)
  apply hbox.of_isClosed_subset
  · have heq : longOnlyFixedExposure L target =
        (H ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) ∩
          {w : V | (∑ i, w i) = 1 ∧ Lᵀ *ᵥ w.ofLp = target} := by
      ext w
      simp only [longOnlyFixedExposure, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      rfl
    rw [heq]
    exact hbox.isClosed.inter hclosed
  · intro w hw
    exact fun i _ => hw.1 i

end
end PoetFormal
