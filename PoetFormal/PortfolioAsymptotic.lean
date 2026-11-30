import PoetFormal.PortfolioPerturbation
import PoetFormal.ProbabilityTransfer

/-! # Statistical transfer of a precision-matrix rate

The budget direction has norm at most one. When it is the all-ones
vector divided by sqrt(p), the normalized optimizer is sqrt(p) times
the funded weights. Dividing its risk by p gives portfolio variance.
-/

open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal
noncomputable section

section Budget
variable {p : ℕ}

def normalizedBudget (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun _ => (Real.sqrt (p : ℝ))⁻¹)

theorem normalizedBudget_norm {p : ℕ} (hp : 0 < p) : ‖normalizedBudget p‖ = 1 := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hn : ‖normalizedBudget p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [normalizedBudget, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    exact mul_inv_cancel₀ (by exact_mod_cast hp.ne')
  nlinarith only [hn, norm_nonneg (normalizedBudget p)]

theorem quadraticRisk_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticRisk A (c • x) = c ^ 2 * quadraticRisk A x := by
  simp only [quadraticRisk, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

def fundedWeights (A : Matrix (Fin p) (Fin p) ℝ) : EuclideanSpace ℝ (Fin p) :=
  (Real.sqrt (p : ℝ))⁻¹ • minimumVarianceWeights A (normalizedBudget p)

theorem fundedWeights_budget (A : Matrix (Fin p) (Fin p) ℝ) (hp : 0 < p) :
    (∑ i : Fin p, fundedWeights A i) = 1 := by
  have hb : normalizedBudget p ≠ 0 := by
    intro h
    have hh := normalizedBudget_norm hp
    rw [h, norm_zero] at hh
    norm_num at hh
  have h := minimumVarianceWeights_feasible A hb
  simpa only [fundedWeights, normalizedBudget, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using h

theorem fundedWeights_population_regret (A B : Matrix (Fin p) (Fin p) ℝ) :
    quadraticRisk A (fundedWeights B) - quadraticRisk A (fundedWeights A) =
      (quadraticRisk A (minimumVarianceWeights B (normalizedBudget p)) -
        quadraticRisk A (minimumVarianceWeights A (normalizedBudget p))) / (p : ℝ) := by
  simp only [fundedWeights, quadraticRisk_smul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  ring

/-- On every positive definite input the feasible weights solve the
original sum-to-one problem, uniquely. -/
theorem fundedWeights_strict_optimum {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hp : 0 < p) {w : EuclideanSpace ℝ (Fin p)}
    (hw : (∑ i, w i) = 1) (hne : w ≠ fundedWeights A) :
    quadraticRisk A (fundedWeights A) < quadraticRisk A w := by
  let c := Real.sqrt (p : ℝ)
  have hc : 0 < c := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hb : normalizedBudget p ≠ 0 := by
    intro hz
    have hn := normalizedBudget_norm hp
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hbudget : ⟪normalizedBudget p, c • w⟫ = 1 := by
    rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [normalizedBudget, dotProduct, star_trivial]
    rw [← Finset.sum_mul, hw, one_mul]
    exact mul_inv_cancel₀ hc.ne'
  have hid : c⁻¹ • (c • w) = w := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hne' : c • w ≠ minimumVarianceWeights A (normalizedBudget p) := by
    intro he
    apply hne
    change w = c⁻¹ • minimumVarianceWeights A (normalizedBudget p)
    rw [← he, hid]
  have h := minimumVariance_strict_optimum hA hb hbudget hne'
  have h' := mul_lt_mul_of_pos_left h (sq_pos_of_pos (inv_pos.mpr hc))
  change quadraticRisk A (c⁻¹ • minimumVarianceWeights A (normalizedBudget p)) < quadraticRisk A w
  rw [← hid, quadraticRisk_smul, quadraticRisk_smul]
  simpa only [hid] using h'

end Budget

section Rates
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {p : ℕ → ℕ}
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]

theorem minimumVariance_rates_from_precision
    (A : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (B : ∀ n, Ω n → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (hp : ∀ n, 0 < p n) (hAh : ∀ n, (A n).IsHermitian)
    {κ η P L : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hAc : ∀ n, Coercive (A n) κ)
    (hd : ∀ n, η ≤ budgetPrecision (A n) (normalizedBudget (p n)))
    (hAi : ∀ n, ‖(A n)⁻¹‖ ≤ P)
    (hAn : ∀ n, ‖A n‖ ≤ L * (p n : ℝ))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ n, 0 ≤ r n)
    (hprec : IsBigOInProbability μ (fun n ω => ‖(B n ω)⁻¹ - (A n)⁻¹‖) r) :
    IsBigOInProbability μ (fun n ω => minimumVariance (B n ω) (normalizedBudget (p n)) -
      minimumVariance (A n) (normalizedBudget (p n))) r ∧
    IsBigOInProbability μ (fun n ω => ‖fundedWeights (B n ω) - fundedWeights (A n)‖)
      (fun n => r n / Real.sqrt (p n : ℝ)) ∧
    IsBigOInProbability μ (fun n ω => quadraticRisk (A n) (fundedWeights (B n ω)) -
      quadraticRisk (A n) (fundedWeights (A n))) (fun n => r n ^ 2) := by
  let J := 2 / η ^ 2
  let W := 2 / η + J * P
  have hJ : 0 < J := by dsimp [J]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hlocal (n : ℕ) (ω : Ω n) {e : ℝ} (h0 : 0 ≤ e) (hsmall : e ≤ η / 2)
      (he : ‖(B n ω)⁻¹ - (A n)⁻¹‖ ≤ e) :
      |minimumVariance (B n ω) (normalizedBudget (p n)) -
        minimumVariance (A n) (normalizedBudget (p n))| ≤ J * e ∧
      ‖fundedWeights (B n ω) - fundedWeights (A n)‖ ≤ W * e / Real.sqrt (p n : ℝ) ∧
      |quadraticRisk (A n) (fundedWeights (B n ω)) -
        quadraticRisk (A n) (fundedWeights (A n))| ≤ L * (W * e) ^ 2 := by
    let b := normalizedBudget (p n)
    have hbn : ‖b‖ = 1 := normalizedBudget_norm (hp n)
    have hb : b ≠ 0 := by
      intro h
      rw [h, norm_zero] at hbn
      norm_num at hbn
    obtain ⟨_, hv, hw⟩ := minimumVariance_precision_stability (A n) (B n ω)
      hbn.le hη (hd n) (hAi n) he hsmall
    have hp' : 0 < (p n : ℝ) := by exact_mod_cast hp n
    have hs : 0 < Real.sqrt (p n : ℝ) := Real.sqrt_pos.2 hp'
    refine ⟨hv, ?_, ?_⟩
    · simp only [fundedWeights, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs)]
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hw hs.le
    · have hrisk := minimumVariance_true_regret_bound (hAh n) hκ (hAc n) hb
        (mul_nonneg hW.le h0) hw
      rw [fundedWeights_population_regret,
        minimumVarianceWeights_risk (posDef_of_coercive (hAh n) hκ (hAc n)).isUnit hb
          (budgetPrecision_pos (hAh n) hκ (hAc n) hb),
        abs_of_nonneg (div_nonneg hrisk.1 hp'.le), div_le_iff₀ hp']
      exact hrisk.2.trans (by
        calc
          _ ≤ (L * (p n : ℝ)) * (W * e) ^ 2 :=
            mul_le_mul_of_nonneg_right (hAn n) (sq_nonneg _)
          _ = _ := by ring)
  have htail {X : ∀ n, Ω n → ℝ} {s : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
      (bound : ∀ n ω H, 0 < H → H * r n ≤ η / 2 →
        ‖(B n ω)⁻¹ - (A n)⁻¹‖ ≤ H * r n → |X n ω| ≤ C * (H + H ^ 2) * s n) :
      IsBigOInProbability μ X s := by
    intro δ hδ
    obtain ⟨H,hH,hpH⟩ := hprec δ hδ
    have hHs := hr.const_mul H
    simp only [mul_zero] at hHs
    refine ⟨C * (H + H ^ 2),by positivity,?_⟩
    filter_upwards [hpH,hHs.eventually_le_const (half_pos hη)] with n hn hs
    apply (measureReal_mono (μ := μ n) (s₂ :=
      {ω | H * r n < |‖(B n ω)⁻¹ - (A n)⁻¹‖|}) ?_).trans hn
    intro ω hω
    by_contra he
    have hb := le_of_not_gt (show ¬ H * r n < |‖(B n ω)⁻¹ - (A n)⁻¹‖| from he)
    exact (not_lt_of_ge (bound n ω H hH hs ((le_abs_self _).trans hb))) hω
  refine ⟨?_, ?_, ?_⟩
  · apply htail hJ
    intro n ω H hH hs he
    have hh := (hlocal n ω (mul_nonneg hH.le (hr0 n)) hs he).1
    exact hh.trans (by nlinarith only [mul_nonneg (sq_nonneg H) (mul_nonneg hJ.le (hr0 n))])
  · apply htail hW
    intro n ω H hH hs he
    rw [abs_norm]
    have hh := (hlocal n ω (mul_nonneg hH.le (hr0 n)) hs he).2.1
    have hsqrt : 0 < Real.sqrt (p n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp n)
    apply hh.trans
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hsqrt]
    nlinarith only [mul_nonneg (sq_nonneg H) (mul_nonneg hW.le (hr0 n))]
  · have hconstant : 0 < L * W ^ 2 + 1 := by positivity
    apply htail hconstant
    intro n ω H hH hs he
    have hh := (hlocal n ω (mul_nonneg hH.le (hr0 n)) hs he).2.2
    refine hh.trans ?_
    calc
      L * (W * (H * r n)) ^ 2 = (L * W ^ 2) * H ^ 2 * r n ^ 2 := by ring
      _ ≤ (L * W ^ 2 + 1) * (H + H ^ 2) * r n ^ 2 := by
        gcongr
        · linarith
        · linarith

end Rates
end
end PoetFormal
