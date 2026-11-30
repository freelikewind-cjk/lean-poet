import PoetFormal.DCCCorrelationIdentification
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Sharp scalar comparisons for the Gaussian correlation contrast under
the true conditional second moment. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def correlationExpectedContrast (r s : ℝ) : ℝ :=
  Real.log (1-r^2)+(2-2*r*s)/(1-r^2)

private def correlationContrastMultiplier (r : ℝ) : ℝ := (1+r^2)/(1-r^2)^2

theorem correlationExpectedContrast_hasDerivAt (r s : ℝ) (hr : |r| < 1) :
    HasDerivAt (fun x => correlationExpectedContrast x s)
      (2*(r-s)*correlationContrastMultiplier r) r := by
  have hd : 0 < 1-r^2 := by
    have hp := (sq_lt_sq₀ (abs_nonneg r) (by norm_num : (0 : ℝ) ≤ 1)).2 hr
    rw [sq_abs] at hp
    linarith only [hp]
  have hD : HasDerivAt (fun x : ℝ => 1-x^2) (-2*r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2) using 1
    · rfl
    · norm_num [id]
      <;> ring
  have hN : HasDerivAt (fun x : ℝ => 2-2*x*s) (-2*s) r := by
    convert (hasDerivAt_const r (2 : ℝ)).sub (((hasDerivAt_id r).const_mul 2).mul_const s) using 1
    · funext x
      simp only [Pi.sub_apply,id_eq]
    · ring
  have h := ((Real.hasDerivAt_log hd.ne').comp r hD).add (hN.div hD hd.ne')
  convert h using 1
  · rfl
  · unfold correlationContrastMultiplier
    field_simp [hd.ne']
    ring

private theorem radialDerivative_min {g W : ℝ → ℝ} {r s : ℝ}
    (h : ∀ x ∈ Set.Icc (min r s) (max r s), HasDerivAt g (2*(x-s)*W x) x)
    (hn : ∀ x ∈ Set.Icc (min r s) (max r s), 0 ≤ W x) : g s ≤ g r := by
  by_cases hs : s ≤ r
  · rw [min_eq_right hs,max_eq_left hs] at h hn
    have hm : MonotoneOn g (Set.Icc s r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s r)
      · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc s r := interior_subset hx
        rw [(h x hx').deriv]
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hx'.1)) (hn x hx')
    exact hm ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs
  · have hr := (lt_of_not_ge hs).le
    rw [min_eq_left hr,max_eq_right hr] at h hn
    have hm : AntitoneOn g (Set.Icc r s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r s)
      · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc r s := interior_subset hx
        rw [(h x hx').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 hx'.2)) (hn x hx')
    exact hm ⟨le_rfl,hr⟩ ⟨hr,le_rfl⟩ hr

private theorem contrastDenominator_pos {r : ℝ} (hr : |r| < 1) : 0 < 1-r^2 := by
  have hp := (sq_lt_sq₀ (abs_nonneg r) (by norm_num : (0 : ℝ) ≤ 1)).2 hr
  rw [sq_abs] at hp
  linarith only [hp]

private theorem multiplier_ge_one {r : ℝ} (hr : |r| < 1) : 1 ≤ correlationContrastMultiplier r := by
  unfold correlationContrastMultiplier
  have hd := contrastDenominator_pos hr
  have h : (1-r^2)^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ hd.le (by nlinarith only [sq_nonneg r]) 2
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  linarith only [h,sq_nonneg r]

private theorem multiplier_le_six_fifths {r : ℝ} (hr : |r| ≤ 1/5) :
    correlationContrastMultiplier r ≤ 6/5 := by
  unfold correlationContrastMultiplier
  have h := pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sq_abs] at h
  have hD : (24/25 : ℝ) ≤ 1-r^2 := by linarith only [h]
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24/25) hD 2
  apply (div_le_iff₀ (sq_pos_of_pos ((by norm_num : (0 : ℝ) < 24/25).trans_le hD))).2
  linarith only [h,hh]

private theorem quadratic_derivative (k s r : ℝ) :
    HasDerivAt (fun x => k*(x-s)^2) (2*(r-s)*k) r := by
  convert (((hasDerivAt_id r).sub_const s).pow 2).const_mul k using 1
  · rfl
  · norm_num [id]
    ring

theorem correlationExpectedContrast_excess_ge_sq {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) :
    (r-s)^2 ≤ correlationExpectedContrast r s-correlationExpectedContrast s s := by
  let g (x : ℝ) := correlationExpectedContrast x s-1*(x-s)^2
  let W (x : ℝ) := correlationContrastMultiplier x-1
  have hb (x : ℝ) (hx : x ∈ Set.Icc (min r s) (max r s)) : |x| < 1 := by
    rw [abs_lt] at hr hs ⊢
    exact ⟨(lt_min hr.1 hs.1).trans_le hx.1,hx.2.trans_lt (max_lt hr.2 hs.2)⟩
  have h (x : ℝ) (hx : x ∈ Set.Icc (min r s) (max r s)) : HasDerivAt g (2*(x-s)*W x) x := by
    convert (correlationExpectedContrast_hasDerivAt x s (hb x hx)).sub (quadratic_derivative 1 s x) using 1
    dsimp only [W]
    ring
  have hmin := radialDerivative_min h (fun x hx => sub_nonneg.2 (multiplier_ge_one (hb x hx)))
  dsimp only [g] at hmin
  simp only [sub_self,pow_two,mul_zero,sub_zero,one_mul] at hmin
  linarith only [hmin]

theorem correlationExpectedContrast_excess_le_sq {r s : ℝ} (hr : |r| ≤ 1/5) (hs : |s| ≤ 1/5) :
    correlationExpectedContrast r s-correlationExpectedContrast s s ≤ (6/5)*(r-s)^2 := by
  let g (x : ℝ) := (6/5 : ℝ)*(x-s)^2-correlationExpectedContrast x s
  let W (x : ℝ) := 6/5-correlationContrastMultiplier x
  have hb (x : ℝ) (hx : x ∈ Set.Icc (min r s) (max r s)) : |x| ≤ 1/5 := by
    rw [abs_le] at hr hs ⊢
    exact ⟨(le_min hr.1 hs.1).trans hx.1,hx.2.trans (max_le hr.2 hs.2)⟩
  have h (x : ℝ) (hx : x ∈ Set.Icc (min r s) (max r s)) : HasDerivAt g (2*(x-s)*W x) x := by
    have h' := (hb x hx).trans_lt (by norm_num : (1/5 : ℝ) < 1)
    convert (quadratic_derivative (6/5) s x).sub (correlationExpectedContrast_hasDerivAt x s h') using 1
    dsimp only [W]
    ring
  have hmin := radialDerivative_min h (fun x hx => sub_nonneg.2 (multiplier_le_six_fifths (hb x hx)))
  dsimp only [g] at hmin
  simp only [sub_self,pow_two,mul_zero,zero_sub] at hmin
  linarith only [hmin]

end
end PoetFormal.DCC
