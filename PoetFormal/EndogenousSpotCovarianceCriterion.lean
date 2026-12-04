import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-sided finite-sample transfer for spot covariance

All sums use the actual nonnegative kernel weights on the return grid. The
bias is expanded in efficient returns and predictable shifts before comparison
with the thresholded estimate. The two directions only use the energy bound
obtained from the side being tested.
-/

namespace PoetFormal.EndogenousSpotCovarianceCriterion

open scoped BigOperators

noncomputable section

variable {J I : Type*}

def cross (t : Finset J) (w f g : J → ℝ) : ℝ := ∑ l ∈ t, w l*f l*g l

def gram (t : Finset J) (w : J → ℝ) (x : I → J → ℝ) (i j : I) : ℝ :=
  cross t w (x i) (x j)

def transferBound (C n e : ℝ) : ℝ := 2*Real.sqrt (C*n)*e+n*e^2

/-- A uniform price error `e` at two grid points gives a `2e` return error. -/
theorem return_error_from_levels {obsNow obsPrev proxyNow proxyPrev e : ℝ}
    (hNow : |obsNow-proxyNow| ≤ e) (hPrev : |obsPrev-proxyPrev| ≤ e) :
    |(obsNow-obsPrev)-(proxyNow-proxyPrev)| ≤ 2*e := by
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hNow
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hPrev
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem cross_comm (t : Finset J) (w f g : J → ℝ) :
    cross t w f g = cross t w g f := by
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem energy_nonneg {t : Finset J} {w : J → ℝ} (hw : ∀ l ∈ t, 0 ≤ w l)
    (f : J → ℝ) : 0 ≤ cross t w f f := by
  apply Finset.sum_nonneg
  intro l hl
  simpa only [mul_assoc, ← sq] using mul_nonneg (hw l hl) (sq_nonneg (f l))

private theorem cross_bound {t : Finset J} {w f g : J → ℝ} (hw : ∀ l ∈ t, 0 ≤ w l)
    {C D : ℝ} (hf : cross t w f f ≤ C) (hg : cross t w g g ≤ D) :
    |cross t w f g| ≤ Real.sqrt (C*D) := by
  have hcs : (cross t w f g)^2 ≤ cross t w f f*cross t w g g := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro l hl
      simpa only [mul_assoc, ← sq] using mul_nonneg (hw l hl) (sq_nonneg (f l))
    · intro l hl
      simpa only [mul_assoc, ← sq] using mul_nonneg (hw l hl) (sq_nonneg (g l))
    · intro l _
      exact le_of_eq (by ring)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact hcs.trans (mul_le_mul hf hg (energy_nonneg hw g) ((energy_nonneg hw f).trans hf))

private theorem perturbation_energy {t : Finset J} {w f : J → ℝ} (hw : ∀ l ∈ t, 0 ≤ w l)
    {n e : ℝ} (hn : ∑ l ∈ t, w l ≤ n) (he : 0 ≤ e) (hf : ∀ l ∈ t, |f l| ≤ e) :
    cross t w f f ≤ n*e^2 := by
  calc
    cross t w f f ≤ ∑ l ∈ t, w l*e^2 := by
      apply Finset.sum_le_sum
      intro l hl
      rw [mul_assoc, ← sq]
      have hsq : (f l)^2 ≤ e^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (f l)) he).mpr (hf l hl)
      exact mul_le_mul_of_nonneg_left hsq (hw l hl)
    _ = (∑ l ∈ t, w l)*e^2 := (Finset.sum_mul ..).symm
    _ ≤ n*e^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)

/-- Exact polarization around the baseline, including both mixed terms. -/
theorem gram_difference (t : Finset J) (w : J → ℝ) (x y : I → J → ℝ) (i j : I) :
    gram t w y i j - gram t w x i j =
      cross t w (x i) (fun l => y j l-x j l) +
      cross t w (fun l => y i l-x i l) (x j) +
      cross t w (fun l => y i l-x i l) (fun l => y j l-x j l) := by
  simp only [gram, cross, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem gram_transfer_from_baseline {t : Finset J} {w : J → ℝ}
    (hw : ∀ l ∈ t, 0 ≤ w l) {n e C : ℝ} (hn : ∑ l ∈ t, w l ≤ n)
    (he : 0 ≤ e) {x y : I → J → ℝ} (hxy : ∀ i l, l ∈ t → |y i l-x i l| ≤ e)
    (hx : ∀ i, gram t w x i i ≤ C) (i j : I) :
    |gram t w y i j - gram t w x i j| ≤ transferBound C n e := by
  let R (i : I) (l : J) := y i l-x i l
  have hC : 0 ≤ C := (energy_nonneg hw (x i)).trans (hx i)
  have hn0 : 0 ≤ n := (Finset.sum_nonneg hw).trans hn
  have hR (k : I) : cross t w (R k) (R k) ≤ n*e^2 :=
    perturbation_energy hw hn he (hxy k)
  have mixed (k l : I) : |cross t w (x k) (R l)| ≤ Real.sqrt (C*n)*e := by
    have h := cross_bound hw (hx k) (hR l)
    rwa [← mul_assoc, Real.sqrt_mul (mul_nonneg hC hn0), Real.sqrt_sq he] at h
  have mixed' : |cross t w (R i) (x j)| ≤ Real.sqrt (C*n)*e := by
    rw [cross_comm]
    exact mixed j i
  have res := cross_bound hw (hR i) (hR j)
  rw [← sq, Real.sqrt_sq (mul_nonneg hn0 (sq_nonneg _))] at res
  rw [gram_difference]
  change |cross t w (x i) (R j)+cross t w (R i) (x j)+cross t w (R i) (R j)| ≤ _
  have h1 := abs_add_le (cross t w (x i) (R j)) (cross t w (R i) (x j))
  have h2 := abs_add_le (cross t w (x i) (R j)+cross t w (R i) (x j)) (cross t w (R i) (R j))
  unfold transferBound
  linarith [mixed i j]

/-- Only one collection of returns needs to have bounded weighted diagonal
energies. Both the observation error and the kernel mass are actual finite
sample quantities. -/
theorem gram_entry_transfer {t : Finset J} {w : J → ℝ}
    (hw : ∀ l ∈ t, 0 ≤ w l) {n e C : ℝ} (hn : ∑ l ∈ t, w l ≤ n)
    (he : 0 ≤ e) {observed proxy : I → J → ℝ}
    (herr : ∀ i l, l ∈ t → |observed i l-proxy i l| ≤ e)
    (henergy : (∀ i, gram t w observed i i ≤ C) ∨ (∀ i, gram t w proxy i i ≤ C))
    (i j : I) :
    |gram t w observed i j - gram t w proxy i j| ≤ transferBound C n e := by
  rcases henergy with ho | hp
  · rw [abs_sub_comm]
    apply gram_transfer_from_baseline hw hn he _ ho
    intro k l hl
    rw [abs_sub_comm]
    exact herr k l hl
  · exact gram_transfer_from_baseline hw hn he herr hp i j

def proxyReturn (x a : I → J → ℝ) (i : I) (l : J) : ℝ := x i l + a i l

/-- Integrated conditional covariances, the target, mixed returns and shift
squares. This definition does not use the output of the estimator. -/
def primitiveBias (t : Finset J) (w : J → ℝ) (x a : I → J → ℝ)
    (integrated target : I → I → ℝ) (i j : I) : ℝ :=
  integrated i j-target i j + cross t w (x i) (a j) +
  cross t w (a i) (x j) + gram t w a i j

/-- Taking the integrated matrix to be the weighted sum of cell covariances
gives exactly the finite expression for the primitive bias. -/
theorem primitiveBias_eq_finite_sum (t : Finset J) (w : J → ℝ) (x a : I → J → ℝ)
    (cells : I → I → J → ℝ) (target : I → I → ℝ) (i j : I) :
    primitiveBias t w x a (fun u v => ∑ l ∈ t, w l*cells u v l) target i j =
      (∑ l ∈ t, w l*cells i j l) - target i j +
        ∑ l ∈ t, w l*(x i l*a j l + a i l*x j l + a i l*a j l) := by
  simp only [primitiveBias, gram, cross, mul_assoc, mul_add, Finset.sum_add_distrib]
  ring

theorem proxy_decomposition (t : Finset J) (w : J → ℝ) (x a : I → J → ℝ)
    (integrated target : I → I → ℝ) (i j : I) :
    gram t w (proxyReturn x a) i j-target i j =
      primitiveBias t w x a integrated target i j + (gram t w x i j-integrated i j) := by
  have hg := gram_difference t w x (proxyReturn x a) i j
  simp only [proxyReturn, add_sub_cancel_left] at hg
  change gram t w (proxyReturn x a) i j - gram t w x i j =
    cross t w (x i) (a j) + cross t w (a i) (x j) + gram t w a i j at hg
  unfold primitiveBias
  linarith only [hg]

def totalOutput (t : Finset J) (w : J → ℝ) (observed : I → J → ℝ)
    (common : I → I → ℝ) (shrink : I → I → ℝ → ℝ) (i j : I) : ℝ :=
  common i j + shrink i j (gram t w observed i j-common i j)

theorem output_displacement {ρ : ℝ} (t : Finset J) (w : J → ℝ) (observed : I → J → ℝ)
    (common : I → I → ℝ) {shrink : I → I → ℝ → ℝ}
    (hshrink : ∀ i j z, |shrink i j z-z| ≤ ρ) (i j : I) :
    |totalOutput t w observed common shrink i j-gram t w observed i j| ≤ ρ := by
  have h := hshrink i j (gram t w observed i j-common i j)
  unfold totalOutput
  convert h using 2
  ring

/-- Difference between final estimation error and primitive bias, when the
non-bias portion of the efficient-price Gram has error at most d. -/
theorem bias_sandwich {t : Finset J} {w : J → ℝ} (hw : ∀ l ∈ t, 0 ≤ w l)
    {n e C ρ d : ℝ} (hn : ∑ l ∈ t, w l ≤ n) (he : 0 ≤ e)
    {x a observed : I → J → ℝ} {integrated target common : I → I → ℝ}
    {shrink : I → I → ℝ → ℝ} (hshrink : ∀ i j z, |shrink i j z-z| ≤ ρ)
    (hEff : ∀ i j, |gram t w x i j-integrated i j| ≤ d)
    (herr : ∀ i l, l ∈ t → |observed i l-proxyReturn x a i l| ≤ e)
    (henergy : (∀ i, gram t w observed i i ≤ C) ∨ (∀ i, gram t w (proxyReturn x a) i i ≤ C))
    (i j : I) :
    |(totalOutput t w observed common shrink i j-target i j)-
       primitiveBias t w x a integrated target i j| ≤ ρ+transferBound C n e+d := by
  have h1 := output_displacement t w observed common hshrink i j
  have h2 := gram_entry_transfer hw hn he herr henergy i j
  have h3 := proxy_decomposition t w x a integrated target i j
  have h4 := hEff i j
  obtain ⟨h1a,h1b⟩ := abs_le.mp h1
  obtain ⟨h2a,h2b⟩ := abs_le.mp h2
  obtain ⟨h4a,h4b⟩ := abs_le.mp h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite-sample forward and converse implications behind the rate
equivalence. In the forward direction the model bias supplies the proxy
energy. In the converse direction the actual output supplies observed energy.
The target diagonal bound C₀ is the only energy bound imposed in advance. -/
theorem covariance_criterion {t : Finset J} {w : J → ℝ} (hw : ∀ l ∈ t, 0 ≤ w l)
    {n e C₀ ρ d b : ℝ} (hn : ∑ l ∈ t, w l ≤ n) (he : 0 ≤ e)
    {x a observed : I → J → ℝ} {integrated target common : I → I → ℝ}
    {shrink : I → I → ℝ → ℝ} (hshrink : ∀ i j z, |shrink i j z-z| ≤ ρ)
    (hEff : ∀ i j, |gram t w x i j-integrated i j| ≤ d)
    (herr : ∀ i l, l ∈ t → |observed i l-proxyReturn x a i l| ≤ e)
    (hTarget : ∀ i, target i i ≤ C₀) :
    ((∀ i j, |primitiveBias t w x a integrated target i j| ≤ b) →
      ∀ i j, |totalOutput t w observed common shrink i j-target i j| ≤
        b+ρ+transferBound (C₀+b+d) n e+d) ∧
    ((∀ i j, |totalOutput t w observed common shrink i j-target i j| ≤ b) →
      ∀ i j, |primitiveBias t w x a integrated target i j| ≤
        b+ρ+transferBound (C₀+b+ρ) n e+d) := by
  constructor
  · intro hB i j
    have hP (k : I) : gram t w (proxyReturn x a) k k ≤ C₀+b+d := by
      linarith only [proxy_decomposition t w x a integrated target k k, hTarget k,
        (abs_le.mp (hB k k)).2, (abs_le.mp (hEff k k)).2]
    have h := bias_sandwich (target := target) (common := common) hw hn he hshrink hEff herr
      (Or.inr hP) i j
    obtain ⟨ha,hb⟩ := abs_le.mp h
    obtain ⟨hBa,hBb⟩ := abs_le.mp (hB i j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hOut i j
    have hO (k : I) : gram t w observed k k ≤ C₀+b+ρ := by
      linarith only [hTarget k, (abs_le.mp (hOut k k)).2,
        (abs_le.mp (output_displacement t w observed common hshrink k k)).1]
    have h := bias_sandwich (target := target) (common := common) hw hn he hshrink hEff herr
      (Or.inl hO) i j
    obtain ⟨ha,hb⟩ := abs_le.mp h
    obtain ⟨hOa,hOb⟩ := abs_le.mp (hOut i j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end PoetFormal.EndogenousSpotCovarianceCriterion
