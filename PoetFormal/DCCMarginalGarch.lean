import PoetFormal.DCCEpoetPerturbation

/-! Perturbing the marginal GARCH(p,q) recursions in equations (2.6) and (2.7)
before normalizing the observations. The result allows different parameters,
pre-sample histories and input paths. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

structure MarginalGarchInputs (d p q : ℕ) where
  intercept : Fin d → ℝ
  arch : Fin q → Fin d → ℝ
  garch : Fin p → Fin d → ℝ
  data : ℤ → Fin d → ℝ
  variance : ℤ → Fin d → ℝ

variable {d p q : ℕ}

def garchLagTime {k : ℕ} (t : ℤ) (l : Fin k) : ℤ := t - (l.val + 1 : ℕ)

def MarginalGarchInputs.HasRecursion (g : MarginalGarchInputs d p q) (t : ℤ) : Prop :=
  ∀ i, g.variance t i = g.intercept i +
    (∑ j, g.arch j i * (g.data (garchLagTime t j) i)^2) +
    ∑ j, g.garch j i * g.variance (garchLagTime t j) i

/-- The variance error at one time is driven by parameter errors and by the
actual lagged data error entering the ARCH term. -/
def marginalStepError (fit truth : MarginalGarchInputs d p q) (t : ℤ) (i : Fin d) : ℝ :=
  |fit.intercept i-truth.intercept i| +
    (∑ j, (fit.arch j i *
      (|fit.data (garchLagTime t j) i| + |truth.data (garchLagTime t j) i|) *
        |fit.data (garchLagTime t j) i-truth.data (garchLagTime t j) i| +
      |fit.arch j i-truth.arch j i| * (truth.data (garchLagTime t j) i)^2)) +
    ∑ j, |fit.garch j i-truth.garch j i| * |truth.variance (garchLagTime t j) i|

theorem marginalStepError_nonneg (fit truth : MarginalGarchInputs d p q) (t : ℤ) (i : Fin d)
    (ha : ∀ j, 0 ≤ fit.arch j i) : 0 ≤ marginalStepError fit truth t i := by
  unfold marginalStepError
  apply add_nonneg (add_nonneg (abs_nonneg _) ?_) (Finset.sum_nonneg fun j _ => by positivity)
  exact Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (mul_nonneg (ha j) (by positivity)) (abs_nonneg _)) (by positivity)

theorem marginalVariance_error_one_step (fit truth : MarginalGarchInputs d p q) (t : ℤ) (i : Fin d)
    (hfit : fit.HasRecursion t) (htrue : truth.HasRecursion t)
    (ha : ∀ j, 0 ≤ fit.arch j i) (hb : ∀ j, 0 ≤ fit.garch j i) :
    |fit.variance t i-truth.variance t i| ≤ marginalStepError fit truth t i +
      ∑ j, fit.garch j i * |fit.variance (garchLagTime t j) i-truth.variance (garchLagTime t j) i| := by
  let X (j : Fin q) := fit.data (garchLagTime t j) i
  let Y (j : Fin q) := truth.data (garchLagTime t j) i
  let U (j : Fin p) := fit.variance (garchLagTime t j) i
  let V (j : Fin p) := truth.variance (garchLagTime t j) i
  let A (j : Fin q) := fit.arch j i*(X j)^2-truth.arch j i*(Y j)^2
  let B (j : Fin p) := fit.garch j i*U j-truth.garch j i*V j
  let R (j : Fin q) :=
    fit.arch j i * (|X j| + |Y j|) * |X j-Y j| + |fit.arch j i-truth.arch j i| * (Y j)^2
  let S (j : Fin p) := |fit.garch j i-truth.garch j i| * |V j|
  let W (j : Fin p) := fit.garch j i * |U j-V j|
  have hA (j : Fin q) : |A j| ≤ R j := by
    have he : A j = fit.arch j i*(X j+Y j)*(X j-Y j) +
        (fit.arch j i-truth.arch j i)*(Y j)^2 := by dsimp [A]; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simp only [R,abs_mul,abs_of_nonneg (ha j),abs_of_nonneg (sq_nonneg (Y j))]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _) (ha j)) (abs_nonneg _)) le_rfl
  have hB (j : Fin p) : |B j| ≤ S j+W j := by
    have he : B j = (fit.garch j i-truth.garch j i)*V j + fit.garch j i*(U j-V j) := by
      dsimp [B]
      ring
    rw [he]
    simpa only [S,W,abs_mul,abs_of_nonneg (hb j)] using (abs_add_le
      ((fit.garch j i-truth.garch j i)*V j) (fit.garch j i*(U j-V j)))
  have hd : fit.variance t i-truth.variance t i =
      ((fit.intercept i-truth.intercept i)+∑ j, A j)+∑ j, B j := by
    rw [hfit i,htrue i]
    simp only [A,B,X,Y,U,V,Finset.sum_sub_distrib]
    ring
  rw [hd]
  have hA' : |∑ j, A j| ≤ ∑ j, R j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hA j)
  have hB' : |∑ j, B j| ≤ (∑ j, S j)+(∑ j, W j) := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hB j)
  let J := fit.intercept i-truth.intercept i
  have hJ := (abs_add_le J (∑ j, A j)).trans (add_le_add le_rfl hA')
  have ht := (abs_add_le (J + ∑ j, A j) (∑ j, B j)).trans (add_le_add hJ hB')
  simpa only [add_assoc,marginalStepError,R,S,W,X,Y,U,V] using ht

/-- A scalar geometric envelope for a nonnegative forcing sequence. -/
def marginalErrorEnvelope (ρ K : ℝ) (forcing : ℕ → ℝ) : ℕ → ℝ
  | 0 => K
  | n+1 => ρ*marginalErrorEnvelope ρ K forcing n + forcing (n+1)

theorem marginalErrorEnvelope_eq_sum (ρ K : ℝ) (forcing : ℕ → ℝ) (n : ℕ) :
    marginalErrorEnvelope ρ K forcing n =
      ρ^n*K + ∑ s ∈ Finset.range n, ρ^(n-1-s)*forcing (s+1) := by
  induction n with
  | zero => simp [marginalErrorEnvelope]
  | succ n ih =>
    have hs : (∑ s ∈ Finset.range n, ρ^(n-s)*forcing (s+1)) =
        ρ*∑ s ∈ Finset.range n, ρ^(n-1-s)*forcing (s+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      rw [show n-s = (n-1-s)+1 by omega,pow_succ]
      ring
    simp only [marginalErrorEnvelope,ih,pow_succ,Finset.sum_range_succ (n := n),
      Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    rw [hs]
    ring

private theorem marginalEnvelope_discount_lag {ρ K : ℝ} {forcing : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (hF : ∀ n, 0 ≤ forcing n) (n lag : ℕ) (h : lag ≤ n) :
    ρ^lag*marginalErrorEnvelope ρ K forcing (n-lag) ≤ marginalErrorEnvelope ρ K forcing n := by
  induction lag generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show (n+1)-(j+1) = n-j by omega,pow_succ,mul_comm (ρ^j) ρ,mul_assoc,marginalErrorEnvelope]
      exact (mul_le_mul_of_nonneg_left (ih n (by omega)) hρ).trans (le_add_of_nonneg_right (hF _))

/-- A common strict upper bound on the sum of the GARCH weights gives a common
discount, including when the lag order is zero. -/
theorem exists_marginalDiscount (p : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ β : Fin p → ℝ, (∀ j, 0 ≤ β j) → (∑ j, β j) ≤ b →
        (∑ j : Fin p, β j / ρ^(j.val+1)) ≤ 1 := by
  let δ := (1-b)/((p : ℝ)+2)
  let ρ := 1-δ
  have hden : (0 : ℝ) < (p : ℝ)+2 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hb₁) hden
  have hδle : δ ≤ 1/2 := by
    calc
      _ ≤ (1-b)/2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hb₁.le) (by norm_num)
        (le_add_of_nonneg_left (Nat.cast_nonneg p))
      _ ≤ _ := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith
  have hδeq : ((p : ℝ)+2)*δ = 1-b := by
    dsimp [δ]
    field_simp
  have hpow : b ≤ ρ^p := by
    have hBernoulli := one_add_mul_le_pow (a := -δ) (by linarith : (-2 : ℝ) ≤ -δ) p
    change _ ≤ ρ^p at hBernoulli
    nlinarith only [hBernoulli,hδeq,hδ.le]
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro β hβ hsum
  calc
    _ ≤ ∑ j : Fin p, β j / ρ^p := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_left (hβ j) (pow_pos hρ _) (pow_le_pow_of_le_one hρ.le hρ₁.le (by omega))
    _ ≤ 1 := by
      rw [← Finset.sum_div]
      exact (div_le_one (pow_pos hρ _)).2 (hsum.trans hpow)

/-- Finite-order marginal GARCH perturbations inherit a time-local geometric
budget when the fitted lag weights are contractive after discounting.
The initial budget covers all pre-sample conditional variances. -/
theorem marginalVariance_error_le_envelope (fit truth : MarginalGarchInputs d p q) (i : Fin d)
    {ρ K : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hK : 0 ≤ K)
    (ha : ∀ j, 0 ≤ fit.arch j i) (hb : ∀ j, 0 ≤ fit.garch j i)
    (hDiscount : (∑ j : Fin p, fit.garch j i / ρ^(j.val+1)) ≤ 1)
    (hfit : ∀ n : ℕ, 0 < n → fit.HasRecursion n)
    (htrue : ∀ n : ℕ, 0 < n → truth.HasRecursion n)
    (hInitial : ∀ t : ℤ, t ≤ 0 → |fit.variance t i-truth.variance t i| ≤ K) (n : ℕ) :
    |fit.variance n i-truth.variance n i| ≤
      marginalErrorEnvelope ρ K (fun s => marginalStepError fit truth s i) n := by
  let F (s : ℕ) := marginalStepError fit truth s i
  let E := marginalErrorEnvelope ρ K F
  let Δ (s : ℤ) := |fit.variance s i-truth.variance s i|
  have hF (s : ℕ) : 0 ≤ F s := marginalStepError_nonneg fit truth s i ha
  have hE (s : ℕ) : 0 ≤ E s := by
    induction s with
    | zero => exact hK
    | succ s ih => exact add_nonneg (mul_nonneg hρ.le ih) (hF _)
  change Δ n ≤ E n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hInitial 0 le_rfl
    | succ n =>
      have hOne := marginalVariance_error_one_step fit truth (n+1 : ℕ) i
        (hfit _ (by omega)) (htrue _ (by omega)) ha hb
      have hLag (j : Fin p) :
          ρ^(j.val+1)*Δ (garchLagTime (n+1 : ℕ) j) ≤ ρ*E n := by
        by_cases hj : j.val ≤ n
        · have he : garchLagTime (n+1 : ℕ) j = ((n-j.val : ℕ) : ℤ) := by
            unfold garchLagTime
            omega
          rw [he,pow_succ,mul_comm (ρ^j.val) ρ,mul_assoc]
          have hj' := ih (n-j.val) (by omega)
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hj' (pow_nonneg hρ.le _)).trans
              (marginalEnvelope_discount_lag hρ.le hF n j.val hj)) hρ.le
        · have hzero : garchLagTime (n+1 : ℕ) j ≤ 0 := by unfold garchLagTime; omega
          calc
            _ ≤ ρ^(j.val+1)*K := mul_le_mul_of_nonneg_left (hInitial _ hzero) (pow_nonneg hρ.le _)
            _ ≤ ρ^(n+1)*K := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hρ.le hρ₁ (by omega)) hK
            _ ≤ ρ*E n := by
              rw [pow_succ,mul_comm (ρ^n) ρ,mul_assoc]
              apply mul_le_mul_of_nonneg_left _ hρ.le
              simpa only [Nat.sub_self,marginalErrorEnvelope] using
                marginalEnvelope_discount_lag hρ.le hF n n le_rfl
      have hSum : (∑ j : Fin p, fit.garch j i * Δ (garchLagTime (n+1 : ℕ) j)) ≤ ρ*E n := by
        calc
          _ ≤ ∑ j : Fin p, (fit.garch j i / ρ^(j.val+1))*(ρ*E n) := by
            apply Finset.sum_le_sum
            intro j _
            have hp : 0 < ρ^(j.val+1) := pow_pos hρ _
            have hh := mul_le_mul_of_nonneg_left (hLag j) (div_nonneg (hb j) hp.le)
            calc
              _ = (fit.garch j i / ρ^(j.val+1))*(ρ^(j.val+1)*Δ (garchLagTime (n+1 : ℕ) j)) := by
                rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
              _ ≤ _ := hh
          _ ≤ ρ*E n := by
            rw [← Finset.sum_mul]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hDiscount (mul_nonneg hρ.le (hE n))
      change Δ (n+1 : ℕ) ≤ F (n+1) + _ at hOne
      exact hOne.trans ((add_le_add le_rfl hSum).trans_eq (add_comm _ _))

/-- Use a common bound on the forcing at each time, without bounding its
maximum over the entire sample. The usual strict lag-weight condition
supplies one geometric discount for all marginals. -/
theorem marginalVariance_norm_error_le (fit truth : MarginalGarchInputs d p q)
    {b K : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) (hK : 0 ≤ K)
    (ha : ∀ j i, 0 ≤ fit.arch j i) (hβ : ∀ j i, 0 ≤ fit.garch j i)
    (hSum : ∀ i, (∑ j, fit.garch j i) ≤ b)
    (hfit : ∀ n : ℕ, 0 < n → fit.HasRecursion n)
    (htrue : ∀ n : ℕ, 0 < n → truth.HasRecursion n)
    (hInitial : ∀ t : ℤ, t ≤ 0 → ∀ i, |fit.variance t i-truth.variance t i| ≤ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (F : ℕ → ℝ),
      (∀ n, 0 ≤ F n) → (∀ (n : ℕ) i, marginalStepError fit truth n i ≤ F n) → ∀ n : ℕ,
      ‖fit.variance n-truth.variance n‖ ≤ marginalErrorEnvelope ρ K F n := by
  obtain ⟨ρ,hρ,hρ₁,hDisc⟩ := exists_marginalDiscount p hb hb₁
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro F hF hForcing n
  have hEnv (s : ℕ) : 0 ≤ marginalErrorEnvelope ρ K F s := by
    induction s with
    | zero => exact hK
    | succ s ih => exact add_nonneg (mul_nonneg hρ.le ih) (hF _)
  apply (pi_norm_le_iff_of_nonneg (hEnv n)).2
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  refine (marginalVariance_error_le_envelope fit truth i hρ hρ₁.le hK (fun j => ha j i)
    (fun j => hβ j i) (hDisc _ (fun j => hβ j i) (hSum i)) hfit htrue
    (fun t ht => hInitial t ht i) n).trans ?_
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_le_add (mul_le_mul_of_nonneg_left ih hρ.le) (hForcing (n+1) i)

/-- Nonnegative recursions preserve the intercept as a variance floor.
This also covers any finite sequence of pre-sample variances. -/
theorem marginalVariance_ge_intercept (g : MarginalGarchInputs d p q) (i : Fin d)
    (hInt : 0 ≤ g.intercept i) (ha : ∀ j, 0 ≤ g.arch j i) (hb : ∀ j, 0 ≤ g.garch j i)
    (hRec : ∀ n : ℕ, 0 < n → g.HasRecursion n)
    (hInitial : ∀ t : ℤ, t ≤ 0 → 0 ≤ g.variance t i) (n : ℕ) (hn : 0 < n) :
    g.intercept i ≤ g.variance n i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hRec n hn i]
    have hArch : 0 ≤ ∑ j : Fin q, g.arch j i * (g.data (garchLagTime (n : ℤ) j) i)^2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _)
    have hGarch : 0 ≤ ∑ j : Fin p, g.garch j i * g.variance (garchLagTime (n : ℤ) j) i := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (hb j)
      let time := garchLagTime (n : ℤ) j
      change 0 ≤ g.variance time i
      by_cases ht : time ≤ 0
      · exact hInitial time ht
      · have hlt : time < (n : ℤ) := by dsimp [time,garchLagTime]; omega
        have he : ((time.toNat : ℕ) : ℤ) = time := Int.toNat_of_nonneg (by omega)
        rw [← he]
        exact hInt.trans (ih time.toNat (by omega) (by omega))
    linarith only [hArch,hGarch]

end
end PoetFormal.DCC
