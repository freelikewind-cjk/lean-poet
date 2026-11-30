import PoetFormal.DCCForecastSeparation

/-! The finite-history transition law underlying the DCC sign model.
Older lags are moved into the uniform reset component. -/

open scoped BigOperators Matrix

namespace PoetFormal.DCC

noncomputable section

abbrev SignState (N : ℕ) := Fin N → Bool

def signVector {N : ℕ} (u : SignState N) (i : Fin N) : ℝ :=
  if u i then 1 else -1

def opposite {N : ℕ} (u : SignState N) : SignState N := fun i => !u i

theorem signVector_sq {N : ℕ} (u : SignState N) (i : Fin N) :
    signVector u i ^ 2 = 1 := by
  cases h : u i <;> norm_num [signVector, h]

theorem signVector_opposite {N : ℕ} (u : SignState N) (i : Fin N) :
    signVector (opposite u) i = -signVector u i := by
  cases h : u i <;> norm_num [signVector, opposite, h]

private def flip {N : ℕ} (i : Fin N) (u : SignState N) : SignState N :=
  fun j => if j = i then !u j else u j

private def flipPerm {N : ℕ} (i : Fin N) : Equiv.Perm (SignState N) where
  toFun := flip i
  invFun := flip i
  left_inv := fun u => by ext j; by_cases h : j = i <;> simp [flip, h]
  right_inv := fun u => by ext j; by_cases h : j = i <;> simp [flip, h]

private theorem flip_own {N : ℕ} (u : SignState N) (i : Fin N) :
    signVector (flipPerm i u) i = -signVector u i := by
  cases h : u i <;> norm_num [signVector, flipPerm, flip, h]

private theorem flip_other {N : ℕ} (u : SignState N) {i j : Fin N} (h : j ≠ i) :
    signVector (flipPerm i u) j = signVector u j := by
  simp [signVector, flipPerm, flip, h]

def uniformReset {N : ℕ} (g : SignState N → ℝ) : ℝ :=
  (∑ u, g u) / Fintype.card (SignState N)

theorem uniformReset_one (N : ℕ) : uniformReset (N := N) (fun _ => 1) = 1 := by
  simp [uniformReset]

theorem uniformReset_mean {N : ℕ} (i : Fin N) :
    uniformReset (fun u => signVector u i) = 0 := by
  have h := Equiv.sum_comp (flipPerm i) (fun u => signVector u i)
  simp only [flip_own, Finset.sum_neg_distrib] at h
  have hs : (∑ u, signVector u i) = 0 := by linarith
  simp [uniformReset, hs]

theorem uniformReset_second {N : ℕ} (i j : Fin N) :
    uniformReset (fun u => signVector u i * signVector u j) =
      (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  by_cases eq : j = i
  · subst j
    simp only [← pow_two, signVector_sq, Matrix.one_apply_eq]
    exact uniformReset_one N
  · have h := Equiv.sum_comp (flipPerm i) (fun u => signVector u i * signVector u j)
    simp only [flip_own, flip_other _ eq, neg_mul, Finset.sum_neg_distrib] at h
    have hz : (∑ u, signVector u i * signVector u j) = 0 := by linarith
    simp [uniformReset, hz, Ne.symm eq]

/-- Expectation in the transition law with T available lags, with copy
probability a times the geometric lag weight, followed by a global sign. -/
def finiteKernelExpectation {N : ℕ} (a : ℝ) (history : ℕ → SignState N) (T : ℕ)
    (g : SignState N → ℝ) : ℝ :=
  (1 - a * ∑ k ∈ Finset.range T, (1/4 : ℝ)^k) * uniformReset g +
    a * ∑ k ∈ Finset.range T, (1/4 : ℝ)^k * (g (history k) + g (opposite (history k))) / 2

theorem finiteKernelExpectation_one {N : ℕ} (a : ℝ) (history : ℕ → SignState N) (T : ℕ) :
    finiteKernelExpectation a history T (fun _ => 1) = 1 := by
  norm_num [finiteKernelExpectation, uniformReset_one]

theorem finiteKernelExpectation_nonneg {N : ℕ} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/4)
    (history : ℕ → SignState N) (T : ℕ) (g : SignState N → ℝ) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ finiteKernelExpectation a history T g := by
  have hs (m : ℕ) : (∑ k ∈ Finset.range m, (1/4 : ℝ)^k) ≤ 4/3 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ, ← Finset.sum_mul]
      linarith
  have hmass : 0 ≤ 1 - a * ∑ k ∈ Finset.range T, (1/4 : ℝ)^k := by
    linarith [mul_le_mul_of_nonneg_left (hs T) ha₀]
  unfold finiteKernelExpectation uniformReset
  exact add_nonneg (mul_nonneg hmass (div_nonneg (Finset.sum_nonneg fun u _ => hg u) (by positivity)))
    (mul_nonneg ha₀ (Finset.sum_nonneg fun k _ =>
      div_nonneg (mul_nonneg (pow_nonneg (by norm_num) k) (add_nonneg (hg _) (hg _))) (by norm_num)))

theorem finiteKernel_mean {N : ℕ} (a : ℝ) (history : ℕ → SignState N) (T : ℕ) (i : Fin N) :
    finiteKernelExpectation a history T (fun u => signVector u i) = 0 := by
  simp [finiteKernelExpectation, uniformReset_mean, signVector_opposite]

theorem finiteKernel_covariance {N : ℕ} (a : ℝ) (history : ℕ → SignState N) (T : ℕ)
    (i j : Fin N) :
    finiteKernelExpectation a history T (fun u => signVector u i * signVector u j) =
      truncatedForecast a (fun k => signVector (history k)) T i j := by
  have hcopy (k : ℕ) : (1/4 : ℝ)^k *
      (signVector (history k) i * signVector (history k) j +
        signVector (opposite (history k)) i * signVector (opposite (history k)) j) / 2 =
      (1/4 : ℝ)^k * (signVector (history k) i * signVector (history k) j) := by
    rw [signVector_opposite, signVector_opposite]
    ring
  simp only [finiteKernelExpectation, uniformReset_second, hcopy,
    truncatedForecast, truncatedResponse, lagMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end

end PoetFormal.DCC
