import PoetFormal.Residual

open scoped BigOperators

noncomputable section
namespace PoetFormal

variable {Ω ι : Type*} {n : ℕ}

def sampleMean (X : Fin n → Ω → ι → ℝ) (ω : Ω) (i : ι) : ℝ :=
  (∑ t, X t ω i) / (n : ℝ)

def sampleSecondMoment (X : Fin n → Ω → ι → ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  fun i j => (∑ t, X t ω i * X t ω j) / (n : ℝ)

/-- The sample covariance is defined by subtracting the empirical mean from
each observation, with normalization n (not the unbiased normalization n−1). -/
def sampleCovariance (X : Fin n → Ω → ι → ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  fun i j => (∑ t, (X t ω i - sampleMean X ω i) *
    (X t ω j - sampleMean X ω j)) / (n : ℝ)

theorem sampleSecondMoment_symmetric (X : Fin n → Ω → ι → ℝ) (ω : Ω) (i j : ι) :
    sampleSecondMoment X ω i j = sampleSecondMoment X ω j i := by
  simp only [sampleSecondMoment, mul_comm]

theorem sampleCovariance_symmetric (X : Fin n → Ω → ι → ℝ) (ω : Ω) (i j : ι) :
    sampleCovariance X ω i j = sampleCovariance X ω j i := by
  simp only [sampleCovariance, mul_comm]

theorem sampleCovariance_eq (hn : 0 < n) (X : Fin n → Ω → ι → ℝ)
    (ω : Ω) (i j : ι) :
    sampleCovariance X ω i j = sampleSecondMoment X ω i j -
      sampleMean X ω i * sampleMean X ω j := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [sampleCovariance, sampleSecondMoment, sampleMean, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Centering changes an entry by at most the product of the mean errors. -/
theorem sampleCovariance_entry_bound (hn : 0 < n)
    (X : Fin n → Ω → ι → ℝ) (ω : Ω) (Sigma : Matrix ι ι ℝ) (i j : ι)
    {r s : ℝ} (hs : 0 ≤ s)
    (hr : |sampleSecondMoment X ω i j - Sigma i j| ≤ r)
    (hi : |sampleMean X ω i| ≤ s) (hj : |sampleMean X ω j| ≤ s) :
    |sampleCovariance X ω i j - Sigma i j| ≤ r + s ^ 2 := by
  rw [sampleCovariance_eq hn]
  calc
    |sampleSecondMoment X ω i j - sampleMean X ω i * sampleMean X ω j - Sigma i j|
        = |(sampleSecondMoment X ω i j - Sigma i j) -
            sampleMean X ω i * sampleMean X ω j| := by congr 1; ring
    _ ≤ |sampleSecondMoment X ω i j - Sigma i j| +
        |sampleMean X ω i * sampleMean X ω j| := abs_sub _ _
    _ ≤ r + s ^ 2 := by
      rw [abs_mul, pow_two]
      exact add_le_add hr (mul_le_mul hi hj (abs_nonneg _) hs)

end PoetFormal
