import PoetFormal.TernaryFactorMoments
import PoetFormal.PrecisionSpectrum

/-! A complete, nonzero primitive POET source instance in arbitrary positive
dimensions. Independent latent coordinates produce densely correlated data. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
namespace PoetFormal.TernaryFactorProcess
noncomputable section

def parameters : FactorSourceParameters where
  C := 1
  N := 1
  bf := 4
  rf := 1
  bu := 4
  ru := 1
  c := 1
  r := 1
  d := 1 / 4
  M := 27
  MW := 4
  hC := by norm_num
  hN := by norm_num
  hbf := by norm_num
  hrf := by norm_num
  hbu := by norm_num
  hru := by norm_num
  hc := by norm_num
  hr := by norm_num
  hd := by norm_num

theorem loading_gram (p : ℕ) :
    (loadings p)ᵀ * loadings p = Matrix.diagonal (fun _ : Fin 1 => (p : ℝ)) := by
  ext i j
  have h : i = j := Subsingleton.elim _ _
  simp [loadings, Matrix.mul_apply, h]

theorem loading_eigenvalue (p : ℕ) (k : Fin 1) :
    orderedMatrixEigenvalues ((loadings p)ᵀ * loadings p) (loadingGram_isHermitian _) k = p := by
  have hpoly : (((loadings p)ᵀ * loadings p).charpoly.roots : Multiset ℝ) = {(p : ℝ)} := by
    rw [loading_gram, Matrix.charpoly_diagonal]
    simp only [Fin.prod_univ_one]
    exact Polynomial.roots_X_sub_C (p : ℝ)
  have hk : orderedMatrixEigenvalues ((loadings p)ᵀ * loadings p) (loadingGram_isHermitian _) k ∈
      (((loadings p)ᵀ * loadings p).charpoly.roots : Multiset ℝ) := by
    rw [orderedMatrixEigenvalues_roots _ (loadingGram_isHermitian _)]
    simpa using (List.mem_ofFn.mpr ⟨k, rfl⟩)
  simpa only [hpoly, Multiset.mem_singleton] using hk

theorem noise_covariance (p : ℕ) :
    processPopulationSecondMoment (law p) (process p) (residual p) = 1 := by
  ext i j
  exact residual_second p 0 i j

theorem noise_row_bound (p : ℕ) (i : Fin p) :
    ∑ j, |processPopulationSecondMoment (law p) (process p) (residual p) i j| = 1 := by
  rw [noise_covariance]
  simp [Matrix.one_apply, apply_ite]

def source (p T : ℕ) (hp : 0 < p) (hT : 0 < T) :
    FixedFactorSource (Path p) (State p) (law p) p T 1 parameters where
  Z := process p
  B := loadings p
  f := factor p
  u := residual p
  hp := hp
  hT := hT
  hKp := by omega
  hKT := by omega
  stationary := stationary p
  measurable_Z := fun t => measurable_pi_apply t
  measurable_f := fun k => measurable_of_countable (factor p k)
  measurable_u := fun i => measurable_of_countable (residual p i)
  mean_u := fun i t => residual_mean p t i
  loading_bound := by intro i k; norm_num [loadings, parameters]
  factor_tail := fun k t z hz => factor_tail p t k z hz
  residual_tail := fun i t z hz => residual_tail p t i z hz
  mixing := by
    intro n hn
    rw [mixing_zero p n hn]
    exact (Real.exp_pos _).le
  factor_moment := fun k l => factor_second p 0 k l
  cross_moment := fun k i => factor_residual_second p 0 k i
  strong_factor := by intro k; rw [loading_eigenvalue]; norm_num [parameters]
  noise_row_bound := fun i => (noise_row_bound p i).le
  integrable_fluctuation := normalized_fluctuation_integrable p T
  fluctuation_moment := normalized_fluctuation_moment p T hp
  integrable_loading_noise := normalized_loading_integrable p T
  loading_noise_moment := normalized_loading_moment p T hp

theorem source_factor_mean (p T : ℕ) (hp : 0 < p) (hT : 0 < T) (k : Fin 1) :
    (∫ ω, (source p T hp hT).f k ((source p T hp hT).Z 0 ω) ∂law p) = 0 :=
  factor_mean p 0 k

theorem noise_coercive (p : ℕ) :
    Coercive (processPopulationSecondMoment (law p) (process p) (residual p)) 1 := by
  rw [noise_covariance, ← Matrix.diagonal_one]
  exact coercive_diagonal _ (fun _ => le_rfl)

theorem product_variance_lower (p : ℕ) (i j : Fin p) :
    1 ≤ variance (fun ω => residual p i (process p 0 ω) * residual p j (process p 0 ω)) (law p) := by
  rw [residual_product_variance]
  split_ifs <;> norm_num

theorem dense_population_entry (p : ℕ) (i j : Fin p) :
    ((loadings p) * (loadings p)ᵀ + processPopulationSecondMoment (law p) (process p) (residual p)) i j =
      if i = j then 2 else 1 := by
  rw [noise_covariance]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, loadings,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
    Matrix.one_apply]
  split_ifs <;> norm_num

end
end PoetFormal.TernaryFactorProcess
