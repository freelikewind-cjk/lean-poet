import PoetFormal.DecisionRisk

open MeasureTheory ProbabilityTheory Real PoetFormal
open scoped BigOperators NNReal Matrix.Norms.L2Operator

noncomputable section
namespace CovarianceDecisionExample

def model (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
instance (n : ℕ) : IsProbabilityMeasure (model n) := by unfold model; infer_instance

-- Different observations are independent. Within each observation, both
-- coordinates are identical nonconstant standard Gaussians (perfect correlation).
def X (n : ℕ) (t : Fin n) (ω : Fin n → ℝ) (_ : Fin 2) : ℝ := ω t
def err (n : ℕ) (t : Fin n) (_ : Fin n → ℝ) (_ : Fin 2) : ℝ :=
  if t.val = 0 then 1 else 0
def sigma : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

theorem coordinate_law (n : ℕ) (t : Fin n) :
    HasLaw (fun ω : Fin n → ℝ => ω t) (gaussianReal 0 1) (model n) :=
  (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) t).hasLaw

theorem independent (n : ℕ) : iIndepFun (X n) (model n) := by
  exact iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (X := fun _ (z : ℝ) (_ : Fin 2) => z) (by intro t; fun_prop)

theorem joint_gaussian (n : ℕ) (t : Fin n) : HasGaussianLaw (X n t) (model n) := by
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    { toLinearMap :=
        { toFun := fun z _ => z
          map_add' := by intro x y; rfl
          map_smul' := by intro c x; rfl }
      cont := by fun_prop }
  have h := (coordinate_law n t).hasGaussianLaw.map_of_measurable
    L (by fun_prop)
  exact h

theorem mean_zero (n : ℕ) (t : Fin n) (i : Fin 2) :
    ∫ ω, X n t ω i ∂model n = 0 := gaussian_mean_zero (coordinate_law n t)

theorem covariance (n : ℕ) (t : Fin n) (i j : Fin 2) :
    ∫ ω, X n t ω i * X n t ω j ∂model n = sigma i j := by
  have hv := (coordinate_law n t).variance_eq
  rw [variance_id_gaussianReal] at hv
  rw [variance_eq_integral (coordinate_law n t).aemeasurable,
    gaussian_mean_zero (coordinate_law n t)] at hv
  simpa [X, sigma, pow_two] using hv

theorem error_budget (n : ℕ) (hn : 0 < n) :
    (model n).real {ω | ∃ i : Fin 2, (1 : ℝ) < (∑ t, err n t ω i ^ 2) / (n : ℝ)} ≤ 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he (ω : Fin n → ℝ) (i : Fin 2) :
      (∑ t, err n t ω i ^ 2) / (n : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hnR).2
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        simp only [err]
        split_ifs <;> norm_num
      _ = _ := by simp
  have hempty : {ω | ∃ i : Fin 2, (1 : ℝ) < (∑ t, err n t ω i ^ 2) / (n : ℝ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
    exact he ω
  rw [hempty]
  simp

-- End-to-end theorem instantiation: distribution, actual covariance,
-- sample independence and a nonzero observation-error budget are all constructed.
theorem full_covariance_example (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u) :
    (model n).real {ω | noisyCovarianceRadius n (2 * sqrt 2) u 1 1 (1/2) 2 <
      ‖sourceThresholdCovariance (X n + err n)
        (2 * noisyEntryRadius (cleanCovarianceRadius n (2 * sqrt 2) u) 1 1) ω - sigma‖} ≤
      12 * exp (-u) := by
  have h := gaussian_noisy_threshold_covariance_confidence hn (X n) (err n) sigma
    (by intro t; unfold X; fun_prop) (by intro t; unfold err; fun_prop)
    (independent n) (joint_gaussian n) (V := 1) (by norm_num)
    (mean_zero n) (covariance n) hu (by norm_num : (0 : ℝ) ≤ 1)
    (by intro i; simp [sigma]) (error_budget n hn)
    (q := (1/2 : ℝ)) (by norm_num) (by norm_num) (m := 2) (by norm_num)
    (by intro i; norm_num [sigma, Fin.sum_univ_two])
  convert h using 1 <;> norm_num

end CovarianceDecisionExample

#print axioms CovarianceDecisionExample.full_covariance_example
