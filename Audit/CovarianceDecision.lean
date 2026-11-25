import PoetFormal.DecisionRisk

open MeasureTheory ProbabilityTheory Real PoetFormal
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

#print axioms PoetFormal.sampleMean_add
#print axioms PoetFormal.centered_energy_le
#print axioms PoetFormal.sampleCovariance_perturbation
#print axioms PoetFormal.noisy_sampleCovariance_entry_bound
#print axioms PoetFormal.noisy_threshold_covariance_confidence
#print axioms PoetFormal.gaussian_noisy_threshold_covariance_confidence
#print axioms PoetFormal.quadratic_risk_error
#print axioms PoetFormal.approximate_minimizer_excess
#print axioms PoetFormal.exists_quadraticRisk_minimizer
#print axioms PoetFormal.noisy_decision_excess_confidence

-- Zero observational error reduces the radius to the clean-sample radius.
example (δ V : ℝ) : noisyEntryRadius δ V 0 = δ := by simp [noisyEntryRadius]

-- A constant error has zero centered energy, despite nonzero raw energy.
example (c : ℝ) : sampleCovariance (fun (_ : Fin 2) (_ : Unit) (_ : Fin 1) => c) () 0 0 = 0 := by
  simp [sampleCovariance, sampleMean]

-- Data-dependent errors can cancel the sample variation. This must not be
-- mistaken for an independent-noise model: X=(0,2), e=(1,-1), Y=(1,1).
example : sampleCovariance (fun t : Fin 2 => fun (_ : Unit) (_ : Fin 1) =>
      if t = 0 then 0 else 2) () 0 0 = 1 := by
  norm_num [sampleCovariance, sampleMean, Fin.sum_univ_two]

example : sampleCovariance
    ((fun t : Fin 2 => fun (_ : Unit) (_ : Fin 1) => if t = 0 then 0 else 2) +
     (fun t : Fin 2 => fun (_ : Unit) (_ : Fin 1) => if t = 0 then 1 else -1)) () 0 0 = 0 := by
  norm_num [sampleCovariance, sampleMean, Fin.sum_univ_two]

-- Even an indefinite/negative estimate has an attained minimum on a compact set.
example : ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      quadraticRisk (-1 : Matrix (Fin 2) (Fin 2) ℝ) w ≤ quadraticRisk (-1) v := by
  apply exists_quadraticRisk_minimizer _ (isCompact_closedBall _ _)
  exact ⟨0, by simp⟩

-- Exact optimization is the tau=0 case, with no PSD assumption on B.
example {A B : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    {x y : EuclideanSpace ℝ (Fin 2)} (he : ‖B - A‖ ≤ ε) (hε : 0 ≤ ε)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hb : quadraticRisk B x ≤ quadraticRisk B y)
    (ha : quadraticRisk A y ≤ quadraticRisk A x) :
    quadraticRisk A x - quadraticRisk A y ≤ 2 * ε := by
  have h := approximate_minimizer_excess he hε (by norm_num : (0 : ℝ) ≤ 1)
    hx hy (τ := 0) (by simpa using hb) ha
  simpa using h.2
