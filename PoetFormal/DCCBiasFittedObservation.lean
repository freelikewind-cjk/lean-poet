import PoetFormal.DCCBiasFittedRisk

/-! The marginal filters, adaptive target, and terminal forecast are functions
of the observed finite window once the other fitted inputs are supplied. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

private theorem dccResidualBlock_terminal_congr {n : ℕ} (g g' : MarginalGarchInputs 2 1 1)
    (a b c rate : ℝ) (initial : Matrix (Fin 2) (Fin 2) ℝ)
    (hShock : ∀ t : ℕ, t ≤ n → standardizedMarginalShock g (t : ℤ) =
      standardizedMarginalShock g' (t : ℤ))
    (hScale : g.stdev (↑(n+1) : ℤ) = g'.stdev (↑(n+1) : ℤ)) :
    (dccBlockFromGarch g a b (standardizedResidualTarget g n c rate) initial).covariance (n+1) =
    (dccBlockFromGarch g' a b (standardizedResidualTarget g' n c rate) initial).covariance (n+1) := by
  have hSample : standardizedShockSample g n = standardizedShockSample g' n := by
    funext k
    simpa only [standardizedShockSample,Nat.cast_succ] using hShock (k.val+1) (by omega)
  have hTarget : standardizedResidualTarget g n c rate = standardizedResidualTarget g' n c rate := by
    simp only [standardizedResidualTarget,standardizedShockTarget,hSample]
  let F := dccBlockFromGarch g a b (standardizedResidualTarget g n c rate) initial
  let F' := dccBlockFromGarch g' a b (standardizedResidualTarget g' n c rate) initial
  have hState (t : ℕ) (ht : t ≤ n+1) : rawState F.inputs t = rawState F'.inputs t := by
    induction t with
    | zero => rfl
    | succ k ih =>
      have hS : F.inputs.shock k = F'.inputs.shock k := hShock k (by omega)
      have hT : F.inputs.target = F'.inputs.target := hTarget
      change (1-a-b) • F.inputs.target+a • Matrix.vecMulVec (F.inputs.shock k) (F.inputs.shock k)+
          b • rawState F.inputs k =
        (1-a-b) • F'.inputs.target+a • Matrix.vecMulVec (F'.inputs.shock k) (F'.inputs.shock k)+
          b • rawState F'.inputs k
      rw [hT,hS,ih (by omega)]
  change conditionalCovariance (g.stdev (↑(n+1) : ℤ)) (rawState F.inputs (n+1)) =
    conditionalCovariance (g'.stdev (↑(n+1) : ℤ)) (rawState F'.inputs (n+1))
  exact congrArg₂ conditionalCovariance hScale (hState (n+1) le_rfl)

private theorem fittedGarch_variance_congr (θ : Fin 2 → MarginalQmlParam) (n : ℕ) (ω ω' : SeedPath 3)
    (hData : ∀ (i : Fin 2) (k : ℕ), k < n →
      biasVaryingReturn ((k : ℤ)+1) ω i = biasVaryingReturn ((k : ℤ)+1) ω' i)
    (k : ℕ) (hk : k ≤ n) (i : Fin 2) :
    (biasSampleFittedGarchInput θ ω).variance ((k : ℤ)+1) i =
      (biasSampleFittedGarchInput θ ω').variance ((k : ℤ)+1) i :=
  (biasSampleFittedGarchInput_variance_succ θ ω k i).trans
    ((marginalQmlVariance_depends_on_prefix (θ i) n (hData i) k hk).trans
      (biasSampleFittedGarchInput_variance_succ θ ω' k i).symm)

private theorem fittedGarch_shock_congr (θ : Fin 2 → MarginalQmlParam) (n : ℕ) (ω ω' : SeedPath 3)
    (hData : ∀ (i : Fin 2) (k : ℕ), k < n →
      biasVaryingReturn ((k : ℤ)+1) ω i = biasVaryingReturn ((k : ℤ)+1) ω' i)
    (t : ℕ) (ht : t ≤ n) :
    standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ) =
      standardizedMarginalShock (biasSampleFittedGarchInput θ ω') (t : ℤ) := by
  funext i
  cases t with
  | zero =>
    simp only [Nat.cast_zero,standardizedMarginalShock,MarginalGarchInputs.stdev,
      biasSampleFittedGarchInput,lt_irrefl,ite_false]
  | succ k =>
    rw [Nat.cast_succ]
    have hp : (0 : ℤ) < (k : ℤ)+1 := by omega
    change (if 0 < (k : ℤ)+1 then biasVaryingReturn ((k : ℤ)+1) ω i else 0) /
        Real.sqrt ((biasSampleFittedGarchInput θ ω).variance ((k : ℤ)+1) i) =
      (if 0 < (k : ℤ)+1 then biasVaryingReturn ((k : ℤ)+1) ω' i else 0) /
        Real.sqrt ((biasSampleFittedGarchInput θ ω').variance ((k : ℤ)+1) i)
    rw [ite_eq_left hp,ite_eq_left hp]
    exact congrArg₂ (· / ·) (hData i k (by omega))
      (congrArg Real.sqrt (fittedGarch_variance_congr θ n ω ω' hData k (by omega) i))

private theorem fittedGarch_stdev_congr (θ : Fin 2 → MarginalQmlParam) (n : ℕ) (ω ω' : SeedPath 3)
    (hData : ∀ (i : Fin 2) (k : ℕ), k < n →
      biasVaryingReturn ((k : ℤ)+1) ω i = biasVaryingReturn ((k : ℤ)+1) ω' i) :
    (biasSampleFittedGarchInput θ ω).stdev (↑(n+1) : ℤ) =
      (biasSampleFittedGarchInput θ ω').stdev (↑(n+1) : ℤ) := by
  rw [Nat.cast_succ]
  exact funext fun i => congrArg Real.sqrt (fittedGarch_variance_congr θ n ω ω' hData n le_rfl i)

/-- The fitted forecast uses periods 1 through n. Its fitted standard
deviations at n+1 do not use the returns at n+1. -/
theorem biasSampleFittedDccBlock_terminal_depends_on_sample (fit : BiasMarginalFit)
    (n : ℕ) (ω ω' : SeedPath 3) (a b c rate : ℝ) (initial : Matrix (Fin 2) (Fin 2) ℝ)
    (hData : ∀ (i : Fin 2) (k : ℕ), k < n →
      biasVaryingReturn ((k : ℤ)+1) ω i = biasVaryingReturn ((k : ℤ)+1) ω' i) :
    (biasSampleFittedDccBlock n (biasSampleFittedMarginalParameters fit n ω) ω
      a b c rate initial).covariance (n+1) =
    (biasSampleFittedDccBlock n (biasSampleFittedMarginalParameters fit n ω') ω'
      a b c rate initial).covariance (n+1) := by
  let θ := biasSampleFittedMarginalParameters fit n ω
  have hθ : θ = biasSampleFittedMarginalParameters fit n ω' := by
    funext i
    apply congrArg (fit i n)
    exact funext fun k => hData i k.val k.isLt
  have h := dccResidualBlock_terminal_congr (biasSampleFittedGarchInput θ ω)
    (biasSampleFittedGarchInput θ ω') a b c rate initial
    (fittedGarch_shock_congr θ n ω ω' hData) (fittedGarch_stdev_congr θ n ω ω' hData)
  exact h.trans (congrArg (fun β => (biasSampleFittedDccBlock n β ω' a b c rate initial).covariance (n+1)) hθ)

end
end PoetFormal.DCC
