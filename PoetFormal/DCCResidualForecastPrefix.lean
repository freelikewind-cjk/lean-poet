import PoetFormal.DCCExtractedResidualPath
import PoetFormal.DCCCorrelationSample

/-! All quantities evaluated at the time of an initialized one-step
forecast can be computed from the observed residual sample. -/

open scoped BigOperators Matrix

namespace PoetFormal.DCC

noncomputable section

theorem rawState_eq_of_sample_eq {p : ℕ} (d e : DCCInputs p) (n : ℕ)
    (ha : d.a = e.a) (hb : d.b = e.b) (hS : d.target = e.target) (hi : d.initial = e.initial)
    (hShock : ∀ t ≤ n, d.shock t = e.shock t) (t : ℕ) (ht : t ≤ n+1) :
    rawState d t = rawState e t := by
  induction t with
  | zero => exact hi
  | succ t ih =>
    have htn : t ≤ n := by omega
    simp only [rawState,ha,hb,hS,hShock t htn,ih (by omega)]

theorem initializedCorrelationLoss_eq_of_sample_eq (d e : DCCInputs 2) (n : ℕ)
    (hRaw : ∀ t ≤ n, rawState d t = rawState e t)
    (hShock : ∀ t ≤ n, d.shock t = e.shock t) :
    initializedCorrelationLoss d n = initializedCorrelationLoss e n := by
  unfold initializedCorrelationLoss
  apply congrArg (fun u : ℝ => (n : ℝ)⁻¹*u)
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.val+1 ≤ n := Nat.succ_le_of_lt s.isLt
  rw [hRaw _ hs,hShock _ hs]

theorem initializedResidualVariance_eq_of_sample_eq (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ}
    (h : ∀ j : ℕ, j < n → x ((j : ℤ)+1) = y ((j : ℤ)+1))
    (k : ℕ) (hk : k ≤ n) :
    (initializedResidualGarchInput θ x).variance ((k : ℤ)+1) =
      (initializedResidualGarchInput θ y).variance ((k : ℤ)+1) := by
  funext i
  have hp : (0 : ℤ) < (k : ℤ)+1 := by omega
  simp only [initializedResidualGarchInput,hp,ite_true,add_sub_cancel_right,Int.toNat_natCast]
  exact marginalQmlVariance_depends_on_prefix (θ i) n (fun j hj => congrFun (h j hj) i) k hk

theorem initializedResidualShock_eq_of_sample_eq (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ}
    (h : ∀ j : ℕ, j < n → x ((j : ℤ)+1) = y ((j : ℤ)+1))
    (t : ℕ) (ht : t ≤ n) :
    standardizedMarginalShock (initializedResidualGarchInput θ x) (t : ℤ) =
      standardizedMarginalShock (initializedResidualGarchInput θ y) (t : ℤ) := by
  rcases t with _ | k
  · funext i
    simp only [Nat.cast_zero,standardizedMarginalShock,initializedResidualGarchInput,
      MarginalGarchInputs.stdev,lt_irrefl,ite_false,zero_div]
  · rw [Nat.cast_succ]
    have hp : (0 : ℤ) < (k : ℤ)+1 := by omega
    let g := initializedResidualGarchInput θ x
    let v := initializedResidualGarchInput θ y
    funext i
    have hd := congrFun (h k (by omega)) i
    have hv : g.variance ((k : ℤ)+1) i = v.variance ((k : ℤ)+1) i :=
      congrFun (initializedResidualVariance_eq_of_sample_eq θ h k (by omega)) i
    have hData : g.data ((k : ℤ)+1) i = v.data ((k : ℤ)+1) i := by
      simpa only [g,v,initializedResidualGarchInput,hp,ite_true] using hd
    change standardizedMarginalShock g ((k : ℤ)+1) i = standardizedMarginalShock v ((k : ℤ)+1) i
    simp only [standardizedMarginalShock,MarginalGarchInputs.stdev,hData,hv]

theorem standardizedResidualTarget_eq_of_sample_eq (g v : MarginalGarchInputs 2 1 1) (n : ℕ)
    (hShock : ∀ t : ℕ, t ≤ n →
      standardizedMarginalShock g (t : ℤ) = standardizedMarginalShock v (t : ℤ))
    (c rate : ℝ) :
    standardizedResidualTarget g n c rate = standardizedResidualTarget v n c rate := by
  have hSample : standardizedShockSample g n = standardizedShockSample v n := by
    funext s
    simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using
      hShock (s.val+1) (Nat.succ_le_of_lt s.isLt)
  simp only [standardizedResidualTarget,standardizedShockTarget,hSample]

end
end PoetFormal.DCC
