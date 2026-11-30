import PoetFormal.DCCSampleLaw

/-! Two parameters separated at order T⁻¹/² have close stationary sample laws,
uniformly in the number of coordinates. -/

open MeasureTheory

namespace PoetFormal.DCC

noncomputable section

def lowerBoundCenter : CopyParameter := ⟨3/16, by constructor <;> norm_num⟩

def lowerBoundAlternative (T : ℕ) (hT : 0 < T) : CopyParameter :=
  ⟨3/16 + (1/1024 : ℝ) / Real.sqrt T, by
    have h : (1 : ℝ) ≤ Real.sqrt T := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ T by exact_mod_cast hT)
    have hx : 0 ≤ (1/1024 : ℝ) / Real.sqrt T := by positivity
    have hy : (1/1024 : ℝ) / Real.sqrt T ≤ 1/1024 :=
      div_le_self (by norm_num) h
    constructor <;> linarith⟩

theorem lowerBoundAlternative_sub (T : ℕ) (hT : 0 < T) :
    (lowerBoundAlternative T hT : ℝ) - (lowerBoundCenter : ℝ) = (1/1024 : ℝ) / Real.sqrt T := by
  simp [lowerBoundAlternative, lowerBoundCenter]

private theorem restartSequence_le {m : ℕ} (hm : 20 ≤ m) :
    (4/3 : ℝ) * ((m : ℝ)+1)^4 * (1/3)^m ≤ 1/32 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hle ih =>
    have hm : (20 : ℝ) ≤ m := by exact_mod_cast hle
    have hp : ((m : ℝ)+2)^4 ≤ ((5/4 : ℝ) * ((m : ℝ)+1))^4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hstep : ((m : ℝ)+2)^4 / 3 ≤ ((m : ℝ)+1)^4 := by
      rw [mul_pow] at hp
      norm_num at hp
      linarith [pow_nonneg (show 0 ≤ (m : ℝ)+1 by positivity) 4]
    rw [Nat.cast_succ, show (m : ℝ)+1+1 = (m : ℝ)+2 by ring, pow_succ]
    calc
      _ = (4/3 : ℝ) * (((m : ℝ)+2)^4 / 3) * (1/3)^m := by ring
      _ ≤ (4/3 : ℝ) * ((m : ℝ)+1)^4 * (1/3)^m := by gcongr
      _ ≤ _ := ih

private theorem restartError_le {T : ℕ} (hT : 400 ≤ T) (a : CopyParameter) :
    let m := T.sqrt
    (T : ℝ) * ((1/3 : ℝ)^m + (m*m+1 : ℕ) * copyProbability a * (1/4 : ℝ)^m) ≤ 1/32 := by
  let m := T.sqrt
  have hm : 20 ≤ m := Nat.le_sqrt'.mpr (by norm_num; exact hT)
  have ht : (T : ℝ) ≤ ((m : ℝ)+1)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' T).le
  have hw : ((m*m+1 : ℕ) : ℝ) ≤ ((m : ℝ)+1)^2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hq : (1/4 : ℝ)^m ≤ (1/3 : ℝ)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have ha0 : 0 ≤ copyProbability a := le_trans (by norm_num) (copyProbability_mem_Icc a).1
  have hx : (1 : ℝ) ≤ ((m : ℝ)+1)^2 := by
    nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
  have hc : (T : ℝ) ≤ ((m : ℝ)+1)^4 := by
    calc
      _ ≤ ((m : ℝ)+1)^2 := ht
      _ ≤ ((m : ℝ)+1)^2 * ((m : ℝ)+1)^2 := le_mul_of_one_le_right (by positivity) hx
      _ = _ := by ring
  dsimp only
  change (T : ℝ) * ((1/3 : ℝ)^m + (m*m+1 : ℕ) * copyProbability a * (1/4 : ℝ)^m) ≤ _
  calc
    _ = (T : ℝ) * (1/3 : ℝ)^m +
          ((T : ℝ) * (m*m+1 : ℕ)) * copyProbability a * (1/4 : ℝ)^m := by ring
    _ ≤ ((m : ℝ)+1)^4 * (1/3 : ℝ)^m +
          (((m : ℝ)+1)^2 * ((m : ℝ)+1)^2) * (1/3) * (1/3 : ℝ)^m := by
      gcongr
      exact (copyProbability_mem_Icc a).2
    _ = (4/3 : ℝ) * ((m : ℝ)+1)^4 * (1/3)^m := by ring
    _ ≤ _ := restartSequence_le hm

private theorem localSeedMoment_le {T : ℕ} (hT : 0 < T) :
    let a₀ := lowerBoundCenter
    let a₁ := lowerBoundAlternative T hT
    let m := T.sqrt
    Real.sqrt ((1 + (copyProbability a₁ - copyProbability a₀)^2 /
        (copyProbability a₀ * (1-copyProbability a₀)))^(T+m*m+1) - 1) ≤ 1/16 := by
  let a₀ := lowerBoundCenter
  let a₁ := lowerBoundAlternative T hT
  let m := T.sqrt
  let k := T+m*m+1
  let x := (copyProbability a₁ - copyProbability a₀)^2 / (copyProbability a₀ * (1-copyProbability a₀))
  have hp : copyProbability a₀ = 1/4 := by norm_num [a₀, copyProbability, lowerBoundCenter]
  have hd : copyProbability a₁ - copyProbability a₀ =
      (4/3 : ℝ) * ((1/1024 : ℝ) / Real.sqrt T) := by
    rw [← lowerBoundAlternative_sub T hT]
    simp only [copyProbability, a₁, a₀]
    ring
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hx : x = (256/27 : ℝ) * (1/1024)^2 / (T : ℝ) := by
    dsimp [x]
    rw [hd, hp, mul_pow]
    simp only [div_pow, Real.sq_sqrt hT'.le]
    ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hk : (k : ℝ) ≤ 3*(T : ℝ) := by
    have hm : m*m ≤ T := Nat.sqrt_le T
    have hk' : k ≤ 3*T := by dsimp [k]; omega
    exact_mod_cast hk'
  have hsmall : (k : ℝ)*x ≤ 1/1024 := by
    calc
      _ ≤ 3*(T : ℝ)*x := mul_le_mul_of_nonneg_right hk hx0
      _ ≤ _ := by rw [hx]; field_simp [hT'.ne']; linarith
  have hpow : (1+x)^k ≤ 1024/1023 := by
    calc
      _ ≤ (Real.exp x)^k := pow_le_pow_left₀ (by positivity) (by
        simpa only [add_comm] using Real.add_one_le_exp x) k
      _ = Real.exp ((k : ℝ)*x) := (Real.exp_nat_mul x k).symm
      _ ≤ Real.exp (1/1024) := Real.exp_le_exp.mpr hsmall
      _ ≤ _ := by
        have h := Real.exp_bound_div_one_sub_of_interval (x := (1/1024 : ℝ)) (by norm_num) (by norm_num)
        convert h using 1
        norm_num
  change Real.sqrt ((1+x)^k - 1) ≤ _
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1/16 by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem stationaryCopySampleLaw_localAlternatives_eventGap_le {N T : ℕ} (hT : 400 ≤ T)
    {E : Set (Fin T → SignState N)} (hE : MeasurableSet E) :
    let a₁ := lowerBoundAlternative T (by omega)
    |(stationaryCopySampleLaw N T a₁).real E -
      (stationaryCopySampleLaw N T lowerBoundCenter).real E| ≤ 1/8 := by
  let a₁ := lowerBoundAlternative T (by omega)
  let m := T.sqrt
  have h := stationaryCopySampleLaw_eventGap_le lowerBoundCenter a₁ m m
    (0, false, fun _ => false) hE
  exact h.trans (by linarith [restartError_le hT a₁, restartError_le hT lowerBoundCenter,
    localSeedMoment_le (T := T) (by omega)])

end

end PoetFormal.DCC
