import PoetFormal.FactorSelection

/-!
# Quantitative comparisons for the POET information criterion

These deterministic bounds isolate what source estimates must establish:
positive residual energy, a nonvanishing underfit loss, and an overfit gain
smaller than the penalty. None is asserted here as a stochastic hypothesis
of the final POET theorem. In particular this is not Bai--Ng consistency.
-/

namespace PoetFormal
noncomputable section

theorem log_difference_le_relative {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ (a - b) / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  convert h using 1
  field_simp

theorem log_underfit_gap {a b v d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hgap : d ≤ b - a) (hv : b ≤ v) :
    d / v ≤ Real.log b - Real.log a := by
  have h := log_difference_le_relative ha hb
  have hdv := div_le_div_of_nonneg_left hd hb hv
  have hdb := div_le_div_of_nonneg_right hgap hb.le
  have he : (b - a) / b = -((a - b) / b) := by ring
  rw [he] at hdb
  linarith

theorem log_overfit_gain {a b v d : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hb : v ≤ b) (hd : 0 ≤ d) (hgap : a - b ≤ d) :
    Real.log a - Real.log b ≤ d / v := by
  have hbp := hv.trans_le hb
  exact (log_difference_le_relative ha hbp).trans
    ((div_le_div_of_nonneg_right hgap hbp.le).trans
      (div_le_div_of_nonneg_left hd hv hb))

/-- All candidates have positive losses. The fixed gap d defeats underfitting;
the per-added-factor improvement b defeats overfitting when b < v*g. -/
theorem leastScoreMin_eq_of_loss_gaps {M : ℕ}
    (loss : Fin (M + 1) → ℝ) (k : Fin (M + 1))
    {v V d b g : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hfloor : ∀ j, v ≤ loss j) (hceil : ∀ j, loss j ≤ V)
    (hunder : ∀ j, j < k → d ≤ loss j - loss k)
    (hover : ∀ j, k < j → loss k - loss j ≤ ((j : ℝ) - k) * b)
    (hsmall : (M : ℝ) * g < d / V) (hlarge : b / v < g) :
    leastScoreMin (fun j => loss j * Real.exp ((j : ℝ) * g)) = k := by
  apply leastScoreMin_eq_of_strict
  intro j hj
  have hp (i) : 0 < loss i := hv.trans_le (hfloor i)
  suffices hs : Real.log (loss k) + (k : ℝ) * g <
      Real.log (loss j) + (j : ℝ) * g by
    simpa only [Real.exp_add, Real.exp_log (hp k), Real.exp_log (hp j)] using
      (Real.exp_lt_exp.mpr hs)
  rcases lt_or_gt_of_ne hj with hjk | hkj
  · have hgap := log_underfit_gap (hp k) (hp j) hd (hunder j hjk) (hceil j)
    have hkM : (k : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hpen := mul_le_mul_of_nonneg_right (show (k : ℝ) - j ≤ M by linarith) hg
    nlinarith
  · have hdiff : 0 < (j : ℝ) - k := by
      have hkj' : (k : ℝ) < j := by exact_mod_cast hkj
      linarith
    have hgap := log_overfit_gain (hp k) hv (hfloor j)
      (mul_nonneg hdiff.le hb) (hover j hkj)
    have hpen := mul_lt_mul_of_pos_left hlarge hdiff
    have he : (((j : ℝ) - k) * b) / v = ((j : ℝ) - k) * (b / v) := by ring
    rw [he] at hgap
    nlinarith

theorem pcaSelectedCount_eq_of_loss_gaps {p T M : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (k : Fin (M + 1))
    {v V d b g : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hfloor : ∀ j : Fin (M + 1),
      v ≤ pcaResidualLoss Y ((Nat.le_of_lt_succ j.isLt).trans hM))
    (hceil : ∀ j : Fin (M + 1),
      pcaResidualLoss Y ((Nat.le_of_lt_succ j.isLt).trans hM) ≤ V)
    (hunder : ∀ j : Fin (M + 1), j < k →
      d ≤ pcaResidualLoss Y ((Nat.le_of_lt_succ j.isLt).trans hM) -
        pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM))
    (hover : ∀ j : Fin (M + 1), k < j →
      pcaResidualLoss Y ((Nat.le_of_lt_succ k.isLt).trans hM) -
        pcaResidualLoss Y ((Nat.le_of_lt_succ j.isLt).trans hM) ≤ ((j : ℝ) - k) * b)
    (hsmall : (M : ℝ) * g < d / V) (hlarge : b / v < g) :
    pcaSelectedCount Y hM g = k :=
  leastScoreMin_eq_of_loss_gaps _ k hv hd hb hg hfloor hceil hunder hover hsmall hlarge

end
end PoetFormal
