import PoetFormal

open PoetFormal
open scoped Matrix.Norms.L2Operator

-- Boundary conventions: equality to the threshold is sent to zero.
example : hardThreshold 1 1 = 0 := by norm_num [hardThreshold]
example : hardThreshold 1 (-1) = 0 := by norm_num [hardThreshold]
example : softThreshold 1 1 = 0 := by norm_num [softThreshold]
example : softThreshold 1 (-1) = 0 := by norm_num [softThreshold]
example : softThreshold 1 3 = 2 := by norm_num [softThreshold]
example : softThreshold 1 (-3) = -2 := by norm_num [softThreshold]

-- Hard thresholding is not allowed to use the soft rule with c = 1.
example : ¬ StableThresholdRule hardThreshold 1 := by
  intro h
  have hb := h.stable (l := 1) (z := 3 / 2) (a := 1 / 2)
    (by norm_num) (by norm_num)
  norm_num [hardThreshold] at hb

-- Zero threshold does not require a separate positivity assumption.
example (a : ℝ) : hardThreshold 0 a = a := by
  by_cases h : a = 0
  · simp [h, hardThreshold]
  · simp [hardThreshold, not_le.mpr (abs_pos.mpr h)]

-- A nonempty concrete model of the positive-definite hypotheses.
example : Coercive (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  intro x
  simp [matrixOperator]

-- Actual hard-threshold instance connects to the spectral-norm theorem.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {q Λ m : ℝ}
    (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i) (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m)
    (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    ‖thresholdMatrix hardThreshold L Z - A‖ ≤ 3 * (Λ ^ (1 - q) * m) :=
  threshold_margin_opNorm_bound hardThreshold_rule A Z L hA hZ hLs hΛ hm0 hL hLU he hq0 hq1 hm
