import PoetFormal.CantorPieceBudget
import PoetFormal.AdaptiveCantorCombination

/-! # Explicit budgets for all actual stopped components

The small dyadic regularizer makes amplitudes positive even for a zero
variance process; its square-root sum is bounded independently of depth.
-/

namespace PoetFormal
noncomputable section

def cantorChangeVariance (q r ct rt : ℝ) (n : ℕ) : ℝ :=
  16 * (n : ℝ) ^ 2 * (1 + 4 * (n : ℝ)) ^ (r / rt) * tailL4Budget ct rt *
    Real.exp (-ct * (1 + cantorGapScale q * n) ^ r / 4)

def cantorChangeScale (q r ct rt : ℝ) (n : ℕ) : ℝ :=
  (16 * n * (1 + 4 * (n : ℝ)) ^ (r / rt)) / (ct * (1 + cantorGapScale q * n) ^ r)

def cantorTerminalScale (q r rt : ℝ) (B : ℕ) : ℝ :=
  B * (2 * cantorRootEnvelope q r rt B)

def cantorComponentRegularizer {k : ℕ} : AdaptiveCantorIndex k → ℝ
  | .inl j => (1 / 2 : ℝ) ^ (j : ℕ)
  | .inr (.inl j) => (1 / 2 : ℝ) ^ (j : ℕ)
  | .inr (.inr _) => 1

theorem cantorComponentRegularizer_pos {k : ℕ} (i : AdaptiveCantorIndex k) :
    0 < cantorComponentRegularizer i := by
  rcases i with j | j | u <;> dsimp [cantorComponentRegularizer] <;> positivity

def stoppedCantorVariance {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ) :
    AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB) → ℝ
  | .inl j => cantorPieceVariance q c r ct rt (scaledCantorRemainder s q B (by omega) j).card B
  | .inr (.inl j) => cantorChangeVariance q r ct rt (scaledCantorRemainder s q B (by omega) (j + 1)).card
  | .inr (.inr _) => (scaledCantorRemainder s q B (by omega) (scaledCantorStop hq0 hq1 s hB)).card *
      cantorSourceVariance c r ct rt

def stoppedCantorScale {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ) :
    AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB) → ℝ
  | .inl j => (cantorScaleParameter q c r ct rt (scaledCantorRemainder s q B (by omega) j).card B)⁻¹
  | .inr (.inl j) => cantorChangeScale q r ct rt (scaledCantorRemainder s q B (by omega) (j + 1)).card
  | .inr (.inr _) => cantorTerminalScale q r rt B

def stoppedCantorAmplitude {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ)
    (i : AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB)) : ℝ :=
  Real.sqrt (stoppedCantorVariance hq0 hq1 s hB c r ct rt i + cantorComponentRegularizer i)

theorem stoppedCantorVariance_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ)
    (i : AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB)) :
    0 ≤ stoppedCantorVariance hq0 hq1 s hB c r ct rt i := by
  rcases i with j | j | u
  · exact cantorPieceVariance_nonneg hq1 c r ct rt _ _
  · dsimp only [stoppedCantorVariance, cantorChangeVariance]
    have hD := tailL4Budget_nonneg ct rt
    positivity
  · exact mul_nonneg (Nat.cast_nonneg _) (cantorSourceVariance_nonneg c r ct rt)

theorem stoppedCantorAmplitude_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ)
    (i : AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB)) :
    0 < stoppedCantorAmplitude hq0 hq1 s hB c r ct rt i := by
  apply Real.sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (stoppedCantorVariance_nonneg hq0 hq1 s hB c r ct rt i)
    (cantorComponentRegularizer_pos i)

theorem stoppedCantorAmplitude_sq_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (c r ct rt : ℝ)
    (i : AdaptiveCantorIndex (scaledCantorStop hq0 hq1 s hB)) :
    stoppedCantorVariance hq0 hq1 s hB c r ct rt i ≤
      (stoppedCantorAmplitude hq0 hq1 s hB c r ct rt i) ^ 2 := by
  unfold stoppedCantorAmplitude
  rw [Real.sq_sqrt (add_nonneg (stoppedCantorVariance_nonneg hq0 hq1 s hB c r ct rt i)
    (cantorComponentRegularizer_pos i).le)]
  exact le_add_of_nonneg_right (cantorComponentRegularizer_pos i).le

theorem stoppedCantorScale_nonneg {q c ct : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hc : 0 < c) (hct : 0 < ct) (r rt : ℝ)
    (i : AdaptiveCantorIndex (scaledCantorStop hq0.le hq1 s hB)) :
    0 ≤ stoppedCantorScale hq0.le hq1 s hB c r ct rt i := by
  rcases i with j | j | u
  · have hj := scaledCantorStop_before hq0.le hq1 s hB j.isLt
    exact (inv_pos.mpr (cantorScaleParameter_pos hq0 hq1 hc hct r rt (by omega) (by omega))).le
  · dsimp only [stoppedCantorScale, cantorChangeScale]
    have hρ := (cantorGapScale_pos hq1).le
    positivity
  · dsimp only [stoppedCantorScale, cantorTerminalScale]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (cantorRootEnvelope_pos hq1 r rt B).le)

end
end PoetFormal
