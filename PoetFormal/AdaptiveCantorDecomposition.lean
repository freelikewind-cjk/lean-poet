import PoetFormal.CantorCoverage
import PoetFormal.FiniteClippingChange
import PoetFormal.WeightedLaplace

/-! # Exact adaptive-clipping decomposition of the original finite sum

Each step retains its selected block, its change-of-level random variable
on the remainder, and a terminal remainder. No clipping difference is lost.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def adaptiveCantorPiece (X : ℤ → Ω → ℝ) (s : Finset ℤ) (q : ℝ)
    (depths : ℕ → ℕ) (M : ℕ → ℝ) (j : ℕ) : Ω → ℝ :=
  clippedFiniteSum μ X (M j) (cantorPiece s q depths j)

def adaptiveCantorChange (X : ℤ → Ω → ℝ) (s : Finset ℤ) (q : ℝ)
    (depths : ℕ → ℕ) (M : ℕ → ℝ) (j : ℕ) : Ω → ℝ :=
  clippedFiniteChange μ X (M j) (M (j + 1)) (cantorRemainder s q depths (j + 1))

def adaptiveCantorTerminal (X : ℤ → Ω → ℝ) (s : Finset ℤ) (q : ℝ)
    (depths : ℕ → ℕ) (M : ℕ → ℝ) (k : ℕ) : Ω → ℝ :=
  clippedFiniteSum μ X (M k) (cantorRemainder s q depths k)

omit [IsProbabilityMeasure μ] in
theorem adaptiveCantor_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (X : ℤ → Ω → ℝ) (s : Finset ℤ) (depths : ℕ → ℕ) (M : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    clippedFiniteSum μ X (M 0) s ω =
      (∑ j ∈ Finset.range k, adaptiveCantorPiece μ X s q depths M j ω) +
      (∑ j ∈ Finset.range k, adaptiveCantorChange μ X s q depths M j ω) +
      adaptiveCantorTerminal μ X s q depths M k ω := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, adaptiveCantorTerminal, cantorRemainder]
  | succ k ih =>
    have hstep := finiteCantorSubset_sum_split hq0 hq1 (cantorRemainder s q depths k)
      (depths k) (fun z => centeredClippedProcess μ X (M k) z ω)
    change adaptiveCantorTerminal μ X s q depths M k ω =
      adaptiveCantorPiece μ X s q depths M k ω +
        clippedFiniteSum μ X (M k) (cantorRemainder s q depths (k + 1)) ω at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hstep]
    dsimp only [adaptiveCantorChange, adaptiveCantorTerminal, clippedFiniteChange]
    ring

abbrev AdaptiveCantorIndex (k : ℕ) := Fin k ⊕ (Fin k ⊕ Unit)

def adaptiveCantorComponent (X : ℤ → Ω → ℝ) (s : Finset ℤ) (q : ℝ)
    (depths : ℕ → ℕ) (M : ℕ → ℝ) (k : ℕ) : AdaptiveCantorIndex k → Ω → ℝ
  | .inl j => adaptiveCantorPiece μ X s q depths M j
  | .inr (.inl j) => adaptiveCantorChange μ X s q depths M j
  | .inr (.inr _) => adaptiveCantorTerminal μ X s q depths M k

def adaptiveCantorEnvelope (s : Finset ℤ) (q : ℝ)
    (depths : ℕ → ℕ) (M : ℕ → ℝ) (k : ℕ) : AdaptiveCantorIndex k → ℝ
  | .inl j => (cantorPiece s q depths j).card * (2 * M j)
  | .inr (.inl j) => 4 * (cantorRemainder s q depths (j + 1)).card * M j
  | .inr (.inr _) => (cantorRemainder s q depths k).card * (2 * M k)

omit [IsProbabilityMeasure μ] in
theorem adaptiveCantorComponent_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (X : ℤ → Ω → ℝ) (s : Finset ℤ) (depths : ℕ → ℕ) (M : ℕ → ℝ) (k : ℕ) :
    (fun ω => ∑ i : AdaptiveCantorIndex k, adaptiveCantorComponent μ X s q depths M k i ω) =
      clippedFiniteSum μ X (M 0) s := by
  funext ω
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, adaptiveCantorComponent]
  rw [Fin.sum_univ_eq_sum_range (fun j => adaptiveCantorPiece μ X s q depths M j ω),
    Fin.sum_univ_eq_sum_range (fun j => adaptiveCantorChange μ X s q depths M j ω)]
  have h := adaptiveCantor_sum μ hq0 hq1 X s depths M k ω
  linarith only [h]

omit [IsProbabilityMeasure μ] in
theorem adaptiveCantorComponent_measurable {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ)
    (M : ℕ → ℝ) (k : ℕ) (i : AdaptiveCantorIndex k) :
    Measurable (adaptiveCantorComponent μ X s q depths M k i) := by
  rcases i with j | (j | u)
  all_goals dsimp only [adaptiveCantorComponent, adaptiveCantorPiece, adaptiveCantorChange, adaptiveCantorTerminal]
  · exact clippedFiniteSum_measurable μ hX _ _
  · exact clippedFiniteChange_measurable μ hX _ _ _
  · exact clippedFiniteSum_measurable μ hX _ _

theorem adaptiveCantorComponent_abs_le (X : ℤ → Ω → ℝ) (s : Finset ℤ) (q : ℝ)
    (depths : ℕ → ℕ) {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (hmono : Antitone M)
    (k : ℕ) (i : AdaptiveCantorIndex k) (ω : Ω) :
    |adaptiveCantorComponent μ X s q depths M k i ω| ≤ adaptiveCantorEnvelope s q depths M k i := by
  rcases i with j | (j | u)
  all_goals dsimp only [adaptiveCantorComponent, adaptiveCantorPiece, adaptiveCantorChange, adaptiveCantorTerminal, adaptiveCantorEnvelope]
  · exact clippedFiniteSum_abs_le μ X (hM _) _ ω
  · exact clippedFiniteChange_abs_le μ X (hM _) (hmono (Nat.le_succ _)) _ ω
  · exact clippedFiniteSum_abs_le μ X (hM _) _ ω

theorem adaptiveCantorComponent_integral_zero {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ)
    {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (hmono : Antitone M)
    (k : ℕ) (i : AdaptiveCantorIndex k) :
    (∫ ω, adaptiveCantorComponent μ X s q depths M k i ω ∂μ) = 0 := by
  rcases i with j | (j | u)
  all_goals dsimp only [adaptiveCantorComponent, adaptiveCantorPiece, adaptiveCantorChange, adaptiveCantorTerminal]
  · exact clippedFiniteSum_integral_zero μ hX (hM _) _
  · exact clippedFiniteChange_integral_zero μ hX (hM _) (hmono (Nat.le_succ _)) _
  · exact clippedFiniteSum_integral_zero μ hX (hM _) _

theorem adaptiveCantor_weighted_logLaplace {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) {M : ℕ → ℝ}
    (hM : ∀ j, 0 ≤ M j) (hmono : Antitone M) (k : ℕ)
    {w : AdaptiveCantorIndex k → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (t : ℝ) :
    blockLogLaplace μ (clippedFiniteSum μ X (M 0) s) t ≤
      ∑ i, w i * blockLogLaplace μ (adaptiveCantorComponent μ X s q depths M k i) (t / w i) := by
  have h := weighted_block_logLaplace_le μ
    (adaptiveCantorComponent_measurable μ hX s q depths M k)
    (fun i => .of_forall (adaptiveCantorComponent_abs_le μ X s q depths hM hmono k i))
    (adaptiveCantorComponent_integral_zero μ hX s q depths hM hmono k) hw hsum t
  rwa [adaptiveCantorComponent_sum μ hq0 hq1] at h

end
end PoetFormal
