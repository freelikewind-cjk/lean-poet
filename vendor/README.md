# Reused StatLean covariance proof

`PoetFormal/MixingCovariance.lean` adapts the two-sigma-algebra bounded and Davydov covariance inequalities from [StatLean/Stat-Lean](https://github.com/StatLean/Stat-Lean), fixed commit `e436d8a184421c2a0ed8db0b2688c6cd26a7f5a2`.

The source proof bodies were preserved. Changes are minimal mathlib imports, an isolated `PoetFormal.Mixing` namespace, and extraction of `alphaMixCoeff` from the source definitions file. The original dependency chain had 18 StatLean modules and 11,899 lines; none of the unrelated Markov-chain material is required by the selected two-algebra proofs. The reduced file compiled directly on the project's Lean 4.35.0, whereas upstream pins 4.34.1.

Source line ranges and SHA-256 are in `StatLean-mixing-provenance.json`. The complete upstream Apache-2.0 license is preserved in `StatLean-LICENSE`. No upstream NOTICE file was found by the bounded filename search.

This is explicitly reused upstream formalization. It does not count toward the new POET milestone contribution. Probability concentration for exponentially mixing processes remains a separate obligation.

`PoetFormal/MixingProcess.lean` also follows the finite-dimensional stationarity and past/future sigma-algebra definitions in upstream `TimeSeries/Process/Defs.lean`, and adapts the elementary alpha upper-bound, monotonicity and measurable-transform arguments in `TimeSeries/Mixing/Relations.lean` (lines 126–176, 1251–1269 at the same fixed commit). These definitions now allow general measurable vector-valued processes; ordinary pushforwards are used with explicit coordinate measurability, instead of the upstream `map₀` convention. The full shift-of-alpha proof is not imported: the local proof transports two-time product integrals directly. The same preserved Apache-2.0 license applies to these adaptations. These generic inheritance facts are not presented as new mathematical results.

The new POET connection uses those ingredients with the summable stretched-exponential envelope and the actual PCA column bound. The source-tail-to-L4 interface is now proved in `TailMoments.lean` and connected in `FactorTailBounds.lean`. The full statistical POET milestones remain incomplete.
