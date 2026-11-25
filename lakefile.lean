import Lake
open Lake DSL

package PoetFormal where
  leanOptions := #[⟨`autoImplicit, false⟩]
  allowNonModules := true

require mathlib from "../../work/repos/mathlib"
require StatsMLlib from "../../work/repos/StatsMLlib"

@[default_target]
lean_lib PoetFormal
