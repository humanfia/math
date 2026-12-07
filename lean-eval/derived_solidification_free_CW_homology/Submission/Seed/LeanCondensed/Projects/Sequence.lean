/-
Copyright (c) 2025 Jonas van der Schaaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas van der Schaaf
-/
-- Seed copy (Apache-2.0) of <link removed> @ 339ecc99fdc4bdb68ef248c16da0148dce61a639, file `LeanCondensed/Projects/Sequence.lean`.
-- Changed for the derived_solidification_free_CW_homology seed package: C1 module path / no module system; C2 body replaced by `import ChallengeDeps` (same declarations, R = ℤ). See NOTICE.md in this directory.

import ChallengeDeps
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Condensed.Light.Functors
import Mathlib.Condensed.Light.Module
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Common
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike
import Mathlib.Util.CompileInductive
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.Prespectral

/-! The declarations of the upstream file (`LightCondensed.ι`, `ι_split`, `P_map`, `P`, `P_proj`,
`PSequence`, `PSequence_exact`, `PSequence_split`, `P_retract`, `P_homMk`, generic in a ring `R`)
are provided, specialised to `R = ℤ` and otherwise verbatim, by the challenge's `ChallengeDeps`,
which this file imports instead. `P_proj_split` (unused) is dropped. -/
