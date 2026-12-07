/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Lib.ModTwoSingularChains.SmallChains
import Submission.Lib.ModTwoSingularChains.Homology

-- Adapted from: lean-pool:HopfProblem

/-!
# Mod-two singular chains subordinate to open covers

The affine subdivision, homotopy and mesh estimates adapt private constructions in
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`
(LeanPool/HopfProblem/HomologyTheory/SingularMayerVietoris.lean).

`exists_small_representative` represents every positive-degree cycle by a homologous
small cycle on a finite open cover. `exists_small_filling` fills small boundaries by
small chains. `cycleClass`, `cycleClass_zero` and `cycleClass_map` relate finite
two-cycles and boundaries to the functor `ModTwoCech.H2`.
-/
