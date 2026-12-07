-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ExtendedLoopTheoremStatement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Submission.DG.Topology.Connected.TwoSided
import Submission.DG.Topology.PiecewiseLinear.Orientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Contractible

set_option maxSynthPendingDepth 3


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
def Moise264Orientable : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (_ : Finite K.faces),
    IsCombinatorialManifoldWithBoundary 3 K → IsOrientable 3 K →
    ∀ (L : Geometry.SimplicialComplex ℝ E) (_ : Finite L.faces),
      IsCombinatorialManifold 2 L →
    ∀ hLK : L.space ⊆ K.space \ (boundaryComplex 3 K).space,
      IsTwoSided (((↑) : K.space → E) ⁻¹' L.space) →
    ∀ (x : L.space) (g : FundamentalGroup L.space x),
      g ≠ 1 →
      FundamentalGroup.map
        (⟨Set.inclusion (hLK.trans sdiff_subset), continuous_inclusion _⟩ :
          C(L.space, K.space)) x g = 1 →
      ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
        Δ ⊆ K.space \ (boundaryComplex 3 K).space ∧
        Δ ∩ L.space = r '' stdSimplexBoundary 2 ∧
        ∃ hb : r '' stdSimplexBoundary 2 ⊆ L.space,
          ¬ (⟨Set.inclusion hb, continuous_inclusion hb⟩ :
            C(r '' stdSimplexBoundary 2, L.space)).Nullhomotopic

end DifferentialGeometry.Topology.PiecewiseLinear
