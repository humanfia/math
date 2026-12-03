-- Adapted from this LOT tree, obligation o073, session x0244, commit 613db48,
-- Submission/Obl/hs304_acyclic_simply_connected_map_fiber_torsion/SimplexConditions.lean.
-- These helpers had not been accepted into lib when adapted.
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.TopologicalSimplex

set_option autoImplicit false

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology
namespace CoveringCoinvariants

noncomputable section

open Convexity

/-- The finite-support and finite-coordinate models of the standard simplex agree. -/
def simplexHomeomorph (M : Type*) [Fintype M] : StdSimplex ℝ M ≃ₜ stdSimplex ℝ M where
  toFun t := ⟨t.weights, t.nonneg, by simp⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := x.2.1
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv t := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i => StdSimplex.continuous_weights_apply ℝ i)
  continuous_invFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
    exact continuous_subtype_val

theorem simplex_contractible (M : Type*) [Fintype M] [Nonempty M] :
    ContractibleSpace (StdSimplex ℝ M) := by
  have hn : (stdSimplex ℝ M).Nonempty := by
    let x : StdSimplex ℝ M := Classical.choice inferInstance
    exact ⟨(simplexHomeomorph M x).1, (simplexHomeomorph M x).2⟩
  let := (convex_stdSimplex ℝ M).contractibleSpace hn
  exact (simplexHomeomorph M).contractibleSpace

theorem simplex_locallyPathConnected (M : Type*) [Fintype M] :
    LocallyPathConnectedSpace (StdSimplex ℝ M) := by
  let := (convex_stdSimplex ℝ M).locallyPathConnectedSpace
  exact (simplexHomeomorph M).symm.locallyPathConnectedSpace

/-- The exact topological simplex used by singular homology is contractible. -/
theorem topologicalSimplex_contractible (n : SimplexCategory) :
    ContractibleSpace (SimplexCategory.toTop.{0}.obj n) := by
  change ContractibleSpace (ULift.{0} (StdSimplex ℝ (Fin (n.len + 1))))
  let := simplex_contractible (Fin (n.len + 1))
  exact Homeomorph.ulift.contractibleSpace

/-- The exact topological simplex used by singular homology is locally path connected. -/
theorem topologicalSimplex_locallyPathConnected (n : SimplexCategory) :
    LocallyPathConnectedSpace (SimplexCategory.toTop.{0}.obj n) := by
  change LocallyPathConnectedSpace (ULift.{0} (StdSimplex ℝ (Fin (n.len + 1))))
  let := simplex_locallyPathConnected (Fin (n.len + 1))
  exact Homeomorph.ulift.symm.locallyPathConnectedSpace

end
end CoveringCoinvariants
end Submission.Obl.hs304_locally_finite_cover_rational_homology
