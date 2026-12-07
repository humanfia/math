/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SimplexGeometry.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Homotopy.Basic

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap Convexity

noncomputable section

/-- The affine contraction of a finite topological simplex to any chosen
point. Both variables vary continuously. -/
def simplexContraction {M : Type*} [Finite M] (a₀ : StdSimplex ℝ M) :
    (ContinuousMap.id (StdSimplex ℝ M)).Homotopy
      (ContinuousMap.const (StdSimplex ℝ M) a₀) where
  toFun tx := convexCombPair (R := ℝ) (unitInterval.symm tx.1) tx.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) tx.2 a₀
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_def, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

@[simp]
theorem simplexContraction_fixed {M : Type*} [Finite M] (a₀ : StdSimplex ℝ M)
    (t : unitInterval) : simplexContraction a₀ (t, a₀) = a₀ := by
  change convexCombPair (R := ℝ) _ _ _ _ _ a₀ a₀ = a₀
  simp

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
