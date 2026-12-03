module

-- Adapted from session x0309 on o087, commit 55318ce.

public import Submission.Obl.hs304_em_loop_homology_finite.LoopHomotopy
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

public section

namespace Submission.Obl.hs304_em_loop_homology_finite

/-- In a path connected space, it is enough to kill the fundamental group at one point. -/
theorem simplyConnected_of_pi_one_at_point {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (hx : Subsingleton (HomotopyGroup.Pi 1 X x)) :
    SimplyConnectedSpace X := by
  let := hx
  have : Subsingleton (FundamentalGroup X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).symm.injective.subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun y p => ?_⟩
  have hy : Subsingleton (FundamentalGroup X y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).injective.subsingleton
  exact Quotient.exact (@Subsingleton.elim (Path.Homotopic.Quotient y y) hy _ _)

/-- A path connected loop space is simply connected when the original second homotopy
 group vanishes at the chosen point. -/
theorem loop_simplyConnectedSpace_of_pi_two {X : Type} [TopologicalSpace X] (x : X)
    (hP : PathConnectedSpace (Path x x))
    (hzero : Subsingleton (HomotopyGroup.Pi 2 X x)) :
    SimplyConnectedSpace (Path x x) := by
  let := hP
  let := hzero
  exact simplyConnected_of_pi_one_at_point (Path.refl x)
    (loopPiMulEquiv x 0).symm.injective.subsingleton

end Submission.Obl.hs304_em_loop_homology_finite
