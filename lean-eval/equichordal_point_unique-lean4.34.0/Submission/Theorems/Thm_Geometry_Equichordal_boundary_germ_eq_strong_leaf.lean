import Submission.P2M.Sol_e18c9cffc2cf4a24bb0b070428f0ecdb
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundary_germ_eq_strong_leaf
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (hcircle : Nonempty (C ≃ₜ Circle))
    (p : Plane) (x : ℂ) (hp : p ∈ C)
    (hpaxis : complexifyPoint p = (x,0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    StrongBoundaryGermAt D R C p x := by
  first
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact @_root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution)
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact no_implicit_lambda% _root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution)
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact _root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution)
    | (apply _root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution <;> assumption)
    | exact _root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution
    | (intros; apply _root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution <;> assumption)
