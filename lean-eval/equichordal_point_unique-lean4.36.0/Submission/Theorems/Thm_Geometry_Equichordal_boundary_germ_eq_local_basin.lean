import Submission.P2M.Sol_dd8c7a336cb648c9b66e07308c346a0d
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundary_germ_eq_local_basin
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
    ∀ᶠ q in 𝓝 p, q ∈ C ↔
      Tendsto (fun n : ℕ => (D.T^[n]) (complexifyPoint q)) atTop (𝓝 (x, 0)) := by
  first
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact @_root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution)
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact no_implicit_lambda% _root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution)
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact _root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution)
    | (apply _root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution <;> assumption)
    | exact _root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution
    | (intros; apply _root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution <;> assumption)
