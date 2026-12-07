import Submission.P2M.Sol_d167ed9b8d7f444eab325e8444ce1208
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundary_strong_leaf_certificate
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
    ∃ A : FixedLineFibreData D R x,
      StrongBoundaryGermAt D R C p x ∧
      ∀ᶠ t : ℝ in 𝓝 0, realifyPoint (A.Γ (t : ℂ)) ∈ C := by
  first
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact @_root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution)
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact no_implicit_lambda% _root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution)
    | (revert D R C hclosed hcircle p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique; exact _root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution)
    | (apply _root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution <;> assumption)
    | exact _root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution
    | (intros; apply _root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution <;> assumption)
