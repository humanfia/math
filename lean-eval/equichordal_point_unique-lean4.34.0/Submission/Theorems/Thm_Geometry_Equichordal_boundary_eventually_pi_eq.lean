import Submission.P2M.Sol_59bcc941a11243ebbd155ca8868bc2eb
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundary_eventually_pi_eq
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (p : Plane) (x : ℂ)
    (hpaxis : complexifyPoint p = (x, 0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    ∀ᶠ q in 𝓝[C] p, R.π (complexifyPoint q) = (x, 0) := by
  first
    | (revert D R C hclosed p x hpaxis hxreal hxinner hrealInvariant haxisUnique; exact @_root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution)
    | (revert D R C hclosed p x hpaxis hxreal hxinner hrealInvariant haxisUnique; exact no_implicit_lambda% _root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution)
    | (revert D R C hclosed p x hpaxis hxreal hxinner hrealInvariant haxisUnique; exact _root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution)
    | (apply _root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution <;> assumption)
    | exact _root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution
    | (intros; apply _root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution <;> assumption)
