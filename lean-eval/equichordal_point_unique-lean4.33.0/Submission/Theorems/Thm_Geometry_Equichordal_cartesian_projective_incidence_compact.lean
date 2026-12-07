import Submission.P2M.Sol_78e5706d602e450ea63548b0d9dab2d6
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_incidence_compact (b : ℂ) :
    IsCompact {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} ∧
    IsClosed {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} ∧
    CompactSpace (CartesianProjectiveArrow b) ∧
    T2Space (CartesianProjectiveArrow b) ∧
    SecondCountableTopology (CartesianProjectiveArrow b) ∧
    IsProperMap (fun a : CartesianProjectiveArrow b => a.val.1) ∧
    IsProperMap (fun a : CartesianProjectiveArrow b => a.val.2) := by
  first
    | (revert b; exact @_root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution)
    | (revert b; exact _root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution)
    | (apply _root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution <;> assumption)
    | exact _root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution
    | (intros; apply _root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution <;> assumption)
