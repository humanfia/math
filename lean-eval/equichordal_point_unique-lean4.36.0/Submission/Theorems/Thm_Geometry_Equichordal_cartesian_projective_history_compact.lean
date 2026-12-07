import Submission.P2M.Sol_b5670cdccf45406ead32ca124b071467
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_history_compact (b : ℂ) (n : ℕ) :
    CompactSpace (CartesianProjectiveHistory b n) ∧
    T2Space (CartesianProjectiveHistory b n) ∧
    SecondCountableTopology (CartesianProjectiveHistory b n) ∧
    (∀ i : Fin (n + 1),
      IsProperMap (fun h : CartesianProjectiveHistory b n => h.val i)) ∧
    IsCompact {pq : CP2 × CP2 | ∃ h : CartesianProjectiveHistory b n,
      h.val 0 = pq.1 ∧ h.val (Fin.last n) = pq.2} ∧
    IsClosed {pq : CP2 × CP2 | ∃ h : CartesianProjectiveHistory b n,
      h.val 0 = pq.1 ∧ h.val (Fin.last n) = pq.2} := by
  first
    | (revert b n; exact @_root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution)
    | (revert b n; exact no_implicit_lambda% _root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution)
    | (revert b n; exact _root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution)
    | (apply _root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution <;> assumption)
    | exact _root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution
    | (intros; apply _root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution <;> assumption)
