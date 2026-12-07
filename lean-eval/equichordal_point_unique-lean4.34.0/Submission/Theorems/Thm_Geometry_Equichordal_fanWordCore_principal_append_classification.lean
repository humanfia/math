import Submission.P2M.Sol_7d4164e9e781458e9590a296f0459bec
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCore_principal_append_classification :
    (∀ w : List Bool, ∃ n : ℕ, w = fanWordCore w ++ List.replicate n false) ∧
    (∀ (w : List Bool) (n : ℕ),
      fanWordCore (w ++ List.replicate n false) = fanWordCore w) ∧
    (∀ w : List Bool, fanWordCore (fanWordCore w) = fanWordCore w) ∧
    (∀ u v : List Bool, fanWordCore u = fanWordCore v ↔
      ∃ m n : ℕ, u ++ List.replicate m false = v ++ List.replicate n false) := by
  first
    | (exact @_root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution)
    | (exact _root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution)
    | (apply _root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution <;> assumption)
    | exact _root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution
    | (intros; apply _root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution <;> assumption)
