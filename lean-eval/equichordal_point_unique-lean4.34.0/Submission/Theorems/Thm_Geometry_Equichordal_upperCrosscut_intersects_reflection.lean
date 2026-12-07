import Submission.P2M.Sol_332e9949c4354eb79b3405fb3f53a028
import Submission.Definitions.Def_Geometry_Equichordal_UpperCrosscut

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.upperCrosscut_intersects_reflection (α : UpperCrosscut) (hl : α.left < 0) (hr : 0 < α.right)
    (hcenter : α.left + α.right ≠ 0) :
    ∃ s t : Ioo (0 : ℝ) 1,
      α.path ⟨s, s.2.1.le, s.2.2.le⟩ =
        -star (α.path ⟨t, t.2.1.le, t.2.2.le⟩) := by
  first
    | (revert α hl hr hcenter; exact @_root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution)
    | (revert α hl hr hcenter; exact no_implicit_lambda% _root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution)
    | (revert α hl hr hcenter; exact _root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution)
    | (apply _root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution <;> assumption)
    | exact _root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution
    | (intros; apply _root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution <;> assumption)
