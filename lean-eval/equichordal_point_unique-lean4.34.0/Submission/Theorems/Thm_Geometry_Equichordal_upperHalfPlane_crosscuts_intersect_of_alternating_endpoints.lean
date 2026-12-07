import Submission.P2M.Sol_cd24b4eac4f04f44a785831e4c5a0664
import Submission.Definitions.Def_Geometry_Equichordal_UpperCrosscut

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.upperHalfPlane_crosscuts_intersect_of_alternating_endpoints
    (α β : UpperCrosscut)
    (halt : (α.left < β.left ∧ β.left < α.right ∧ α.right < β.right) ∨
      (β.left < α.left ∧ α.left < β.right ∧ β.right < α.right)) :
    ∃ s t : Set.Ioo (0 : ℝ) 1,
      α.path ⟨s, s.2.1.le, s.2.2.le⟩ =
        β.path ⟨t, t.2.1.le, t.2.2.le⟩ := by
  first
    | (revert α β halt; exact @_root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution)
    | (revert α β halt; exact no_implicit_lambda% _root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution)
    | (revert α β halt; exact _root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution)
    | (apply _root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution <;> assumption)
    | exact _root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution
    | (intros; apply _root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution <;> assumption)
