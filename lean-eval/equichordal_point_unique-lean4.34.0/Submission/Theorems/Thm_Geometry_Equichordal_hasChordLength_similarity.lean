import Submission.P2M.Sol_f13b9a797a0448b1a3e505304d14bbb1
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology
open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.hasChordLength_similarity {K : Set Plane} {P : Plane} {L s : ℝ}
    (hP : HasChordLength K P L) (hs : 0 < s)
    (m : Plane) (rot : Plane ≃ₗᵢ[ℝ] Plane) :
    HasChordLength ((fun X => s • rot (X - m)) '' K)
      (s • rot (P - m)) (s * L) := by
  first
    | (revert K P L s hP hs m rot; exact @_root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution)
    | (revert K P L s hP hs m rot; exact no_implicit_lambda% _root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution)
    | (revert K P L s hP hs m rot; exact _root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution)
    | (apply _root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution <;> assumption)
    | exact _root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution
    | (intros; apply _root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution <;> assumption)
