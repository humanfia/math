import Submission.P2M.Context_1df6fda0fd74458d856c444a22daec3c
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Tactic.Ring
                                                               
                          

open Geometry.Equichordal

theorem _root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution (b : ℂ) (p q : CP2) :
    CartesianProjectiveRelation b p q ↔ CartesianProjectiveRelation (-b) q p := by
  have flip (b : ℂ) (p q : CP2) (h : CartesianProjectiveRelation b p q) :
      CartesianProjectiveRelation (-b) q p := by
    obtain ⟨u, v, hu, hv, hc, hx⟩ := h
    refine ⟨v, u, hv, hu, ?_, ?_⟩
    · calc
        cartesianCircleForm v.val u.val = cartesianCircleForm u.val v.val := by
          unfold cartesianCircleForm
          ring
        _ = 0 := hc
    · calc
        cartesianCrossForm (-b) v.val u.val = -cartesianCrossForm b u.val v.val := by
          unfold cartesianCrossForm
          ring
        _ = 0 := by rw [hx, neg_zero]
  exact ⟨flip b p q, fun h => by simpa only [neg_neg] using flip (-b) q p h⟩

