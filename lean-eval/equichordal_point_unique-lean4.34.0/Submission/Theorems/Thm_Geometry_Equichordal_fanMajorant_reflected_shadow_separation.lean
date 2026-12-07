import Submission.P2M.Sol_6000b916bfc24c94bd0d53fca29b1827
import Submission.Definitions.Def_Geometry_Equichordal_FanWords

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanMajorant_reflected_shadow_separation (P Q A r : ℝ) (hP : 0 ≤ P) (hA : 0 ≤ A) (hr : 0 < r)
    (hsmall : A * r ^ 2 ≤ 1 / 2) (hsep : 8 * P * r ^ 2 < 1)
    (u v : List Bool) (f g : ℂ → ℂ × ℂ)
    (hf : FanMajorantBound P Q A r (fanWordIndex 0 u) f)
    (hg : FanMajorantBound P Q A r (fanWordIndex 0 v) g)
    (b z t : ℂ)
    (heq : semiProjectivePoint b (f z).1 (f z).2 =
      -semiProjectivePoint b (g t).1 (g t).2) :
    r ≤ max ‖z‖ ‖t‖ := by
  first
    | (revert P Q A r hP hA hr hsmall hsep u v f g hf hg b z t heq; exact @_root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution)
    | (revert P Q A r hP hA hr hsmall hsep u v f g hf hg b z t heq; exact no_implicit_lambda% _root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution)
    | (revert P Q A r hP hA hr hsmall hsep u v f g hf hg b z t heq; exact _root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution)
    | (apply _root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution <;> assumption)
    | exact _root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution
    | (intros; apply _root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution <;> assumption)
