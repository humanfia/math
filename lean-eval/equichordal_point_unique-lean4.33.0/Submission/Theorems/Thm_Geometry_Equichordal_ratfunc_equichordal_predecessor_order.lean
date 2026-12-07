import Submission.P2M.Sol_2515fa49bf134ea1814adef24f54501b
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_equichordal_predecessor_order {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1/2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    {a : ℂ} (ha : a ≠ 0)
    (hzero : 0 < ratFiniteOrder a W)
    (hprev : ratFiniteOrder (a / (μ : ℂ)) W ≤ 0) :
    0 ≤ ratFiniteOrder a X ∧
      0 < ratFiniteOrder a (X + RatFunc.C (b : ℂ)) := by
  first
    | (revert μ b X W D hμ hb hP8 hW a ha hzero hprev; exact @_root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution)
    | (revert μ b X W D hμ hb hP8 hW a ha hzero hprev; exact no_implicit_lambda% _root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution)
    | (revert μ b X W D hμ hb hP8 hW a ha hzero hprev; exact _root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution)
    | (apply _root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution <;> assumption)
    | exact _root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution
    | (intros; apply _root_.P2M_Sol_2515fa49bf134ea1814adef24f54501b.solution <;> assumption)
