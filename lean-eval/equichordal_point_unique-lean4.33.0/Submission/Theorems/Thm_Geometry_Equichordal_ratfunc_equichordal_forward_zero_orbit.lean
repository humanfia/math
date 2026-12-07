import Submission.P2M.Sol_b8b893613bf04c70a6e7d4d15b3ca9f1
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_equichordal_forward_zero_orbit {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    {a : ℂ} (ha : a ≠ 0)
    (hzero : 0 < ratFiniteOrder a W)
    (hprev : ratFiniteOrder (a / (μ : ℂ)) W ≤ 0) :
    ∀ n : ℕ, 0 < ratFiniteOrder ((μ : ℂ) ^ n * a) W := by
  first
    | (revert μ b X W D hμ hb hP8 hW a ha hzero hprev; exact @_root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution)
    | (revert μ b X W D hμ hb hP8 hW a ha hzero hprev; exact no_implicit_lambda% _root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution)
    | (revert μ b X W D hμ hb hP8 hW a ha hzero hprev; exact _root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution)
    | (apply _root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution <;> assumption)
    | exact _root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution
    | (intros; apply _root_.P2M_Sol_b8b893613bf04c70a6e7d4d15b3ca9f1.solution <;> assumption)
