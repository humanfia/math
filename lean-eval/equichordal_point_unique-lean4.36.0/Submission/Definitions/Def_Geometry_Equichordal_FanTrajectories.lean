import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

namespace Geometry.Equichordal

noncomputable def fanWordTrajectory (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) :
    List Bool → ℂ → List (ℂ × ℂ)
  | [], z => [semiProjectivePoint b (φ z).1 (φ z).2]
  | s :: w, z =>
      semiProjectivePoint b (fanWordCurve b μ φ (s :: w) z).1
        (fanWordCurve b μ φ (s :: w) z).2 ::
      fanWordTrajectory b μ φ w ((μ : ℂ) * z)

def IsFiniteAffineTrajectory (b : ℂ) (terminal : ℂ × ℂ) : List (ℂ × ℂ) → Prop
  | [] => False
  | [p] => p = terminal
  | p :: q :: tail => CartesianAffineRelation b p q ∧
      IsFiniteAffineTrajectory b terminal (q :: tail)

end Geometry.Equichordal
