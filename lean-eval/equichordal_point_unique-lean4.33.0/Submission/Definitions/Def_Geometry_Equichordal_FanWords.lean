import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates

namespace Geometry.Equichordal

noncomputable def fanHalfCenter (k : ℤ) : ℂ := ((-1 / 2 + (k : ℝ) : ℝ) : ℂ)

def fanNextIndex (s : Bool) (k : ℤ) : ℤ := if s then 2 - k else -k

def fanWordIndex (k : ℤ) : List Bool → ℤ
  | [] => k
  | s :: w => fanNextIndex s (fanWordIndex k w)

noncomputable def fanWordCurve (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) :
    List Bool → ℂ → ℂ × ℂ
  | [] => φ
  | s :: w => fun z ↦ fanPredecessor b s (fanWordCurve b μ φ w ((μ : ℂ) * z))

def FanMajorantBound (P Q A r : ℝ) (k : ℤ) (φ : ℂ → ℂ × ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < r →
    ‖(φ z).1 - fanHalfCenter k‖ ≤ P * ‖z‖ ^ 2 / (1 - A * ‖z‖ ^ 2) ^ 2 ∧
    ‖(φ z).2‖ ≤ Q * ‖z‖ / (1 - A * ‖z‖ ^ 2)

end Geometry.Equichordal
