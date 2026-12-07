/-
IMO 2026 Problem 5. Definitions from AxiomMath/IMO2026 `IMO2026/Q5/problem.lean` at c5a6a089 (MIT),
unchanged, in a namespace; the answer is a hole in `Challenge.lean`, as in the IMOLean problems.
-/
import Mathlib

namespace IMO2026P5

/-- The subtype of positive real numbers, representing `\mathbb{R}_{>0}`. -/
abbrev PositiveReal : Type := {x : ℝ // 0 < x}

/-- The two-sided inequality defining admissible functions on positive real numbers. -/
def IsAdmissible (f : PositiveReal → PositiveReal) : Prop :=
  ∀ x y : PositiveReal,
    Real.sqrt (((x : ℝ) ^ 2 + (f y : ℝ) ^ 2) / 2) ≥
        ((f x : ℝ) + (y : ℝ)) / 2 ∧
      ((f x : ℝ) + (y : ℝ)) / 2 ≥
        Real.sqrt ((x : ℝ) * (f y : ℝ))

end IMO2026P5
