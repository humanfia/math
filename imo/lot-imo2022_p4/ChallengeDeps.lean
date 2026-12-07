import Mathlib

/-!
# International Mathematical Olympiad 2022, Problem 4

Let ABCDE be a convex pentagon such that BC = DE. Assume that there is a point T inside ABCDE
with TB = TD, TC = TE and ∠ABT = ∠TEA. Let line AB intersect lines CD and CT at points P and Q,
respectively. Assume that the points P, B, A, Q occur on their line in that order. Let line AE
intersect CD and DT at points R and S, respectively. Assume that the points R, E, A, S occur on
their line in that order. Prove that the points P, S, Q, R lie on a circle.

Formalization notes (statement written for this benchmark, following the conventions of
jsm28/IMOLean; mathlib has no convex polygon or polygon interior): "ABCDE is a convex pentagon" is
stated as: for each side, the other three vertices lie strictly on the same side of the line of
that side; "T is inside ABCDE" as: for each side, T lies strictly on the same side of its line as
the other vertices.
-/

namespace IMO2022P4

end IMO2022P4
