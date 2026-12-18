import Submission.Lib.CliffordElliptic.Direction

/-!
# Interior jet bounds for smooth quasilinear equations

Adapted from: here:o019

`Eqn.solution` bounds all derivatives of a family of normalized solutions.
`Eqn.direction` does the same for solutions of their linearizations.
Both require uniform bounds through order three on compact subsets.
The estimate uses a sum of squares of directional derivatives, a cutoff
and the maximum principle. The secant estimate only uses smoothness
of the original coefficients at parameter zero.
-/
