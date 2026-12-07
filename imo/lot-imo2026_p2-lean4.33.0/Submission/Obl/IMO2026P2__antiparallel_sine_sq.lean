import Mathlib
import ChallengeDeps
import Submission.Obl.IMO2026P2__antiparallel_lagrange
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.antiparallel_sine_sq`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.IMO2026P2__antiparallel_sine_sq`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/IMO2026P2__antiparallel_sine_sq/`
belong to this obligation.

Equal cosines (cross-multiplied) imply equal squared sines. Write
`a = inner ℝ u v`, `b = inner ℝ w z`, `p = u 0 * v 1 - u 1 * v 0`,
`q = w 0 * z 1 - w 1 * z 0` and `U = ‖u‖`, `V = ‖v‖`, `W = ‖w‖`, `Z = ‖z‖`.
The hypothesis (C) is `a * W * Z = b * U * V`; the goal is `(p * W * Z) ^ 2 = (q * U * V) ^ 2`.

Squaring (C) gives (1) `a ^ 2 * W ^ 2 * Z ^ 2 = b ^ 2 * U ^ 2 * V ^ 2`.
The Lagrange identity (o014) applied to `(u, v)` and `(w, z)` gives
(2) `p ^ 2 = U ^ 2 * V ^ 2 - a ^ 2` and (3) `q ^ 2 = W ^ 2 * Z ^ 2 - b ^ 2`.
Substituting (2) and (3) into the goal `p ^ 2 * W ^ 2 * Z ^ 2 = q ^ 2 * U ^ 2 * V ^ 2`,
expanding and cancelling the common term `U ^ 2 * V ^ 2 * W ^ 2 * Z ^ 2`
leaves exactly (1). Everything is polynomial over `ℝ` in the atoms
`u 0, u 1, v 0, v 1, w 0, w 1, z 0, z 1, ‖u‖, ‖v‖, ‖w‖, ‖z‖, inner ℝ u v,
inner ℝ w z`, so `linear_combination` (whose check is `ring`) closes it
directly: with `d h` for `h`'s left minus right side,

  goal.diff = W ^ 2 * Z ^ 2 * d (L u v) - U ^ 2 * V ^ 2 * d (L w z) - d (sq C).
-/

theorem Submission.IMO2026P2.antiparallel_sine_sq : ∀ (u v w z : IMO2026P2.Plane), inner ℝ u v * ‖w‖ * ‖z‖ = inner ℝ w z * ‖u‖ * ‖v‖ → ((u 0 * v 1 - u 1 * v 0) * ‖w‖ * ‖z‖) ^ 2 = ((w 0 * z 1 - w 1 * z 0) * ‖u‖ * ‖v‖) ^ 2 := by
  intro u v w z hC
  -- (L) for (u, v) and (w, z): cr² + ip² = ‖·‖²·‖·‖²
  have hLuv := Submission.IMO2026P2.antiparallel_lagrange u v
  have hLwz := Submission.IMO2026P2.antiparallel_lagrange w z
  -- Square (C): (a·W·Z)² = (b·U·V)²
  have hsq := congrArg (fun t => t ^ 2) hC
  -- goal.diff = W²Z²·(p² + a² − U²V²) − U²V²·(q² + b² − W²Z²) − ((aWZ)² − (bUV)²), by expansion
  linear_combination ‖w‖ ^ 2 * ‖z‖ ^ 2 * hLuv - ‖u‖ ^ 2 * ‖v‖ ^ 2 * hLwz - hsq
