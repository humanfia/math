import Mathlib

/-!
# The explicit second variation of the three-point test (o040)

Notation of Prop 2.5 (parent o030, PROOF.md).  For a triple `(x, y, z)` with
`c = (x + y) / 2`, `h = z - c`, `r = ‖x - y‖ > 0`, `f(r) = r - r √r / 8`, the SR direction
`σ = (p1, p2, p0)` moves

* the separation `x - y` along itself with speed `r' = 2 a`, where
  `a = B(c) (1 - 3 √r / 16) - 2 ‖h‖² / r³` (`slope`);
* the midpoint with velocity `w = P + (f(r) / 2) ∇B(c) - h / r²` (`cVel`);
* the displacement with velocity `k = -(f(r) / 2) ∇B(c)` (`hVel`).

`secondVar B P c h r` is the second derivative of the test along that line:
the penalty part `2‖k‖²/r² - 8 r' ⟪h,k⟫/r³ + 6 r'² ‖h‖²/r⁴` plus the weight part
`-3 B(c) a² / (8 √r) + 4 a f'(r) DB(c)[w] + f(r) D²B(c)[w,w]`.
-/

namespace Submission.Obl.iharm_three_point_second_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The radial profile `f(r) = r - r √r / 8`. -/
noncomputable def flatR (r : ℝ) : ℝ := r - r * Real.sqrt r / 8

/-- Its derivative `f'(r) = 1 - 3 √r / 16`. -/
noncomputable def flatR' (r : ℝ) : ℝ := 1 - 3 * Real.sqrt r / 16

/-- The gradient of `B` at `c`. -/
noncomputable def grad (B : E → ℝ) (c : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ B c)

/-- The radial coefficient `a = B(c) f'(r) - 2 ‖h‖² / r³`. -/
noncomputable def slope (B : E → ℝ) (c h : E) (r : ℝ) : ℝ :=
  B c * flatR' r - 2 * ‖h‖ ^ 2 / r ^ 3

/-- The velocity of the midpoint along the SR direction. -/
noncomputable def cVel (B : E → ℝ) (P c h : E) (r : ℝ) : E :=
  P + (flatR r / 2) • grad B c - (1 / r ^ 2) • h

/-- The velocity of the displacement `z - c` along the SR direction. -/
noncomputable def hVel (B : E → ℝ) (c : E) (r : ℝ) : E :=
  -(flatR r / 2) • grad B c

/-- The second variation of the localized penalty `‖h‖² / r²`. -/
noncomputable def penaltyVar (h k : E) (r v : ℝ) : ℝ :=
  2 * ‖k‖ ^ 2 / r ^ 2 - 8 * v * inner ℝ h k / r ^ 3 + 6 * v ^ 2 * ‖h‖ ^ 2 / r ^ 4

/-- The second variation of the weight `B(c) f(r)`. -/
noncomputable def weightVar (B : E → ℝ) (c w : E) (r a : ℝ) : ℝ :=
  -3 * B c * a ^ 2 / (8 * Real.sqrt r) + 4 * a * flatR' r * fderiv ℝ B c w +
    flatR r * fderiv ℝ (fderiv ℝ B) c w w

/-- The second variation of the three-point test along the SR direction. -/
noncomputable def secondVar (B : E → ℝ) (P c h : E) (r : ℝ) : ℝ :=
  penaltyVar h (hVel B c r) r (2 * slope B c h r) +
    weightVar B c (cVel B P c h r) r (slope B c h r)

end Submission.Obl.iharm_three_point_second_variation
