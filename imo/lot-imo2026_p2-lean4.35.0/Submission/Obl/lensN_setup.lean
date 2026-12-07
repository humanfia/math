import Mathlib
import ChallengeDeps
import Submission.Obl.lensN_K_inside_angle
import Submission.Obl.lensN_crossing
import Submission.Obl.lensN_noncollinear
set_option linter.unusedVariables false

/-!
# `Submission.lensN_setup`

The glue of the split of `o033`.  It proves the frozen statement from the three
children:

* `Submission.lensN_K_inside_angle` : the ray `AK` lies strictly inside the angle `BAL`;
* `Submission.lensN_crossing` : given that, the segment `KY` meets the line `AL` in a
  point `D` strictly between `K` and `Y`;
* `Submission.lensN_noncollinear` : `A, K, L` are not collinear.

The hypotheses `h1`, `hne`, `E2`, `E3` and `dist O Y = dist O A` are not needed for this
obligation (they only make the configuration rigid); they are bound and left unused.
-/

theorem Submission.lensN_setup : ∀ (A B C K L O M N Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O Y = dist O A → Y ≠ L → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → ¬ Collinear ℝ ({A, K, L} : Set Plane) ∧ ∃ D : Plane, Sbtw ℝ K D Y ∧ Collinear ℝ ({A, L, D} : Set Plane) := by
  intro A B C K L O M N Y hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hOY hYne hYcol hYord
  have hInside : InsideAngle B A L K :=
    Submission.lensN_K_inside_angle A B C M N K L hABC hM hN hK hL hKa hLa
  exact ⟨Submission.lensN_noncollinear A B C M N K L O hABC hM hN hK hL hKa hLa hO,
    Submission.lensN_crossing A B C N K L Y hABC hN hL hInside hYcol hYord hYne⟩
