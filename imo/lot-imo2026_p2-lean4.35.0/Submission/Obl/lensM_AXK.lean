import Mathlib
import ChallengeDeps
import Submission.Obl.lensM_position
import Submission.Obl.lensM_XL_cross
import Submission.Obl.lensN_angle_AYL
set_option linter.unusedVariables false

/-!
# `Submission.lensM_AXK`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_AXK`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_AXK/`
belong to this obligation.

The proof uses the new child `lensM_XL_cross` (the positional input: the open segment
`L X` crosses the line `A K`) and the reused obligations `o057` (`Submission.lensM_position`,
`L` inside the triangle `A K C`) and `o034` (`Submission.lensN_angle_AYL`, the general
inscribed-angle determination in crossing form).
-/

theorem Submission.lensM_AXK : ∀ (A B C K L O M N X : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O X = dist O A → X ≠ K → Collinear ℝ ({M, K, X} : Set Plane) → dist K X = dist K M + dist M X → dist O M < dist O A → EuclideanGeometry.angle A X K + EuclideanGeometry.angle A L K = Real.pi := by
  intro A B C K L O M N X hABC hM hN hKtri hLtri hKa hLa h1 hO hne hE2 hE3 hOX hXK hcol hbet hinside
  -- `o057`: `L` lies strictly inside the triangle `A K C`
  have hpos : InsideTriangle A K C L :=
    Submission.lensM_position A B C K L M N hABC hM hN hKtri hLtri hKa hLa
  -- the new child: `A ≠ K`, `A, K, L` not collinear, and the segment `L X` meets the line `A K`
  obtain ⟨hAK, hncol, D, hD1, hD2⟩ :=
    Submission.lensM_XL_cross A B C K L M X hABC hM hKtri hpos hcol hbet hXK
  have hncol' : ¬ Collinear ℝ ({A, L, K} : Set Plane) := by
    have hset : ({A, K, L} : Set Plane) = ({A, L, K} : Set Plane) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset] at hncol
  -- `o034` with `(K, L, Y, D) := (L, K, X, D)`: the inscribed-angle determination
  have h := Submission.lensN_angle_AYL A L K O X D hO.2 hO.1 hOX hncol' hD1 hD2
  linarith
