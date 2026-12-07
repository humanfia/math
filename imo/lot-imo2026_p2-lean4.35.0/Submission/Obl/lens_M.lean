import Mathlib
import ChallengeDeps
import Submission.Obl.lensM_MK
import Submission.Obl.lensM_inside
import Submission.Obl.lensM_AXK
import Submission.Obl.lensM_MX
import Submission.Obl.lensM_ne
set_option linter.unusedVariables false

/-!
# `Submission.lens_M`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lens_M`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lens_M/`
belong to this obligation.
-/

theorem Submission.lens_M : ∀ (A B C K L O M N X : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O X = dist O A → X ≠ K → Collinear ℝ ({M, K, X} : Set Plane) → dist K X = dist K M + dist M X → dist M K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) = dist A B / 2 * Real.sin (EuclideanGeometry.angle K B A) ∧ dist M X * Real.sin (EuclideanGeometry.angle A L K) = dist A B / 2 * Real.sin (EuclideanGeometry.angle A L K - EuclideanGeometry.angle L C K) ∧ Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle A L K) ≠ 0 := by
  intro A B C K L O M N X hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hOX hXK hcol hbtw
  -- `M` lies strictly inside `Γ = (A K L)`
  have hinside : dist O M < dist O A :=
    Submission.lensM_inside A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  -- the inscribed-angle determination `∠AXK + ∠ALK = π`
  have hAXK : EuclideanGeometry.angle A X K + EuclideanGeometry.angle A L K = Real.pi :=
    Submission.lensM_AXK A B C K L O M N X hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
      hOX hXK hcol hbtw hinside
  exact ⟨Submission.lensM_MK A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3,
    Submission.lensM_MX A B C K L O M N X hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
      hOX hXK hcol hbtw hinside hAXK,
    Submission.lensM_ne A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3⟩
