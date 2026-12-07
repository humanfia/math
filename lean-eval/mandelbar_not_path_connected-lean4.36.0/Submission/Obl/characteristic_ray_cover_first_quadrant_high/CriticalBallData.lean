import Submission.Port.RealIrreducible
import Mathlib.Data.Int.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-! Integer arithmetic for critical-orbit enclosure certificates.
The formulas and scale come unchanged from workspace o064 commit 3cb8a99.
Analytic soundness is in CriticalBallCertificate. -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

def criticalBallScale : ℤ := 1208925819614629174706176

structure CriticalBall where
  x : ℤ
  y : ℤ
  radius : ℤ

scoped instance : DecidableEq CriticalBall := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (CriticalBall.mk.injEq _ _ _ _ _ _)).symm

def CriticalBall.normSq (D : CriticalBall) : ℤ := D.x ^ 2 + D.y ^ 2

def CriticalBall.imageSq (P D E : CriticalBall) : ℤ :=
  (D.x ^ 2 - D.y ^ 2 + (P.x - E.x) * criticalBallScale) ^ 2 +
    (-2 * D.x * D.y + (P.y - E.y) * criticalBallScale) ^ 2

def CriticalBall.Step (P D E : CriticalBall) (upper error : ℤ) : Prop :=
  0 ≤ D.radius ∧ 0 ≤ upper ∧ D.normSq ≤ upper ^ 2 ∧ 0 ≤ error ∧
    P.imageSq D E ≤ error ^ 2 * criticalBallScale ^ 2 ∧
    (2 * upper * D.radius + D.radius ^ 2) + (error + P.radius) * criticalBallScale ≤
      E.radius * criticalBallScale

scoped instance criticalBallStepDecidable (P D E : CriticalBall) (upper error : ℤ) :
    Decidable (CriticalBall.Step P D E upper error) := inferInstanceAs (Decidable (_ ∧ _))

def CriticalBall.Escapes (D : CriticalBall) : Prop :=
  0 ≤ D.radius + 2 * criticalBallScale ∧
    (D.radius + 2 * criticalBallScale) ^ 2 < D.normSq

scoped instance criticalBallEscapesDecidable (D : CriticalBall) : Decidable D.Escapes :=
  inferInstanceAs (Decidable (_ ∧ _))

structure CriticalBallStep where
  next : CriticalBall
  upper : ℤ
  error : ℤ

def criticalBallRun (P D : CriticalBall) : List CriticalBallStep → Bool
  | [] => decide D.Escapes
  | s :: ss => decide (CriticalBall.Step P D s.next s.upper s.error) && criticalBallRun P s.next ss

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
