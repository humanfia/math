import Submission.SphereDegreeInvariant

open scoped unitInterval

noncomputable section

namespace Submission.SphereDegreeNormalization

open Submission.SphereDegreeClose
open Submission.SphereDegreeIntegral
open Submission.SphereDegreeInvariant
open Submission.SphereFineApprox
open Submission.SphereRegularApprox
open Submission.SmoothSphereApprox

variable {m : ℕ}

private theorem canonicalBasepoint_ne_zero :
    (SphereGenerator.canonicalBasepoint m : Target m) ≠ 0 := by
  intro hzero
  have hnorm :=
    SphereGenerator.sphere_norm_eq_one m
      (SphereGenerator.canonicalBasepoint m)
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-- The literal fixed raw map is a controlled smooth approximation of the
fixed generalized loop. -/
def constApproximation :
    SphereFineApprox.Approximation
      (GenLoop.const :
        GenLoop (Fin (m + 1)) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) where
  toApproximation := {
    raw := fun _ => (SphereGenerator.canonicalBasepoint m : Target m)
    contDiff_raw := contDiff_const
    raw_ne_zero := fun _ => canonicalBasepoint_ne_zero
    representative := GenLoop.const
    representative_apply := fun _ => by
      symm
      exact NormedSpace.normalize_eq_self_of_norm_eq_one
        (SphereGenerator.sphere_norm_eq_one m
          (SphereGenerator.canonicalBasepoint m))
    homotopic := GenLoop.Homotopic.refl _
  }
  raw_close := fun v => by
    change
      dist (SphereGenerator.canonicalBasepoint m : Target m)
        ((CubeCollar.collared
          (GenLoop.const :
            GenLoop (Fin (m + 1)) (UnitSphere m)
              (SphereGenerator.canonicalBasepoint m))
          (project v) : UnitSphere m) : Target m) < 1 / 8
    simp [CubeCollar.collared, GenLoop.const]
  raw_eq_basepoint_on_collar := fun _ _ => rfl

@[simp]
theorem normalized_constApproximation (v : CubeAmbient m) :
    normalized (constApproximation (m := m)) v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  unfold normalized constApproximation
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (SphereGenerator.sphere_norm_eq_one m
      (SphereGenerator.canonicalBasepoint m))

@[simp]
theorem mapDensity_normalized_constApproximation (v : CubeAmbient m) :
    mapDensity (normalized (constApproximation (m := m))) v = 0 := by
  have hfun :
      normalized (constApproximation (m := m)) =
        fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
    funext w
    exact normalized_constApproximation w
  rw [hfun]
  simp [mapDensity, mapPulledVolume]
  rw [SphereDegreeForm.determinantForm_apply]
  apply Matrix.det_eq_zero_of_column_eq_zero 1
  intro i
  simp

@[simp]
theorem degree_constApproximation :
    degree (constApproximation (m := m)) = 0 := by
  unfold degree mapDegree
  simp

@[simp]
theorem classDegree_one :
    classDegree
      (1 : HomotopyGroup.Pi (m + 1) (UnitSphere m)
        (SphereGenerator.canonicalBasepoint m)) = 0 := by
  change
    degree
      (chosenApproximation
        (GenLoop.const :
          GenLoop (Fin (m + 1)) (UnitSphere m)
            (SphereGenerator.canonicalBasepoint m))) = 0
  exact
    (degree_eq_of_same_loop
      (chosenApproximation
        (GenLoop.const :
          GenLoop (Fin (m + 1)) (UnitSphere m)
            (SphereGenerator.canonicalBasepoint m)))
      constApproximation).trans degree_constApproximation

end Submission.SphereDegreeNormalization
