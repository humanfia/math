import Submission.HomotopyMap
import Submission.SphereGenerator

noncomputable section

namespace Submission.SphereGeneratorTransport

open Submission.HomotopyMap

abbrev UnitSphere (m : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1

/-- Transport from the canonical south pole to an arbitrary basepoint. -/
def basepointMulEquiv (m : ℕ) (x : UnitSphere m) :
    HomotopyGroup.Pi (m + 1) (UnitSphere m)
        (SphereGenerator.canonicalBasepoint m) ≃*
      HomotopyGroup.Pi (m + 1) (UnitSphere m) x :=
  homotopyGroupMulEquiv
    (SphereGenerator.rotateToBasepointHomeomorph m x)
    (SphereGenerator.rotateToBasepoint_canonicalBasepoint m x)

@[simp]
theorem basepointMulEquiv_canonicalGeneratorClass
    (m : ℕ) (x : UnitSphere m) :
    basepointMulEquiv m x
        (SphereGenerator.canonicalGeneratorClass m) =
      SphereGenerator.generatorClassAt m x :=
  rfl

@[simp]
theorem basepointMulEquiv_zpowers
    (m : ℕ) (x : UnitSphere m) (z : Multiplicative ℤ) :
    basepointMulEquiv m x
        (zpowersHom
          (HomotopyGroup.Pi (m + 1) (UnitSphere m)
            (SphereGenerator.canonicalBasepoint m))
          (SphereGenerator.canonicalGeneratorClass m) z) =
      SphereGenerator.generatorZPowersHomAt m x z := by
  rw [zpowersHom_apply, map_zpow,
    basepointMulEquiv_canonicalGeneratorClass]
  rfl

/-- Bijectivity of the canonical generator's power map transports to every
basepoint of the sphere. -/
theorem generatorZPowersHomAt_bijective
    (m : ℕ) (x : UnitSphere m)
    (hcanonical :
      Function.Bijective
        (zpowersHom
          (HomotopyGroup.Pi (m + 1) (UnitSphere m)
            (SphereGenerator.canonicalBasepoint m))
          (SphereGenerator.canonicalGeneratorClass m))) :
    Function.Bijective
      (SphereGenerator.generatorZPowersHomAt m x) := by
  constructor
  · intro a b hab
    apply hcanonical.1
    apply (basepointMulEquiv m x).injective
    simpa only [basepointMulEquiv_zpowers] using hab
  · intro y
    obtain ⟨z, hz⟩ :=
      hcanonical.2 ((basepointMulEquiv m x).symm y)
    refine ⟨z, ?_⟩
    calc
      SphereGenerator.generatorZPowersHomAt m x z =
          basepointMulEquiv m x
            (zpowersHom
              (HomotopyGroup.Pi (m + 1) (UnitSphere m)
                (SphereGenerator.canonicalBasepoint m))
              (SphereGenerator.canonicalGeneratorClass m) z) :=
        (basepointMulEquiv_zpowers m x z).symm
      _ = basepointMulEquiv m x ((basepointMulEquiv m x).symm y) :=
        congrArg (basepointMulEquiv m x) hz
      _ = y := (basepointMulEquiv m x).apply_symm_apply y

end Submission.SphereGeneratorTransport
