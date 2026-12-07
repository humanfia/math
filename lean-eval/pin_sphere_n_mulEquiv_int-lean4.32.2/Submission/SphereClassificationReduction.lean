import Submission.SphereFiniteInduction
import Submission.SphereGeneratorTransport

open scoped unitInterval

noncomputable section

namespace Submission.SphereClassificationReduction

open Submission.SphereRegularApprox

variable {m : ℕ}

abbrev CanonicalGroup (m : ℕ) :=
  HomotopyGroup.Pi (m + 1) (UnitSphere m)
    (SphereGenerator.canonicalBasepoint m)

/-- The regularization and finite-fiber induction reduce surjectivity of the
canonical generator's power map to the singleton-fiber case. -/
theorem canonicalZPowersHom_surjective_of_singleton
    (hsingleton :
      ∀ (p : GenLoop (Fin (m + 1)) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m))
        (hfinite :
          {t | p t =
            -(SphereGenerator.canonicalBasepoint m)}.Finite),
        hfinite.toFinset.card = 1 →
          ∃ z : ℤ, (Quotient.mk' p : CanonicalGroup m) =
            SphereGenerator.canonicalGeneratorClass m ^ z) :
    Function.Surjective
      (zpowersHom (CanonicalGroup m)
        (SphereGenerator.canonicalGeneratorClass m)) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ p =>
      obtain ⟨a, y, hy, hregular, hp, hfinite⟩ :=
        SphereRegularApprox.exists_regularization p
      obtain ⟨z, hz⟩ :=
        SphereFiniteInduction.exists_zpow_of_finite_antipode_fiber
          (SphereGenerator.canonicalGeneratorClass m)
          hsingleton (SphereRegularApprox.regularizedGenLoop a y hy)
          hfinite
      refine ⟨Multiplicative.ofAdd z, ?_⟩
      rw [zpowersHom_apply]
      exact hz.symm.trans (Quotient.sound hp).symm

/-- Once canonical surjectivity is known, it transports to the explicit
generator at every basepoint. -/
theorem generatorZPowersHomAt_surjective_of_singleton
    (x : UnitSphere m)
    (hsingleton :
      ∀ (p : GenLoop (Fin (m + 1)) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m))
        (hfinite :
          {t | p t =
            -(SphereGenerator.canonicalBasepoint m)}.Finite),
        hfinite.toFinset.card = 1 →
          ∃ z : ℤ, (Quotient.mk' p : CanonicalGroup m) =
            SphereGenerator.canonicalGeneratorClass m ^ z) :
    Function.Surjective
      (SphereGenerator.generatorZPowersHomAt m x) := by
  intro g
  obtain ⟨z, hz⟩ :=
    canonicalZPowersHom_surjective_of_singleton hsingleton
      ((SphereGeneratorTransport.basepointMulEquiv m x).symm g)
  refine ⟨z, ?_⟩
  calc
    SphereGenerator.generatorZPowersHomAt m x z =
        SphereGeneratorTransport.basepointMulEquiv m x
          (zpowersHom (CanonicalGroup m)
            (SphereGenerator.canonicalGeneratorClass m) z) :=
      (SphereGeneratorTransport.basepointMulEquiv_zpowers m x z).symm
    _ = SphereGeneratorTransport.basepointMulEquiv m x
          ((SphereGeneratorTransport.basepointMulEquiv m x).symm g) :=
      congrArg (SphereGeneratorTransport.basepointMulEquiv m x) hz
    _ = g :=
      (SphereGeneratorTransport.basepointMulEquiv m x).apply_symm_apply g

end Submission.SphereClassificationReduction
