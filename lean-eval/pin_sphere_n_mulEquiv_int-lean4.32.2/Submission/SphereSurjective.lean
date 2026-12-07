import Submission.SphereGeneratorTransport
import Submission.SphereRegularSingleton

noncomputable section

namespace Submission.SphereSurjective

open Submission.SphereRegularApprox

variable {m : ℕ}

abbrev CanonicalGroup (m : ℕ) :=
  HomotopyGroup.Pi (m + 1) (UnitSphere m)
    (SphereGenerator.canonicalBasepoint m)

theorem canonicalGeneratorZPowersHom_surjective :
    Function.Surjective
      (zpowersHom (CanonicalGroup m)
        (SphereGenerator.canonicalGeneratorClass m)) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ p =>
      obtain ⟨a, y, hy, hregular, hp, hfinite⟩ :=
        exists_regularization p
      have hlocal :
          SphereRegularLocal.HasRegularAntipode
            (regularizedGenLoop a y hy) :=
        SphereRegularLocal.regularizedGenLoop_hasRegularAntipode
          a hy hregular
      obtain ⟨z, hz⟩ :=
        SphereRegularFinite.exists_zpow_of_finite_regular_antipode_fiber
          (SphereGenerator.canonicalGeneratorClass m)
          SphereRegularSingleton.singleton_regular_exists_zpow
          (regularizedGenLoop a y hy) hfinite hlocal
      refine ⟨Multiplicative.ofAdd z, ?_⟩
      rw [zpowersHom_apply]
      exact hz.symm.trans (Quotient.sound hp).symm

theorem generatorZPowersHomAt_surjective
    (x : UnitSphere m) :
    Function.Surjective
      (SphereGenerator.generatorZPowersHomAt m x) := by
  intro g
  obtain ⟨z, hz⟩ :=
    canonicalGeneratorZPowersHom_surjective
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

end Submission.SphereSurjective
