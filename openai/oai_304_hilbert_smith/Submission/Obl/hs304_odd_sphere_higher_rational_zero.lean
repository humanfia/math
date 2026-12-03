import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_integral_em_odd_existence
import Submission.Obl.hs304_odd_em_rational_homology_comparison
import Submission.Obl.hs304_rational_homology_whitehead_injective
import Submission.Obl.hs304_odd_sphere_higher_rational_zero.SphereTopology
set_option linter.unusedVariables false

/-!
# `Submission.hs304_odd_sphere_higher_rational_zero`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_odd_sphere_higher_rational_zero`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_odd_sphere_higher_rational_zero/`
belong to this obligation.
-/

theorem Submission.hs304_odd_sphere_higher_rational_zero : ∀ (j k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), Subsingleton (TensorProduct ℤ ℚ (Additive (HomotopyGroup.Pi (2 * j + k + 4) (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) x))) := by
  intro j k x
  obtain ⟨Y, hY, hTop, hOther⟩ := Submission.hs304_integral_em_odd_existence j
  obtain ⟨f, hf⟩ :=
    Submission.hs304_odd_em_rational_homology_comparison j Y hY hTop hOther
  have hSphere : SimplyConnectedSpace
      (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) :=
    Submission.Obl.hs304_odd_sphere_higher_rational_zero.sphere_simplyConnectedSpace
      (2 * j + 1)
  have hinj := Submission.hs304_rational_homology_whitehead_injective
    _ _ hSphere hY f hf (2 * j + k + 2) x
  have : Subsingleton (HomotopyGroup.Pi (2 * j + k + 4) Y (f x)) :=
    hOther (2 * j + k + 2) (f x) (by omega)
  exact Function.Injective.subsingleton hinj
