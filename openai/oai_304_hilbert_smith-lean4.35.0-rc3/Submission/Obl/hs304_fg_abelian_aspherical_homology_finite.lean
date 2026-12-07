import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_aspherical_singular_group_homology
import Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients
set_option linter.unusedVariables false

/-!
# `Submission.hs304_fg_abelian_aspherical_homology_finite`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_fg_abelian_aspherical_homology_finite`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_fg_abelian_aspherical_homology_finite/`
belong to this obligation.
-/

theorem Submission.hs304_fg_abelian_aspherical_homology_finite : ∀ (X : Type) [TopologicalSpace X] (x : X), PathConnectedSpace X → (∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) → Group.FG (HomotopyGroup.Pi 1 X x) → (∀ a b : HomotopyGroup.Pi 1 X x, a * b = b * a) → ∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (X))) := by
  intro X _ x hconnected haspherical hfg hcomm q
  letI : CommGroup (HomotopyGroup.Pi 1 X x) :=
    { (inferInstance : Group (HomotopyGroup.Pi 1 X x)) with
      mul_comm := hcomm }
  letI : Module.Finite ℤ
      (groupHomology (Rep.trivial ℤ (HomotopyGroup.Pi 1 X x) ℤ) q) :=
    Submission.hs304_fg_abelian_group_homology_finite_coefficients
      (HomotopyGroup.Pi 1 X x) hfg
      (Rep.trivial ℤ (HomotopyGroup.Pi 1 X x) ℤ) inferInstance q
  obtain ⟨e⟩ := Submission.hs304_aspherical_singular_group_homology
    X x hconnected haspherical q
  exact Module.Finite.equiv e.symm
