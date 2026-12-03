-- Adapted from: here:o181, session x0659, commit e2ea532.
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.InjectiveDetection
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.GodementInjectives
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Classical

noncomputable section

local instance stalkDetectionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The real coefficient line detects zero vector spaces without a finiteness assumption. -/
theorem realModule_zero_iff_hom_subsingleton (V : ModuleCat.{0} ℝ) :
    IsZero V ↔ Subsingleton (V ⟶ ModuleCat.of ℝ ℝ) := by
  constructor
  · intro h
    exact ⟨fun f g => h.eq_of_src f g⟩
  · intro h
    have hv : ∀ v : V, v = 0 := by
      intro v
      apply (Module.forall_dual_apply_eq_zero_iff ℝ v).mp
      intro φ
      have he := h.elim (ModuleCat.ofHom φ) 0
      simpa using congrArg (fun f : V ⟶ ModuleCat.of ℝ ℝ => f.hom v) he
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun v w => (hv v).trans (hv w).symm⟩

/-- The ordinary skyscraper adjunction detects vanishing of an actual sheaf stalk. -/
theorem stalk_zero_iff_hom_skyscraper_subsingleton (X : TopCat.{0})
    (F : RealSheaf X) (z : X) :
    IsZero (sheafStalk X F z) ↔
      Subsingleton (F ⟶ (skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) := by
  let e := (stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} ℝ) z).homEquiv
    F (ModuleCat.of ℝ ℝ)
  rw [realModule_zero_iff_hom_subsingleton]
  constructor
  · intro h
    exact ⟨fun f g => e.symm.injective (h.elim _ _)⟩
  · intro h
    exact ⟨fun f g => e.injective (h.elim _ _)⟩

/-- Cohomology-stalk vanishing is exactly vanishing of derived maps to a skyscraper single. -/
theorem cohomology_stalk_zero_iff_hom_skyscraper_subsingleton
    (X : TopCat.{0}) (A : Ambient X) (q : ℤ) (z : X) :
    IsZero (sheafStalk X (cohomologySheaf X A q) z) ↔
      Subsingleton (A ⟶ (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ))) := by
  let I : RealSheaf X :=
    (skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)
  letI : Injective I :=
    Submission.Lib.HS304SheafCharacters.skyscraperSheaf_injective z (ModuleCat.of ℝ ℝ)
  rw [stalk_zero_iff_hom_skyscraper_subsingleton,
    plus_hom_subsingleton_iff_cohomology_hom_zero A q I]
  constructor
  · intro h f
    exact h.elim f 0
  · intro h
    exact ⟨fun f g => (h f).trans (h g).symm⟩

end

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
