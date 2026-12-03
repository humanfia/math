-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ConstantPullback.lean.
-- Original provenance comments are retained below.
import Submission.Lib.HS304TestTopology.CanonicalConstants
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Canonical inverse image of constant module coefficients, normalized
by the actual sheafification and inverse-image adjunction units. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304TestTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

private def opensTopTerminal (X : TopCat.{0}) : Limits.IsTerminal (⊤ : Opens X) :=
  Limits.IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

def constantModulePullbackIso (R : Type) [Ring R] {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⋙
        TopCat.Sheaf.pullback (ModuleCat.{0} R) f ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R) :=
  Adjunction.leftAdjointUniq
    ((constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} R) (opensTopTerminal Y)).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f))
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} R) (opensTopTerminal X))

theorem constantModulePullbackIso_hom (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f).homEquiv _ _
        ((constantModulePullbackIso R f).hom.app A) = constantModulePush R A f := by
  let aY := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} R) (opensTopTerminal Y)
  let aX := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} R) (opensTopTerminal X)
  let aF := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f
  apply (aY.homEquiv A _).injective
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (aY.comp aF) aX A
  rw [Adjunction.comp_homEquiv] at h
  change (aY.homEquiv A _) ((aF.homEquiv _ _)
    ((constantModulePullbackIso R f).hom.app A)) = aX.unit.app A at h
  rw [h]
  change (constantModuleUnit R A X).app (op ⊤) =
    (constantModuleUnit R A Y).app (op ⊤) ≫ (constantModulePush R A f).hom.app (op ⊤)
  exact (congr_app (constantModulePush_unit R A f) (op ⊤)).symm

/-- The actual adjoint transpose of the normalized constant-coefficient map. -/
def canonicalConstantPullbackMap (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) f).obj (constantModuleSheaf R A Y) ⟶
      constantModuleSheaf R A X :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f).homEquiv _ _).symm
    (constantModulePush R A f)

theorem canonicalConstantPullbackMap_eq (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    canonicalConstantPullbackMap R A f = (constantModulePullbackIso R f).hom.app A := by
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f).homEquiv _ _).injective
  simp only [canonicalConstantPullbackMap, Equiv.apply_symm_apply, constantModulePullbackIso_hom]

theorem canonicalConstantPullbackMap_isIso (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) : IsIso (canonicalConstantPullbackMap R A f) := by
  rw [canonicalConstantPullbackMap_eq]
  infer_instance

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
