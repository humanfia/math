-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ClosedSubsetDerived.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetSheaf
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf Submission.Lib.HS304SheafWitt

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance closedSubsetDerivedDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance closedSubsetDerivedPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- Closed injective maps have exact direct image: each fiber has at most
one point, so the accepted compact zero-dimensional fiber theorem applies. -/
theorem closed_injective_pushforward_exact (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X] (f : X ⟶ Y) (hf : IsClosedMap f)
    (hinj : Function.Injective f) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).PreservesHomology := by
  have hs (y : Y) : (f ⁻¹' {y}).Subsingleton := by
    intro x hx z hz
    apply hinj
    exact hx.trans hz.symm
  apply closed_zeroDimensional_pushforward_exact R f hf
  · intro y
    exact (hs y).isCompact
  · intro y
    let : Subsingleton (f ⁻¹' {y}) := ⟨fun x z => Subtype.ext (hs y x.2 z.2)⟩
    infer_instance

def realConstantLocallyConstantIso (X : TopCat.{0}) :
    realConstant X ≅ locallyConstantModuleSheaf ℝ ℝ X :=
  Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X

/-- Exact closed direct image of a constant complex is the actual direct
image coefficient sheaf in degree zero. -/
def closedConstantDerivedIso {X Y : TopCat.{0}} [T2Space X]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hinj : Function.Injective f) :
    (derivedPush f).obj (realConstantComplex X) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
        (locallyConstantPushforward ℝ ℝ f) := by
  let := closed_injective_pushforward_exact ℝ f hf hinj
  exact Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f) 0 (realConstant X) ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).mapIso
        ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).mapIso (realConstantLocallyConstantIso X))

/-- A homeomorphism over the base identifies the actual direct-image
coefficient sheaves, by the two ordinary precomposition maps on sections. -/
def locallyConstantPushIsoOfHomeomorph (R : Type) [CommRing R]
    {X Y Z : TopCat.{0}} (e : X ≃ₜ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : ∀ x, g (e x) = f x) :
    locallyConstantPushforward R R f ≅ locallyConstantPushforward R R g where
  hom := { hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ R
      (show C(g ⁻¹' (U.unop : Set Z), f ⁻¹' (U.unop : Set Z)) from
        ⟨fun y => ⟨e.symm y.1, by
          change f (e.symm y.1) ∈ U.unop
          rw [← h, e.apply_symm_apply]
          exact y.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl } }
  inv := { hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ R
      (show C(f ⁻¹' (U.unop : Set Z), g ⁻¹' (U.unop : Set Z)) from
        ⟨fun x => ⟨e x.1, by
          change g (e x.1) ∈ U.unop
          rw [h]
          exact x.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl } }
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change LocallyConstant (f ⁻¹' (U.unop : Set Z)) R at s
    apply LocallyConstant.ext
    intro x
    change s ⟨e.symm (e x.1), _⟩ = s x
    congr 1
    exact Subtype.ext (e.symm_apply_apply x.1)
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change LocallyConstant (g ⁻¹' (U.unop : Set Z)) R at s
    apply LocallyConstant.ext
    intro x
    change s ⟨e (e.symm x.1), _⟩ = s x
    congr 1
    exact Subtype.ext (e.apply_symm_apply x.1)

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
