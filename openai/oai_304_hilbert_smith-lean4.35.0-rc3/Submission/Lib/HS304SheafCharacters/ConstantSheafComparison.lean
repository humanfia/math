-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.LocallyConstantSheaf
import Submission.Lib.HS304SheafCharacters.ModuleSheafColimits
import Submission.Lib.HS304SheafCharacters.SheafScalarRestriction
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Sheafify

/-!
# The concrete locally constant sheaf is the canonical constant sheaf

The constant-presheaf map is bijective on stalks. Its extension across
sheafification therefore identifies the concrete coefficient model with
Mathlib's canonical constant sheaf on an arbitrary topological space.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (K : Type) [Field K] (X : TopCat.{0})

/-- A constant coefficient defines a locally constant section on every open. -/
def constantToLocallyConstant :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of K K) ⟶ locallyConstantModulePresheaf K X where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ K)
  naturality := by intros; rfl

/-- The constant-presheaf map is injective on every stalk, including when
some open sets are empty. -/
theorem constantToLocallyConstant_stalk_injective (x : X) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map
      (constantToLocallyConstant K X)) := by
  let P : TopCat.Presheaf (ModuleCat.{0} K) X := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of K K)
  let L := locallyConstantModulePresheaf K X
  intro s t hst
  obtain ⟨U, hxU, c, rfl⟩ := P.exists_germ_eq s
  obtain ⟨V, hxV, d, rfl⟩ := P.exists_germ_eq t
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
  obtain ⟨W, hxW, iWU, iWV, heq⟩ := L.germ_eq x hxU hxV _ _ hst
  have hcd : c = d := congrArg (fun f : LocallyConstant W K => f ⟨x, hxW⟩) heq
  have heq' : P.map iWU.op c = P.map iWV.op d := hcd
  simpa only [TopCat.Presheaf.germ_res_apply] using congrArg (P.germ W x hxW) heq'

/-- Local constancy gives a constant representative near the point. -/
theorem constantToLocallyConstant_stalk_surjective (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map
      (constantToLocallyConstant K X)) := by
  let P : TopCat.Presheaf (ModuleCat.{0} K) X := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of K K)
  let L := locallyConstantModulePresheaf K X
  intro v
  obtain ⟨U, hxU, s, rfl⟩ := L.exists_germ_eq v
  let f : LocallyConstant U K := s
  obtain ⟨V, hV, hxV, hconst⟩ := f.isLocallyConstant.exists_open ⟨x, hxU⟩
  let W : Opens X := ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtype_val _ hV⟩
  have hWU : W ≤ U := by rintro _ ⟨z, hz, rfl⟩; exact z.2
  have hxW : x ∈ W := ⟨⟨x, hxU⟩, hxV, rfl⟩
  refine ⟨P.germ W x hxW (f ⟨x, hxU⟩), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    ← L.germ_res_apply (homOfLE hWU) x hxW s]
  congr 1
  apply LocallyConstant.ext
  intro z
  obtain ⟨w, hw, he⟩ := z.2
  change f ⟨x, hxU⟩ = f ⟨z.1, hWU z.2⟩
  have hz : w = (⟨z.1, hWU z.2⟩ : U) := Subtype.ext he
  rw [← hz]
  exact (hconst w hw).symm

/-- The canonical map from sheafification to the concrete coefficient model. -/
def canonicalConstantToLocallyConstant :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj (ModuleCat.of K K) ⟶
      locallyConstantModuleSheaf K X :=
  ⟨sheafifyLift (Opens.grothendieckTopology X) (constantToLocallyConstant K X)
    (locallyConstantModuleSheaf K X).property⟩

/-- The sheafification comparison is an isomorphism, as detected on stalks. -/
theorem canonicalConstantToLocallyConstant_isIso :
    IsIso (canonicalConstantToLocallyConstant K X) := by
  have h : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map
      (canonicalConstantToLocallyConstant K X).hom) := by
    intro x
    let P : TopCat.Presheaf (ModuleCat.{0} K) X :=
      (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of K K)
    let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x
    have hunit : IsIso (S.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} K) P
    have hconst : IsIso (S.map (constantToLocallyConstant K X)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨constantToLocallyConstant_stalk_injective K X x,
          constantToLocallyConstant_stalk_surjective K X x⟩
    have hcomp : S.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P) ≫
        S.map (canonicalConstantToLocallyConstant K X).hom =
        S.map (constantToLocallyConstant K X) := by
      rw [← S.map_comp]
      exact congrArg S.map (toSheafify_sheafifyLift _ _ _)
    have heq : S.map (canonicalConstantToLocallyConstant K X).hom =
        inv (S.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) ≫
          S.map (constantToLocallyConstant K X) := by
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

/-- The canonical constant coefficient sheaf is the concrete locally constant model. -/
def constantSheafLocallyConstantIso :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj (ModuleCat.of K K) ≅
      locallyConstantModuleSheaf K X := by
  letI := canonicalConstantToLocallyConstant_isIso K X
  exact asIso (canonicalConstantToLocallyConstant K X)

variable {R : Type} [Field R]

/-- The same comparison after restriction of coefficients, with the canonical
constant sheaf on the restricted coefficient module. -/
def restrictedConstantSheafLocallyConstantIso (f : R →+* K) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of K K)) ≅
      (moduleSheafRestrictScalars f X).obj (locallyConstantModuleSheaf K X) :=
  ((constantCommuteCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars f)).app (ModuleCat.of K K)).symm ≪≫
    (moduleSheafRestrictScalars f X).mapIso (constantSheafLocallyConstantIso K X)

end

end Submission.Lib.HS304SheafCharacters
