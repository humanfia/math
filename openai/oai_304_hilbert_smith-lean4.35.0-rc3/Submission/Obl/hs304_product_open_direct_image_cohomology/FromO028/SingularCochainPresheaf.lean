-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainPresheaf.lean.
-- Original provenance comments are retained below.
import Submission.Lib.HS304Transgression.CupCochains
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Sheaves.Flasque

/-!
# The actual singular cochain presheaf

The simplicial cochains from the accepted transgression package are made
functorial and applied to the singular simplicial sets of opens. Every
restriction in each degree is surjective by extension of cochain values.
This assertion concerns the presheaf; sheafification and the augmented
resolution are separate steps.
-/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularSheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304Transgression.CupProduct
open scoped Simplicial

noncomputable section

variable (R : Type) [CommRing R]

/-- Pullback of the actual cosimplicial cochain module. -/
def cosimplicialPullback {X Y : SSet.{0}} (f : X ⟶ Y) :
    cosimplicialCochains R Y ⟶ cosimplicialCochains R X where
  app n := ModuleCat.ofHom
    { toFun := fun c => c ∘ f.app (op n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality {a b} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext σ
    exact congrArg c (ConcreteCategory.congr_hom (f.naturality i.op) σ).symm

/-- Cochains as an actual contravariant cosimplicial-module functor. -/
def cosimplicialCochainFunctor : SSet.{0}ᵒᵖ ⥤ CosimplicialObject (ModuleCat.{0} R) where
  obj X := cosimplicialCochains R X.unop
  map f := cosimplicialPullback R f.unop
  map_id X := by ext n c; rfl
  map_comp f g := by ext n c; rfl

/-- Contravariant singular cochain complexes, with their actual alternating
face differential. -/
def cochainFunctor : SSet.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  cosimplicialCochainFunctor R ⋙ AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} R)

/-- The actual complexes on opens, with contravariant restriction maps. -/
def cochainsOnOpens (X : TopCat.{0}) : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  ((Opens.toTopCat X) ⋙ TopCat.toSSet).op ⋙ cochainFunctor R

/-- The module-valued presheaf of singular cochains in one degree. -/
def cochainPresheaf (X : TopCat.{0}) (n : ℕ) : TopCat.Presheaf (ModuleCat.{0} R) X :=
  cochainsOnOpens R X ⋙ HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n

/-- Restriction is exactly precomposition with inclusion of singular simplices. -/
theorem cochainPresheaf_map_apply (X : TopCat.{0}) (n : ℕ) {U V : Opens X} (i : U ⟶ V)
    (c : (cochainPresheaf R X n).obj (op V))
    (σ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).obj (op ⦋n⦌)) :
    (cochainPresheaf R X n).map i.op c σ =
      c ((TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌) σ) := rfl

/-- Open inclusions give injective maps on the actual singular simplices. -/
theorem inclusion_simplices_injective (X : TopCat.{0}) (n : ℕ)
    {U V : Opens X} (i : U ⟶ V) :
    Function.Injective ((TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌)) := by
  haveI : Mono ((Opens.toTopCat X).map i) := (TopCat.mono_iff_injective _).mpr
    (fun a b h => Subtype.ext (congrArg (fun v : V => v.val) h))
  haveI : Mono (TopCat.toSSet.map ((Opens.toTopCat X).map i)) := inferInstance
  exact CategoryTheory.injective_of_mono _

/-- Any singular cochain on the smaller open extends as a cochain on the
larger open, by assigning zero to the remaining simplices. -/
theorem cochainPresheaf_restriction_surjective (X : TopCat.{0}) (n : ℕ)
    {U V : Opens X} (i : U ⟶ V) :
    Function.Surjective ((cochainPresheaf R X n).map i.op) := by
  intro c
  let j := (TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌)
  refine ⟨Function.extend j c (fun _ => 0), ?_⟩
  funext σ
  exact (inclusion_simplices_injective X n i).extend_apply c (fun _ => 0) σ

/-- The raw singular cochain presheaf is flasque in every degree. -/
theorem cochainPresheaf_isFlasque (X : TopCat.{0}) (n : ℕ) :
    TopCat.Presheaf.IsFlasque (cochainPresheaf R X n) where
  epi i := (ModuleCat.epi_iff_surjective _).mpr (cochainPresheaf_restriction_surjective R X n i.unop)

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularSheaf
