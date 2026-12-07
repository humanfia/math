-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafStalkEpi
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.Flasque

/-!
# Injective point-skyscraper presentations

Over a field, every coefficient module is injective. Exactness of stalks
therefore makes each point skyscraper injective. Their product gives a
canonical injective target for the germ map of a module sheaf.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ZeroObject
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- Vector-space module objects are injective: a linear monomorphism has a left inverse. -/
theorem fieldModuleCat_injective (M : ModuleCat.{0} K) : Injective M where
  factors g f hf := by
    obtain ⟨l, hl⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp l), ?_⟩
    ext x
    change g.hom (l (f.hom x)) = g.hom x
    exact congrArg g.hom (LinearMap.congr_fun hl x)

/-- Exactness of stalks makes point skyscrapers of vector spaces injective. -/
theorem skyscraperSheaf_injective (x : X) (M : ModuleCat.{0} K) :
    Injective ((skyscraperSheafFunctor x).obj M) := by
  have : (skyscraperSheafFunctor x : ModuleCat.{0} K ⥤
      TopCat.Sheaf (ModuleCat.{0} K) X).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (stalkSkyscraperSheafAdjunction x)
  exact (skyscraperSheafFunctor x).injective_obj_of_injective
    (fieldModuleCat_injective M)

/-- Every point-skyscraper module sheaf is flasque. -/
theorem skyscraperSheaf_isFlasque (x : X) (M : ModuleCat.{0} K) :
    TopCat.Sheaf.IsFlasque ((skyscraperSheafFunctor x).obj M) where
  epi {U V} j := by
    change Epi ((skyscraperPresheaf x M).map j)
    by_cases hx : x ∈ V.unop
    · simp only [skyscraperPresheaf_map, dite_eq_left hx]
      infer_instance
    · have hT := isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := x) (A := M) hx
      exact ((isZero_zero (ModuleCat.{0} K)).of_iso
        (hT.uniqueUpToIso (isZero_zero (ModuleCat.{0} K)).isTerminal)).epi _

variable (F : TopCat.Sheaf (ModuleCat.{0} K) X)

/-- The point-skyscraper component of the Godement presentation. -/
def godementComponent (x : X) : TopCat.Sheaf (ModuleCat.{0} K) X :=
  (skyscraperSheafFunctor x).obj ((sheafStalk x).obj F)

/-- The product of the point-skyscrapers of all stalks. -/
def godementSheaf : TopCat.Sheaf (ModuleCat.{0} K) X := ∏ᶜ fun x : X => godementComponent F x

/-- The canonical germ morphism into the point-skyscraper product. -/
def godementUnit : F ⟶ godementSheaf F :=
  Pi.lift (fun x => (stalkSkyscraperSheafAdjunction x).unit.app F)

/-- The point-skyscraper product is an actual injective module sheaf. -/
theorem godementSheaf_injective : Injective (godementSheaf F) := by
  have : ∀ x : X, Injective (godementComponent F x) := fun x =>
    skyscraperSheaf_injective x ((sheafStalk x).obj F)
  change Injective (∏ᶜ fun x : X => godementComponent F x)
  infer_instance

/-- Monomorphisms of module sheaves can be detected on every stalk. -/
theorem moduleSheaf_mono_of_stalk_mono {A B : TopCat.Sheaf (ModuleCat.{0} K) X}
    (f : A ⟶ B) (hf : ∀ x : X, Mono ((sheafStalk x).map f)) : Mono f where
  right_cancellation g g' hgg' := by
    apply moduleSheaf_hom_ext_stalks g g'
    intro x
    have := hf x
    apply (cancel_mono ((sheafStalk x).map f)).mp
    simpa only [Functor.map_comp] using congrArg ((sheafStalk x).map) hgg'

/-- The germ morphism into the point-skyscraper product is a monomorphism. -/
theorem godementUnit_mono : Mono (godementUnit F) := by
  apply moduleSheaf_mono_of_stalk_mono
  intro x
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} K) x
  have : IsSplitMono ((sheafStalk x).map (adj.unit.app F)) :=
    IsSplitMono.mk' {
      retraction := adj.counit.app ((sheafStalk x).obj F)
      id := adj.left_triangle_components F }
  have heq : (sheafStalk x).map (godementUnit F) ≫
      (sheafStalk x).map (Pi.π (fun x : X => godementComponent F x) x) =
        (sheafStalk x).map (adj.unit.app F) := by
    rw [← Functor.map_comp, godementUnit]
    congr 1
    exact Pi.lift_comp_π _ _
  exact mono_of_mono_fac heq

/-- The canonical point-skyscraper product is an injective presentation. -/
def godementInjectivePresentation : InjectivePresentation F where
  J := godementSheaf F
  injective := godementSheaf_injective F
  f := godementUnit F
  mono := godementUnit_mono F

end

end Submission.Lib.HS304SheafCharacters
