-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainSupport.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf

/-! Actual singular-simplex supports and lifting through open inclusions. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory TopologicalSpace Opposite Set
open scoped Simplicial

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (X : TopCat.{0})

abbrev OpenSimplex (U : Opens X) (n : ℕ) :=
  (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).obj (op ⦋n⦌)

abbrev simplexHom {U : Opens X} {n : ℕ} (σ : OpenSimplex X U n) :
    SimplexCategory.toTop.obj ⦋n⦌ ⟶ (Opens.toTopCat X).obj U := σ.down

/-- The actual image in the ambient space of a simplex on an open subset. -/
def simplexRange {U : Opens X} {n : ℕ} (σ : OpenSimplex X U n) : Set X :=
  range (fun z : (SimplexCategory.toTop.obj ⦋n⦌) => ((simplexHom X σ).hom z).val)

theorem simplexRange_nonempty {U : Opens X} {n : ℕ} (σ : OpenSimplex X U n) :
    (simplexRange X σ).Nonempty :=
  range_nonempty _

theorem simplexRange_subset {U : Opens X} {n : ℕ} (σ : OpenSimplex X U n) :
    simplexRange X σ ⊆ U := by
  rintro _ ⟨z, rfl⟩
  exact ((simplexHom X σ).hom z).property

theorem simplexRange_map {U V : Opens X} (i : U ⟶ V) {n : ℕ}
    (σ : OpenSimplex X U n) :
    simplexRange X ((TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌) σ) =
      simplexRange X σ := rfl

/-- A singular simplex whose image lies in an open subset lifts to that
open subset, with equality of the actual singular simplices after inclusion. -/
theorem exists_simplex_lift {U V : Opens X} (i : U ⟶ V) {n : ℕ}
    (σ : OpenSimplex X V n) (hσ : simplexRange X σ ⊆ U) :
    ∃ τ : OpenSimplex X U n,
      (TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌) τ = σ := by
  let f : C(SimplexCategory.toTop.obj ⦋n⦌, U) :=
    ⟨fun z => ⟨((simplexHom X σ).hom z).val, hσ ⟨z, rfl⟩⟩,
      (continuous_subtype_val.comp (simplexHom X σ).hom.continuous).subtype_mk _⟩
  refine ⟨ULift.up (TopCat.ofHom f), ?_⟩
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rfl

variable (R : Type) [CommRing R]

/-- Equal restricted cochains agree on every ambient simplex supported
in that restricting open subset. -/
theorem cochain_eq_of_restriction_eq {U V : Opens X} (i : U ⟶ V) (n : ℕ)
    (c d : (presheaf R X n).obj (op V))
    (hcd : (presheaf R X n).map i.op c = (presheaf R X n).map i.op d)
    (σ : OpenSimplex X V n) (hσ : simplexRange X σ ⊆ U) : c σ = d σ := by
  obtain ⟨τ, hτ⟩ := exists_simplex_lift X i σ hσ
  have he := congrFun hcd τ
  change c ((TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌) τ) =
    d ((TopCat.toSSet.map ((Opens.toTopCat X).map i)).app (op ⦋n⦌) τ) at he
  simpa only [hτ] using he

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
