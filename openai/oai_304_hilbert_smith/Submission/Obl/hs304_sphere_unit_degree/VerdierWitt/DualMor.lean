-- Reused from this LOT tree, o176, session x0641, commit f7086f16;
-- original source credits are retained below.
-- Adapted from session x0614 of this LOT tree (obligation o166, branch x0614, commit 0f25791,
-- `Submission/Lib/HS304VerdierWitt/DualMor.lean`), renamed into this obligation's namespace.
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Submission.Lib.HS304CategoricalForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The connecting morphism of a dual triangle

For a duality `E` commuting with shifts, the third morphism of the dual of a triangle
depends only on the third morphism of the triangle. We record this dependence as an
explicit function `dualMor₃`, its naturality, and the biduality condition of
`Duality.Exact` as a property of a single morphism.
-/

namespace Submission.Obl.hs304_sphere_unit_degree.VerdierWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms

universe v u

variable {B : Type u} [Category.{v} B] [HasShift B ℤ] (E : Duality B) [E.functor.CommShift ℤ]

/-- The third morphism of the dual triangle, as a function of the third morphism. -/
noncomputable def dualMor₃ {X Z : B} (h : Z ⟶ X⟦(1 : ℤ)⟧) : E.obj X ⟶ (E.obj Z)⟦(1 : ℤ)⟧ :=
  E.functor.map ((opShiftFunctorEquivalence B 1).counitIso.inv.app (op X) ≫ h.op⟦(1 : ℤ)⟧') ≫
    (E.functor.commShiftIso (1 : ℤ)).hom.app (op Z)

theorem dualTriangle_mor₃_eq (T : Triangle B) : (E.dualTriangle T).mor₃ = dualMor₃ E T.mor₃ :=
  rfl

theorem dualMor₃_comp {X Z Z' : B} (g : Z' ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧) :
    dualMor₃ E (g ≫ h) = dualMor₃ E h ≫ (E.map g)⟦(1 : ℤ)⟧' := by
  simp only [dualMor₃, op_comp, Functor.map_comp, Category.assoc]
  congr 2
  exact E.functor.commShiftIso_hom_naturality g.op (1 : ℤ)

theorem dualMor₃_comp_shift {X X' Z : B} (h : Z ⟶ X⟦(1 : ℤ)⟧) (k : X ⟶ X') :
    dualMor₃ E (h ≫ k⟦(1 : ℤ)⟧') = E.map k ≫ dualMor₃ E h := by
  have hk := opShiftFunctorEquivalence_counitIso_inv_naturality (C := B) (1 : ℤ) k.op
  rw [Quiver.Hom.unop_op] at hk
  simp only [dualMor₃, op_comp, Functor.map_comp, Duality.map]
  rw [← Category.assoc (E.functor.map _) (E.functor.map _), ← Functor.map_comp, ← hk,
    Functor.map_comp]
  simp only [Category.assoc]

/-- The biduality compatibility of `Duality.Exact`, for one connecting morphism. -/
def BidualAt {X Z : B} (h : Z ⟶ X⟦(1 : ℤ)⟧) : Prop :=
  h ≫ (E.eta X).hom⟦(1 : ℤ)⟧' = (E.eta Z).hom ≫ dualMor₃ E (dualMor₃ E h)

theorem dualMor₃_dualMor₃_comp {X Z Z' : B} (g : Z' ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧) :
    dualMor₃ E (dualMor₃ E (g ≫ h)) = E.map (E.map g) ≫ dualMor₃ E (dualMor₃ E h) := by
  rw [dualMor₃_comp, dualMor₃_comp_shift]

theorem bidualAt_comp {X Z Z' : B} (g : Z' ⟶ Z) {h : Z ⟶ X⟦(1 : ℤ)⟧} (hh : BidualAt E h) :
    BidualAt E (g ≫ h) := by
  unfold BidualAt at *
  rw [dualMor₃_dualMor₃_comp, Category.assoc, hh, ← Category.assoc, E.bidual_naturality g,
    Category.assoc]

theorem bidualAt_of_iso_comp {X Z Z' : B} (g : Z' ≅ Z) {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hh : BidualAt E (g.hom ≫ h)) : BidualAt E h := by
  have := bidualAt_comp E g.inv hh
  rwa [Iso.inv_hom_id_assoc] at this

end Submission.Obl.hs304_sphere_unit_degree.VerdierWitt
