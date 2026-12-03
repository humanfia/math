import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.EpiMono

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
  {B : Type u₃} [Category.{v₃} B]

/-- Pointwise traces compatible with a natural epimorphic boundary map
assemble uniquely into an actual natural transformation. -/
def traceNat (P : C ⥤ B) (E R : D ⥤ C) (U : D ⥤ B)
    (b : E ⟶ R) (d : E ⋙ P ⟶ U)
    (τ : ∀ A : D, P.obj (R.obj A) ⟶ U.obj A)
    (hb : ∀ A : D, Epi (P.map (b.app A)))
    (hτ : ∀ A : D, P.map (b.app A) ≫ τ A = d.app A) : R ⋙ P ⟶ U where
  app := τ
  naturality A B f := by
    have : Epi (P.map (b.app A)) := hb A
    apply (cancel_epi (P.map (b.app A))).mp
    change P.map (b.app A) ≫ P.map (R.map f) ≫ τ B =
      P.map (b.app A) ≫ τ A ≫ U.map f
    rw [← P.map_comp_assoc, ← b.naturality, P.map_comp, Category.assoc, hτ,
      ← Category.assoc, hτ]
    exact d.naturality f

/-- Invertible pointwise traces give the natural trace isomorphism. -/
noncomputable def traceNatIso (P : C ⥤ B) (E R : D ⥤ C) (U : D ⥤ B)
    (b : E ⟶ R) (d : E ⋙ P ⟶ U)
    (τ : ∀ A : D, P.obj (R.obj A) ⟶ U.obj A)
    (hb : ∀ A : D, Epi (P.map (b.app A)))
    (hτ : ∀ A : D, P.map (b.app A) ≫ τ A = d.app A)
    (hi : ∀ A : D, IsIso (τ A)) : R ⋙ P ≅ U := by
  have : IsIso (traceNat P E R U b d τ hb hτ) :=
    (NatTrans.isIso_iff_isIso_app _).mpr hi
  exact asIso (traceNat P E R U b d τ hb hτ)

end Submission.Obl.hs304_compact_cylinder_neutral
