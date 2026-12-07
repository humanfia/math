import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ProperHom
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Ulift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_ball_dual_basis_sections

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero

noncomputable section

universe u v u' v'

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [Linear ℝ C]

/-- The symmetry of a dual pairing, with its real linear structure. -/
def pairingLinearEquiv (D : Duality C)
    (hD : ∀ (A B : C) (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (A B : C) : (A ⟶ D.obj B) ≃ₗ[ℝ] (B ⟶ D.obj A) :=
  (dualHomLinearEquiv ℝ D hD A (D.obj B)).trans
    (Linear.homCongr ℝ (D.eta B).symm (Iso.refl _))

/-- Dual pairing symmetry is natural in its first argument. -/
def pairingIso (D : Duality C)
    (hD : ∀ (A B : C) (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (B : C) :
    (linearYoneda ℝ C).obj (D.obj B) ≅
      D.functor ⋙ (linearCoyoneda ℝ C).obj (op B) :=
  NatIso.ofComponents (fun A => (pairingLinearEquiv D hD A.unop B).toModuleIso)
    (by
      intro A A' f
      ext g
      change ((D.eta B).hom ≫ D.map (f.unop ≫ g)) ≫ 𝟙 _ =
        (((D.eta B).hom ≫ D.map g) ≫ 𝟙 _) ≫ D.map f.unop
      simp only [Category.comp_id]
      exact (congrArg (fun t => (D.eta B).hom ≫ t)
        (D.map_comp f.unop g)).trans (Category.assoc _ _ _).symm)

end General

section Adjunction

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] [Linear ℝ C] [Linear ℝ D]
  {F : C ⥤ D} {G : D ⥤ C} [G.Additive] [G.Linear ℝ]

/-- An adjunction with a linear right adjoint identifies the Hom modules. -/
def adjunctionLinearEquiv (a : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[ℝ] (X ⟶ G.obj Y) where
  toEquiv := a.homEquiv X Y
  map_add' f g := by simp [Adjunction.homEquiv_unit, G.map_add, Preadditive.comp_add]
  map_smul' r f := by simp [Adjunction.homEquiv_unit]

/-- The linear adjunction, natural in the receiving object. -/
def adjunctionCoyonedaIso (a : F ⊣ G) (X : C) :
    (linearCoyoneda ℝ D).obj (op (F.obj X)) ≅
      G ⋙ (linearCoyoneda ℝ C).obj (op X) :=
  NatIso.ofComponents (fun Y => (adjunctionLinearEquiv a X Y).toModuleIso)
    (by
      intro Y Y' f
      ext g
      exact a.homEquiv_naturality_right g f)

end Adjunction

local instance homDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance homSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance homAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance homLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Full local inclusions identify the contravariant linear Hom diagrams. -/
def localYonedaIso {X : TestSpace} (L : LocalCategoryData X) (A : LocalCategory L) :
    (linearYoneda ℝ (LocalCategory L)).obj A ≅
      (localInclusion L).op ⋙ (linearYoneda ℝ (Ambient X.top)).obj A.obj :=
  NatIso.ofComponents (fun B => (localHomAmbientLinearEquiv B.unop A).toModuleIso)
    (by intro B B' f; rfl)

/-- Full local inclusions identify the covariant linear Hom diagrams. -/
def localCoyonedaIso {X : TestSpace} (L : LocalCategoryData X) (A : LocalCategory L) :
    (linearCoyoneda ℝ (LocalCategory L)).obj (op A) ≅
      localInclusion L ⋙ (linearCoyoneda ℝ (Ambient X.top)).obj (op A.obj) :=
  NatIso.ofComponents (fun B => (localHomAmbientLinearEquiv A B).toModuleIso)
    (by intro B B' f; rfl)

end

end Submission.Obl.hs304_ball_dual_basis_sections
