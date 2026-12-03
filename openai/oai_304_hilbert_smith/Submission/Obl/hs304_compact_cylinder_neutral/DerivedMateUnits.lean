import Submission.Obl.hs304_compact_cylinder_neutral.HomotopyMateUnits
import Submission.Obl.hs304_compact_cylinder_neutral.MateTransport

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {L : A ⥤ B} {R : B ⥤ A} {M : C ⥤ D} {N : D ⥤ C}
  {F : A ⥤ C} {G : B ⥤ D}
  [L.Additive] [R.Additive] [M.Additive] [N.Additive] [F.Additive] [G.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  [IsIso L.rightDerivedFunctorPlusUnith] [IsIso M.rightDerivedFunctorPlusUnith]
  [R.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]

/-- The mate of the actual canonically composed square of right derived
functors, using the chosen exact derived adjunctions. -/
def rightDerivedMate (a : L ⊣ R) (b : M ⊣ N) (e : R ⋙ F ≅ G ⋙ N) :
    F.rightDerivedFunctorPlus ⋙ M.rightDerivedFunctorPlus ⟶
      L.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  ((mateEquiv (exactDerivedAdjunction a) (exactDerivedAdjunction b)).symm
    (TwoSquare.mk _ _ _ _ (rightDerivedSquareIso e).hom)).natTrans

theorem rightDerivedMate_unit (a : L ⊣ R) (b : M ⊣ N) (e : R ⋙ F ≅ G ⋙ N)
    (X : DerivedCategory.Plus A) :
    F.rightDerivedFunctorPlus.map ((exactDerivedAdjunction a).unit.app X) ≫
        (rightDerivedSquareIso e).hom.app (L.rightDerivedFunctorPlus.obj X) =
      (exactDerivedAdjunction b).unit.app (F.rightDerivedFunctorPlus.obj X) ≫
        N.rightDerivedFunctorPlus.map ((rightDerivedMate a b e).app X) :=
  unit_mateEquiv_symm (exactDerivedAdjunction a) (exactDerivedAdjunction b)
    (TwoSquare.mk _ _ _ _ (rightDerivedSquareIso e).hom) X

/-- Deriving an ordinary invertible mate retains its comparison equation.
This equation will also establish invertibility on acyclic resolutions. -/
theorem rightDerivedMate_fac (a : L ⊣ R) (b : M ⊣ N)
    (e : R ⋙ F ≅ G ⋙ N) (m : F ⋙ M ≅ L ⋙ G)
    (hm : ∀ X : A, F.map (a.unit.app X) ≫ e.hom.app (L.obj X) =
      b.unit.app (F.obj X) ≫ N.map (m.hom.app X))
    (K : HomotopyCategory.Plus A) :
    M.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        (rightDerivedMate a b e).app (DerivedCategory.Plus.Qh.obj K) ≫
          G.rightDerivedFunctorPlus.map
            ((CategoryTheory.inv L.rightDerivedFunctorPlusUnith).app K) =
      (CategoryTheory.inv M.rightDerivedFunctorPlusUnith).app
          (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map ((homotopySquareIso m).hom.app K) ≫
          G.rightDerivedFunctorPlusUnith.app (L.mapHomotopyCategoryPlus.obj K) := by
  exact MateTransport.mate_fac (homotopyPlusAdjunction a) (homotopyPlusAdjunction b)
    (exactDerivedAdjunction a) (exactDerivedAdjunction b)
    (CategoryTheory.inv L.rightDerivedFunctorPlusUnith) R.rightDerivedFunctorPlusUnith
    (CategoryTheory.inv M.rightDerivedFunctorPlusUnith) N.rightDerivedFunctorPlusUnith
    F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
    (homotopySquareIso e).hom (rightDerivedSquareIso e).hom
    (homotopySquareIso m).hom (rightDerivedMate a b e)
    (exactDerivedAdjunction_unit_fac a) (exactDerivedAdjunction_unit_fac b)
    (rightDerivedSquareIso_fac_app e) (homotopySquareIso_unit a b e m hm)
    (rightDerivedMate_unit a b e) K

/-- If the inverse image of an injective resolution is acyclic for the
other direct image, the actual derived mate is an isomorphism. -/
theorem rightDerivedMate_isIso (a : L ⊣ R) (b : M ⊣ N)
    (e : R ⋙ F ≅ G ⋙ N) (m : F ⋙ M ≅ L ⋙ G)
    (hm : ∀ X : A, F.map (a.unit.app X) ≫ e.hom.app (L.obj X) =
      b.unit.app (F.obj X) ≫ N.map (m.hom.app X))
    (hG : ∀ I : HomotopyCategory.Plus (InjectiveObject A),
      IsIso (G.rightDerivedFunctorPlusUnith.app
        (L.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)))) :
    IsIso (rightDerivedMate a b e) := by
  have hI (I : HomotopyCategory.Plus (InjectiveObject A)) :
      IsIso ((rightDerivedMate a b e).app (DerivedCategory.Plus.Qh.obj
        ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I))) := by
    let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I
    have : IsIso (F.rightDerivedFunctorPlusUnith.app K) := by dsimp [K]; infer_instance
    have : IsIso (G.rightDerivedFunctorPlusUnith.app (L.mapHomotopyCategoryPlus.obj K)) := hG I
    have h := rightDerivedMate_fac a b e m hm K
    have : IsIso (M.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        (rightDerivedMate a b e).app (DerivedCategory.Plus.Qh.obj K) ≫
          G.rightDerivedFunctorPlus.map
            ((CategoryTheory.inv L.rightDerivedFunctorPlusUnith).app K)) := by
      rw [h]
      infer_instance
    exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp this)
  have (X : DerivedCategory.Plus A) : IsIso ((rightDerivedMate a b e).app X) := by
    obtain ⟨I, ⟨eI⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) X
    rw [← NatTrans.isIso_app_iff_of_iso (rightDerivedMate a b e) eI]
    exact hI I
  exact NatIso.isIso_of_isIso_app _

def rightDerivedMateIso (a : L ⊣ R) (b : M ⊣ N)
    (e : R ⋙ F ≅ G ⋙ N) (m : F ⋙ M ≅ L ⋙ G)
    (hm : ∀ X : A, F.map (a.unit.app X) ≫ e.hom.app (L.obj X) =
      b.unit.app (F.obj X) ≫ N.map (m.hom.app X))
    (hG : ∀ I : HomotopyCategory.Plus (InjectiveObject A),
      IsIso (G.rightDerivedFunctorPlusUnith.app
        (L.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)))) :
    F.rightDerivedFunctorPlus ⋙ M.rightDerivedFunctorPlus ≅
      L.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  have := rightDerivedMate_isIso a b e m hm hG
  exact asIso (rightDerivedMate a b e)

end
end Submission.Obl.hs304_compact_cylinder_neutral
