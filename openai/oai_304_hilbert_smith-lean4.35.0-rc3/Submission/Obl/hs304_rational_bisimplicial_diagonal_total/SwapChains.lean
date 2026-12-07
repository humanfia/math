/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-! # Swapping the directions of bisimplicial chains -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.SwapChains

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains

/-- Interchange the two simplex variables. -/
def swapBiSet : BiSet ⥤ BiSet :=
  (whiskeringLeft _ _ _).obj (CategoryTheory.Prod.swap SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ)

variable (R : Type) [CommRing R]

/-- Swapping the simplicial directions flips the double complex. -/
def bicomplexFlipIso (X : BiSet) :
    (bicomplex R).obj (swapBiSet.obj X) ≅ ((bicomplex R).obj X).flip :=
  HomologicalComplex.Hom.isoOfComponents
    (fun s => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
      (by
        intro t t' ht
        have h : t = t' + 1 := ht.symm
        subst t
        change 𝟙 _ ≫ (((bicomplex R).obj X).d (t' + 1) t').f s =
          (((freeChains R).obj
            ((Functor.curry.obj (swapBiSet.obj X)).obj (op ⦋s⦌))).d (t' + 1) t') ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        rw [bicomplex_d_horizontal, freeChains_d]
        rfl))
    (by
      intro s s' hs
      have h : s = s' + 1 := hs.symm
      subst s
      apply HomologicalComplex.Hom.ext
      funext t
      change 𝟙 _ ≫ (((freeChains R).obj ((Functor.curry.obj X).obj (op ⦋t⦌))).d
          (s' + 1) s') =
        (((bicomplex R).obj (swapBiSet.obj X)).d (s' + 1) s').f t ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]
      rw [freeChains_d, bicomplex_d_horizontal]
      rfl)

variable [TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)]

/-- The signed symmetry of the total chains after interchanging the variables. -/
def totalFlipIso (X : BiSet) :
    (totalChains R).obj (swapBiSet.obj X) ≅ (totalChains R).obj X :=
  HomologicalComplex₂.total.mapIso (bicomplexFlipIso R X) (ComplexShape.down ℕ) ≪≫
    ((bicomplex R).obj X).totalFlipIso (ComplexShape.down ℕ)

/-- The total symmetry exchanges the two bidegrees with the prescribed sign. -/
theorem inclusion_totalFlipIso (X : BiSet) (p q n : ℕ) (h : p + q = n) :
    ((bicomplex R).obj (swapBiSet.obj X)).ιTotal (ComplexShape.down ℕ) p q n h ≫
        (totalFlipIso R X).hom.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        q p • ((bicomplex R).obj X).ιTotal (ComplexShape.down ℕ) q p n
          (by dsimp [ComplexShape.π]; omega) := by
  change _ ≫ ((HomologicalComplex₂.total.map (bicomplexFlipIso R X).hom
    (ComplexShape.down ℕ)).f n ≫
      (((bicomplex R).obj X).totalFlipIso (ComplexShape.down ℕ)).hom.f n) = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  change 𝟙 _ ≫ _ = _
  simp only [Category.id_comp]

/-- Signed symmetry is natural in the bisimplicial set. -/
def totalFlipNatIso : swapBiSet ⋙ totalChains R ≅ totalChains R :=
  NatIso.ofComponents (totalFlipIso R) (by
    intro X Y f
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex₂.total.hom_ext
      (K := (bicomplex R).obj (swapBiSet.obj X)) (ComplexShape.down ℕ)
    intro p q h
    change ((bicomplex R).obj (swapBiSet.obj X)).ιTotal (ComplexShape.down ℕ) p q n h ≫
        (HomologicalComplex₂.total.map ((bicomplex R).map (swapBiSet.map f))
          (ComplexShape.down ℕ)).f n ≫ (totalFlipIso R Y).hom.f n =
      ((bicomplex R).obj (swapBiSet.obj X)).ιTotal (ComplexShape.down ℕ) p q n h ≫
        (totalFlipIso R X).hom.f n ≫
          (HomologicalComplex₂.total.map ((bicomplex R).map f) (ComplexShape.down ℕ)).f n
    rw [HomologicalComplex₂.ιTotal_map_assoc, inclusion_totalFlipIso]
    rw [← Category.assoc, inclusion_totalFlipIso]
    rw [CategoryTheory.Linear.comp_units_smul, CategoryTheory.Linear.units_smul_comp,
      HomologicalComplex₂.ιTotal_map]
    rfl)

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.SwapChains
