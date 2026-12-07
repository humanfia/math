/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.TensorModels

/-! # Total chains on a product of two simplicial sets -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped Simplicial TensorProduct

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ProductTensor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains

variable (R : Type) [CommRing R] (X Y : SSet.{0})

/-- The two factors vary independently in the two simplex directions. -/
def externalProduct : BiSet where
  obj n := X.obj n.1 × Y.obj n.2
  map f := TypeCat.ofHom (fun z => (X.map f.1 z.1, Y.map f.2 z.2))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    simp

/-- Free chains on a product in one bidegree are the tensor of the free factors. -/
def cellIso (s t : ℕ) :
    (((bicomplex R).obj (externalProduct X Y)).X s).X t ≅
      ((freeChains R).obj X).X s ⊗ ((freeChains R).obj Y).X t :=
  (ModuleCat.FreeMonoidal.μIso R _ _).symm

theorem cellIso_freeMk (s t : ℕ)
    (z : (externalProduct X Y).obj (op ⦋s⦌, op ⦋t⦌)) :
    (cellIso R X Y s t).hom (ModuleCat.freeMk z) =
      ModuleCat.freeMk z.1 ⊗ₜ[R] ModuleCat.freeMk z.2 := by
  exact ModuleCat.FreeMonoidal.μIso_inv_freeMk R z

theorem cellIso_natural (s t s' t' : ℕ)
    (a : op ⦋s⦌ ⟶ op ⦋s'⦌) (b : op ⦋t⦌ ⟶ op ⦋t'⦌) :
    (ModuleCat.free R).map ((externalProduct X Y).map (a, b)) ≫
        (cellIso R X Y s' t').hom =
      (cellIso R X Y s t).hom ≫
        ((ModuleCat.free R).map (X.map a) ⊗ₘ (ModuleCat.free R).map (Y.map b)) := by
  apply ModuleCat.free_hom_ext
  intro z
  simp only [ModuleCat.comp_apply, ModuleCat.free_map_apply]
  erw [cellIso_freeMk, cellIso_freeMk, ModuleCat.MonoidalCategory.tensorHom_tmul]
  erw [ModuleCat.free_map_apply, ModuleCat.free_map_apply]
  rfl

/-- The bicomplex used for the usual tensor product of chains. -/
def tensorBicomplex :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj ((freeChains R).obj X)).obj
      ((freeChains R).obj Y)

/-- The cell identifications commute with both alternating face differentials. -/
def bicomplexIso : (bicomplex R).obj (externalProduct X Y) ≅ tensorBicomplex R X Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun s => HomologicalComplex.Hom.isoOfComponents (fun t => cellIso R X Y s t)
      (by
        intro t t' ht
        have h : t = t' + 1 := ht.symm
        subst t
        change (cellIso R X Y s (t' + 1)).hom ≫
          ((curriedTensor (ModuleCat R)).obj (((freeChains R).obj X).X s)).map
            (((freeChains R).obj Y).d (t' + 1) t') =
          (((freeChains R).obj ((Functor.curry.obj (externalProduct X Y)).obj (op ⦋s⦌))).d
            (t' + 1) t') ≫ (cellIso R X Y s t').hom
        rw [freeChains_d, freeChains_d]
        simp only [Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum,
          Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg (fun a => (-1 : ℤ) ^ i.val • a)
        have hh :=
          (cellIso_natural R X Y s (t' + 1) s t' (𝟙 _) (SimplexCategory.δ i).op).symm
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hh
        simpa only [id_tensorHom] using! hh))
    (by
      intro s s' hs
      have h : s = s' + 1 := hs.symm
      subst s
      apply HomologicalComplex.Hom.ext
      funext t
      change (cellIso R X Y (s' + 1) t).hom ≫
        ((curriedTensor (ModuleCat R)).map (((freeChains R).obj X).d (s' + 1) s')).app
          (((freeChains R).obj Y).X t) =
        (((bicomplex R).obj (externalProduct X Y)).d (s' + 1) s').f t ≫
          (cellIso R X Y s' t).hom
      rw [freeChains_d, bicomplex_d_horizontal]
      simp only [Functor.map_sum, Functor.map_zsmul, NatTrans.app_sum, NatTrans.app_zsmul,
        Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp]
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun a => (-1 : ℤ) ^ i.val • a)
      have hh :=
        (cellIso_natural R X Y (s' + 1) t s' t (SimplexCategory.δ i).op (𝟙 _)).symm
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hh
      simpa only [tensorHom_id] using! hh)

/-- The total of the product bicomplex is the tensor product of chain complexes. -/
def totalIso : (totalChains R).obj (externalProduct X Y) ≅
    ((freeChains R).obj X ⊗ (freeChains R).obj Y) :=
  HomologicalComplex₂.total.mapIso (bicomplexIso R X Y) (ComplexShape.down ℕ)

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ProductTensor
