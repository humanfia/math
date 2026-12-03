/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Limits.Types.Products
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains

/-! # Contractions of rectangular simplex models -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.RectangularModels

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open SimplicialObject.Augmented

/-- Pointwise product of two augmented simplicial sets. -/
def pair (X Y : SSet.Augmented.{0}) : SSet.Augmented.{0} where
  left := {
    obj n := X.left.obj n × Y.left.obj n
    map f := ↾fun z => (X.left.map f z.1, Y.left.map f z.2)
    map_id n := by
      apply ConcreteCategory.hom_ext
      intro z
      change (X.left.map (𝟙 n) z.1, Y.left.map (𝟙 n) z.2) = z
      rw [X.left.map_id, Y.left.map_id]
      rfl
    map_comp f g := by
      apply ConcreteCategory.hom_ext
      intro z
      change (X.left.map (f ≫ g) z.1, Y.left.map (f ≫ g) z.2) = _
      rw [X.left.map_comp, Y.left.map_comp]
      rfl }
  right := X.right × Y.right
  hom := {
    app n := ↾fun z => (X.hom.app n z.1, Y.hom.app n z.2)
    naturality n m f := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Prod.ext
      · simpa only [SimplicialObject.const, Functor.id_obj, Functor.const_obj_map,
          types_comp_apply, types_id_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Functor.const_obj_obj] using!
          ConcreteCategory.congr_hom (X.hom.naturality f) z.1
      · simpa only [SimplicialObject.const, Functor.id_obj, Functor.const_obj_map,
          types_comp_apply, types_id_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Functor.const_obj_obj] using!
          ConcreteCategory.congr_hom (Y.hom.naturality f) z.2 }

/-- Extra degeneracies multiply pointwise. -/
def pairExtraDegeneracy {X Y : SSet.Augmented.{0}}
    (eX : ExtraDegeneracy X) (eY : ExtraDegeneracy Y) : ExtraDegeneracy (pair X Y) where
  s' := ↾fun z => (eX.s' z.1, eY.s' z.2)
  s n := ↾fun z => (eX.s n z.1, eY.s n z.2)
  s'_comp_ε := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · simpa only [pair, types_comp_apply, types_id_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using!
        ConcreteCategory.congr_hom eX.s'_comp_ε z.1
    · simpa only [pair, types_comp_apply, types_id_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using!
        ConcreteCategory.congr_hom eY.s'_comp_ε z.2
  s₀_comp_δ₁ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · simpa [pair, SimplicialObject.δ] using ConcreteCategory.congr_hom eX.s₀_comp_δ₁ z.1
    · simpa [pair, SimplicialObject.δ] using ConcreteCategory.congr_hom eY.s₀_comp_δ₁ z.2
  s_comp_δ₀ n := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · simpa [pair, SimplicialObject.δ] using ConcreteCategory.congr_hom (eX.s_comp_δ₀ n) z.1
    · simpa [pair, SimplicialObject.δ] using ConcreteCategory.congr_hom (eY.s_comp_δ₀ n) z.2
  s_comp_δ n i := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · simpa [pair, SimplicialObject.δ] using ConcreteCategory.congr_hom (eX.s_comp_δ n i) z.1
    · simpa [pair, SimplicialObject.δ] using ConcreteCategory.congr_hom (eY.s_comp_δ n i) z.2
  s_comp_σ n i := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · simpa [pair, SimplicialObject.σ] using ConcreteCategory.congr_hom (eX.s_comp_σ n i) z.1
    · simpa [pair, SimplicialObject.σ] using ConcreteCategory.congr_hom (eY.s_comp_σ n i) z.2

abbrev Point := terminal (Type 0) × terminal (Type 0)

/-- Augmentation to the common singleton used for rectangular models. -/
def augment (X : SSet.{0}) : SSet.Augmented.{0} where
  left := X
  right := Point
  hom := { app _ := ↾fun _ => (default : Point) }

/-- The diagonal of a rectangular representable is the product of its two
standard simplices. -/
def diagonalModelIso (p q : ℕ) :
    (augment (BisimplicialChains.diagonal.obj (BisimplicialChains.model p q))) ≅
      pair (SSet.Augmented.stdSimplex.obj ⦋p⦌) (SSet.Augmented.stdSimplex.obj ⦋q⦌) :=
  Comma.isoMk
    (NatIso.ofComponents (fun n => Equiv.toIso {
      toFun f := (SSet.stdSimplex.objEquiv.symm f.1.unop,
        SSet.stdSimplex.objEquiv.symm f.2.unop)
      invFun z := ((SSet.stdSimplex.objEquiv z.1).op,
        (SSet.stdSimplex.objEquiv z.2).op)
      left_inv _ := rfl
      right_inv _ := rfl }) (by intro n m f; ext z; rfl))
    (Iso.refl _) (by
      ext n
      apply Subsingleton.elim (α := Point))

/-- Every rectangular diagonal model has a simplicial contraction. -/
noncomputable def diagonalModelExtraDegeneracy (p q : ℕ) :
    ExtraDegeneracy
      (augment (BisimplicialChains.diagonal.obj (BisimplicialChains.model p q))) :=
  ExtraDegeneracy.ofIso (diagonalModelIso p q).symm
    (pairExtraDegeneracy (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋p⦌)
      (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋q⦌))

/-- Free chains on a rectangular diagonal are homotopy equivalent to the
singleton coefficient module in degree zero. -/
noncomputable def diagonalModelContraction (R : Type) [CommRing R] (p q : ℕ) :
    HomotopyEquiv ((BisimplicialChains.diagonalChains R).obj (BisimplicialChains.model p q))
      ((ChainComplex.single₀ (ModuleCat R)).obj ((ModuleCat.free R).obj Point)) :=
  ((diagonalModelExtraDegeneracy p q).map (ModuleCat.free R)).homotopyEquiv

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.RectangularModels
