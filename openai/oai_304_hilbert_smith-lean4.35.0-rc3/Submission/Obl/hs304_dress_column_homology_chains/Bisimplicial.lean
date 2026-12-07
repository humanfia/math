import Mathlib

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace Submission.Obl.hs304_dress_column_homology_chains

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma chainMap_sum_f {I : Type*} {K L : ChainComplex C ℕ}
    (s : Finset I) (f : I → (K ⟶ L)) (n : ℕ) :
    (∑ i ∈ s, f i).f n = ∑ i ∈ s, (f i).f n :=
  map_sum (HomologicalComplex.Hom.fAddMonoidHom n) f s

/-- Alternating faces in both simplicial directions commute with flipping the
two directions. -/
def alternatingFlipIso (T : SimplicialObject (SimplicialObject C)) :
    HomologicalComplex₂.flip
      ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj
        (T ⋙ alternatingFaceMapComplex C)) ≅
    (alternatingFaceMapComplex (ChainComplex C ℕ)).obj
      (T.flip ⋙ alternatingFaceMapComplex C) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦
    HomologicalComplex.Hom.isoOfComponents (fun q ↦ Iso.refl _) ?_) ?_
  · intro q r hqr
    obtain rfl : q = r + 1 := hqr.symm
    simp [HomologicalComplex₂.flip, chainMap_sum_f]
    rfl
  · intro p r hpr
    obtain rfl : p = r + 1 := hpr.symm
    ext q
    simp [HomologicalComplex₂.flip, chainMap_sum_f]
    rfl

variable {D : Type*} [Category* D] [Preadditive D]

/-- An additive functor applied to columns after flipping can equivalently be
applied before taking the remaining alternating face complex. -/
def alternatingFlipMapIso (T : SimplicialObject (SimplicialObject C))
    (F : ChainComplex C ℕ ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (HomologicalComplex₂.flip
        ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj
          (T ⋙ alternatingFaceMapComplex C))) ≅
    (alternatingFaceMapComplex D).obj
      (T.flip ⋙ alternatingFaceMapComplex C ⋙ F) :=
  (F.mapHomologicalComplex _).mapIso (alternatingFlipIso T) ≪≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app _

section SimplicialSet

variable [HasCoproducts.{0} C]

/-- Applying simplicial chains in both directions of a bisimplicial set
commutes with exchanging the directions. -/
def simplicialSetChainsFlipIso (B : SimplicialObject SSet.{0}) (R : C) :
    HomologicalComplex₂.flip
      ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj
        (B.flip ⋙ (SSet.chainComplexFunctor C).obj R)) ≅
    (alternatingFaceMapComplex (ChainComplex C ℕ)).obj
      (B ⋙ (SSet.chainComplexFunctor C).obj R) :=
  alternatingFlipIso
    (B.flip ⋙ (SimplicialObject.whiskering (Type 0) C).obj (sigmaConst.obj R))

end SimplicialSet

section Singular

/-- The bisimplicial module obtained by taking singular simplices and then
free integral modules degree by degree. -/
abbrev singularBisimplicial (V : SimplicialObject TopCat.{0}) :
    SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)) :=
  V ⋙ TopCat.toSSet ⋙
    (SimplicialObject.whiskering (Type 0) (ModuleCat.{0} ℤ)).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ))

/-- The formal flip and additivity comparison for the literal column
complex in the frozen statement. -/
def singularColumnHomologyIso (V : SimplicialObject TopCat.{0}) (q : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
      (HomologicalComplex₂.flip
        ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
          (V ⋙ (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)))) ≅
    (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
      ((singularBisimplicial V).flip ⋙ alternatingFaceMapComplex (ModuleCat.{0} ℤ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q) :=
  alternatingFlipMapIso (singularBisimplicial V) _

/-- A transposed singular-set model identifies the two associated chain
double complexes, including both alternating differentials. -/
def singularColumnsIsoOfModel (V W : SimplicialObject TopCat.{0})
    (e : V ⋙ TopCat.toSSet ≅ (W ⋙ TopCat.toSSet).flip) :
    HomologicalComplex₂.flip
      ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
        (V ⋙ (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))) ≅
    (alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
      (W ⋙ (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)) :=
  (HomologicalComplex₂.flipFunctor _ _ _).mapIso
    ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).mapIso
      (((SimplicialObject.whiskering SSet.{0} (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))).mapIso e)) ≪≫
    simplicialSetChainsFlipIso (W ⋙ TopCat.toSSet) (ModuleCat.of ℤ ℤ)

/-- The formal column comparison: a model for the transposed singular sets
and natural homology coordinates give singular chains with those coefficients. -/
def columnHomologyIsoOfSectionModel (V W : SimplicialObject TopCat.{0})
    (X : TopCat.{0}) (M : ModuleCat.{0} ℤ) (q : ℕ)
    (e : V ⋙ TopCat.toSSet ≅ (W ⋙ TopCat.toSSet).flip)
    (h : W ⋙ (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ) ≅
      TopCat.toSSet.obj X ⋙ sigmaConst.obj M) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
      (HomologicalComplex₂.flip
        ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
          (V ⋙ (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)))) ≅
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj M).obj X :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapIso (singularColumnsIsoOfModel V W e) ≪≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q)).app _ ≪≫
    (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso h

end Singular

end

end Submission.Obl.hs304_dress_column_homology_chains
