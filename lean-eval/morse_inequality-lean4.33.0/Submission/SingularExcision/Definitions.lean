import Mathlib

/-!
# Concrete singular chains with module coefficients

This file defines singular chain complexes and singular homology valued in `ModuleCat R`. The
chain groups use `ModuleCat.free`, so singular chains have a concrete `Finsupp` representation and
can be calculated on simplex generators. The general categorical singular-homology API is provided
by `Mathlib.AlgebraicTopology.SingularHomology.Basic`.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open scoped BigOperators Simplicial

universe u

/-! ## Singular chain and homology functors -/

/-- The free chain complex on a simplicial set, with coefficients in a ring `R`. -/
def freeComplexOnSSet (R : Type u) [Ring R] :
    SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  ((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)) ⋙
    AlgebraicTopology.alternatingFaceMapComplex (ModuleCat R)

/-- The singular chain complex functor with coefficients in `R`. -/
def singularChainComplex (R : Type u) [Ring R] :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  TopCat.toSSet ⋙ freeComplexOnSSet R

/-- The relative singular chain complex of an arrow of spaces. -/
def singularChainComplexOfPair (R : Type u) [Ring R] :
    Arrow TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (singularChainComplex R).mapArrow ⋙
    CategoryTheory.Limits.coker (ChainComplex (ModuleCat R) ℕ)

/-- Singular homology with coefficients in `R`. -/
def singularHomology (R : Type u) [Ring R] (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} R :=
  singularChainComplex R ⋙
    HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n

/-- Relative singular homology with coefficients in `R`. -/
def singularHomologyOfPair (R : Type u) [Ring R] (n : ℕ) :
    Arrow TopCat.{u} ⥤ ModuleCat.{u} R :=
  singularChainComplexOfPair R ⋙
    HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n

/-- The natural map from homology of the target of an arrow to relative homology of the arrow. -/
def singularHomologyOfBaseToOfPair (R : Type u) [Ring R] (n : ℕ) :
    Arrow.rightFunc ⋙ singularHomology R n ⟶ singularHomologyOfPair R n :=
  (Functor.associator Arrow.rightFunc (singularChainComplex R)
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n)).inv ≫
    Functor.whiskerRight
      (Functor.whiskerLeft (singularChainComplex R).mapArrow
        (CategoryTheory.Limits.coker.π (ChainComplex (ModuleCat R) ℕ)))
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n)

/-- A singular `0`-simplex determined by a point. -/
def singularZeroSimplexOfPt {X : TopCat.{u}} (x0 : X) :
    (TopCat.toSSet.obj X).obj (Opposite.op ⦋0⦌) :=
  (TopCat.toSSetObjEquiv X (Opposite.op ⦋0⦌)).symm
    (ContinuousMap.const (stdSimplex ℝ (Fin 1)) x0)

/-- The generator of the free chain group corresponding to a simplex. -/
def simplexToChain {n : ℕ} {X : SSet.{u}} (σ : X.obj (Opposite.op ⦋n⦌))
    (R : Type u) [Ring R] : ((freeComplexOnSSet R).obj X).X n :=
  ModuleCat.freeMk σ

@[simp]
lemma simplexToChain_eq_single {n : ℕ} {X : SSet.{u}} (σ : X.obj (Opposite.op ⦋n⦌))
    (R : Type u) [Ring R] : simplexToChain σ R = Finsupp.single σ (1 : R) := rfl

/-! ## Basic calculations -/

lemma singularChainComplex_map (R : Type u) [Ring R] (n : ℕ) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    (((singularChainComplex R).map f).f n) (simplexToChain σ R) =
      simplexToChain ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) σ) R := by
  exact ModuleCat.free_map_apply ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) σ

lemma freeComplexOnSSet_differential_desc (R : Type u) [Ring R] {X : SSet.{u}} {n : ℕ}
    (σ : X.obj (Opposite.op ⦋n + 1⦌)) :
    (((freeComplexOnSSet R).obj X).d (n + 1) n) (simplexToChain σ R) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        simplexToChain (X.δ i σ) R := by
  let Y : SimplicialObject (ModuleCat R) :=
    ((SimplicialObject.whiskering (Type u) (ModuleCat R)).obj (ModuleCat.free R)).obj X
  have hd : (((freeComplexOnSSet R).obj X).d (n + 1) n) =
      AlgebraicTopology.AlternatingFaceMapComplex.objD Y n :=
    AlgebraicTopology.alternatingFaceMapComplex_obj_d Y n
  rw [hd]
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((ModuleCat.free R).map (SimplicialObject.δ X i))) (ModuleCat.freeMk σ) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.freeMk ((SimplicialObject.δ X i) σ)
  simp [ModuleCat.free_map_apply]

lemma singularChainComplex_differential_desc (R : Type u) [Ring R] {X : TopCat.{u}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n + 1⦌)) :
    (((singularChainComplex R).obj X).d (n + 1) n) (simplexToChain σ R) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        simplexToChain ((TopCat.toSSet.obj X).δ i σ) R :=
  freeComplexOnSSet_differential_desc R σ

lemma singularChainComplex_differential_desc_zero (R : Type u) [Ring R] {X : TopCat.{u}}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋1⦌)) :
    (((singularChainComplex R).obj X).d 1 0) (simplexToChain σ R) =
      simplexToChain ((TopCat.toSSet.obj X).δ (0 : Fin 2) σ) R -
        simplexToChain ((TopCat.toSSet.obj X).δ (1 : Fin 2) σ) R := by
  calc
    _ = ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        simplexToChain ((TopCat.toSSet.obj X).δ i σ) R :=
      singularChainComplex_differential_desc R σ
    _ = _ := by
      rw [Fin.sum_univ_two]
      generalize simplexToChain ((TopCat.toSSet.obj X).δ (0 : Fin 2) σ) R = a
      generalize simplexToChain ((TopCat.toSSet.obj X).δ (1 : Fin 2) σ) R = b
      norm_num
      exact (sub_eq_add_neg a b).symm

lemma singularChainComplex_map_injective (R : Type u) [Ring R] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (((singularChainComplex R).map f).f n) := by
  have hσ : Function.Injective ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) := by
    intro σ τ h
    dsimp [TopCat.toSSet] at h
    rw [CategoryTheory.Presheaf.restrictedULiftYoneda_map_app] at h
    apply ULift.ext
    apply ConcreteCategory.ext
    apply ContinuousMap.ext
    intro z
    exact hf <| congrArg (fun g ↦ (ConcreteCategory.hom g) z) (ULift.up.inj h)
  exact Finsupp.mapDomain_injective hσ

end

end Submission.SingularExcision
