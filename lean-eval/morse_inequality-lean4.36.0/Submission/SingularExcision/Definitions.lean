import Mathlib

/-!
# Concrete singular chains with module coefficients

This file defines singular chain complexes and singular homology valued in `ModuleCat R`. The
chain groups use `ModuleCat.free`, so singular chains have a concrete `Finsupp` representation and
can be calculated on simplex generators. The general categorical singular-homology API is provided
by `Mathlib.AlgebraicTopology.SingularHomology.Basic`.
-/

set_option linter.deprecated false

open CategoryTheory Convexity Simplicial

universe uBridge

namespace Submission.SingularExcision

/-- Bridge between Mathlib's `StdSimplex` and the set-based `stdSimplex`. -/
noncomputable def stdSimplexHomeo (ι : Type) [Fintype ι] :
    StdSimplex ℝ ι ≃ₜ stdSimplex ℝ ι where
  toFun w := ⟨fun i ↦ w.weights i, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  invFun s := ⟨Finsupp.equivFunOnFinite.symm s, fun i ↦ by simpa using s.2.1 i, by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using s.2.2⟩
  left_inv w := by ext i; rfl
  right_inv s := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ StdSimplex.continuous_weights_apply ℝ i
  continuous_invFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    convert continuous_subtype_val (p := fun x ↦ x ∈ stdSimplex ℝ ι) using 1
    ext s i
    rfl

@[simp]
lemma stdSimplexHomeo_apply {ι : Type} [Fintype ι] (w : StdSimplex ℝ ι) (i : ι) :
    stdSimplexHomeo ι w i = w.weights i := rfl

@[simp]
lemma stdSimplexHomeo_symm_weights {ι : Type} [Fintype ι] (s : stdSimplex ℝ ι) (i : ι) :
    ((stdSimplexHomeo ι).symm s).weights i = s i := rfl

lemma stdSimplexHomeo_map {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (w : StdSimplex ℝ ι) :
    stdSimplexHomeo κ (StdSimplex.map f w) = stdSimplex.map f (stdSimplexHomeo ι w) := by
  classical
  ext k
  simp only [stdSimplexHomeo_apply, StdSimplex.weights_map, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply]
  rw [Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ f i = k)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i ↦ ¬ f i = k)) (fun i hi ↦
    Finsupp.single_eq_of_ne' (by simpa using hi)), add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  obtain rfl : f i = k := by simpa using hi
  simp

lemma stdSimplexHomeo_symm_map {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (s : stdSimplex ℝ ι) :
    StdSimplex.map f ((stdSimplexHomeo ι).symm s) =
      (stdSimplexHomeo κ).symm (stdSimplex.map f s) := by
  apply (stdSimplexHomeo κ).injective
  rw [stdSimplexHomeo_map, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end Submission.SingularExcision

namespace TopCat

/-- `TopCat.toSSetObjEquiv`, with the set-based standard simplex. -/
noncomputable def toSSetObjEquivStd (X : TopCat.{uBridge}) (n : SimplexCategoryᵒᵖ) :
    (toSSet.obj X).obj n ≃ C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) :=
  (X.toSSetObjEquiv n).trans
    ((Submission.SingularExcision.stdSimplexHomeo _).continuousMapCongr (Homeomorph.refl X))

lemma toSSetObjEquivStd_apply (X : TopCat.{uBridge}) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    X.toSSetObjEquivStd n σ z =
      X.toSSetObjEquiv n σ ((Submission.SingularExcision.stdSimplexHomeo _).symm z) := rfl

lemma toSSetObjEquivStd_naturality_apply {X : TopCat.{uBridge}} {n m : SimplexCategory} (f : n ⟶ m)
    (x : (toSSet.obj X).obj (Opposite.op m)) (z : stdSimplex ℝ (Fin (n.len + 1))) :
    X.toSSetObjEquivStd _ ((toSSet.obj X).map f.op x) z =
      X.toSSetObjEquivStd _ x (stdSimplex.map f z) := by
  rw [toSSetObjEquivStd_apply, toSSetObjEquivStd_apply,
    ← Submission.SingularExcision.stdSimplexHomeo_symm_map]
  exact toSSetObjEquiv_naturality_apply f x _

lemma toSSetObjEquivStd_δ_apply {X : TopCat.{uBridge}} {n : ℕ}
    (x : (toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquivStd _ ((toSSet.obj X).δ i x) z =
      X.toSSetObjEquivStd _ x (stdSimplex.map i.succAbove z) := by
  rw [toSSetObjEquivStd_apply, toSSetObjEquivStd_apply,
    ← Submission.SingularExcision.stdSimplexHomeo_symm_map]
  exact toSSetObjEquiv_δ_apply x i _

lemma toSSetObjEquivStd_map_apply {X Y : TopCat.{uBridge}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    Y.toSSetObjEquivStd n ((toSSet.map f).app n σ) z = f (X.toSSetObjEquivStd n σ z) := rfl

end TopCat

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
  (TopCat.toSSetObjEquivStd X (Opposite.op ⦋0⦌)).symm
    (ContinuousMap.const _ x0)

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
    have h' := congrArg ULift.down h
    apply ULift.ext
    apply ConcreteCategory.ext
    apply ContinuousMap.ext
    intro z
    exact hf <| congrArg (fun g ↦ (ConcreteCategory.hom g) z) h'
  exact Finsupp.mapDomain_injective hσ

end

end Submission.SingularExcision
