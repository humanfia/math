import Submission.SingularExcision.Operator

/-!
# Barycentric subdivision as a chain map

Boundary identities and assembly of the degreewise subdivision operators into a natural chain
endomorphism.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

lemma coneConstructionHomTopCat_boundary {X : TopCat.{u}} (x₀ : X)
    (H : TopCat.Homotopy (𝟙 X) (TopCat.ofHom (ContinuousMap.const X x₀)))
    (R : Type u) [Ring R] {n : ℕ}
    (c : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n + 1⦌) →₀ R) :
    (((singularChainComplex R).obj X).d (n + 2) (n + 1)).hom
        (coneConstructionHomTopCat x₀ H R (n + 1) c) =
      c - coneConstructionHomTopCat x₀ H R n
        ((((singularChainComplex R).obj X).d (n + 1) n).hom c) := by
  exact coneConstructionHom_boundary x₀ H R c

lemma barycentricSubdivision_chainMap_one_standardSimplex (R : Type u) [CommRing R] :
    (((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋1⦌)).d 1 0).hom
        (((barycentricSubdivisionInDeg R 1).app
          (SimplexCategory.toTop.obj ⦋1⦌)).hom
          (simplexToChain (standardSimplexIdentity 1) R)) =
      ((barycentricSubdivisionInDeg R 0).app
        (SimplexCategory.toTop.obj ⦋1⦌)).hom
        ((((singularChainComplex R).obj
          (SimplexCategory.toTop.obj ⦋1⦌)).d 1 0).hom
          (simplexToChain (standardSimplexIdentity 1) R)) := by
  let c : (TopCat.toSSet.obj
      (SimplexCategory.toTop.obj ⦋1⦌)).obj (Opposite.op ⦋0⦌) →₀ R :=
    ((barycentricSubdivisionInDeg R 0).app
      (SimplexCategory.toTop.obj ⦋1⦌)).hom
      ((((singularChainComplex R).obj
        (SimplexCategory.toTop.obj ⦋1⦌)).d 1 0).hom
        (simplexToChain (standardSimplexIdentity 1) R))
  rw [barycentricSubdivisionInDeg_succ_apply_standardSimplexIdentity]
  calc
    _ = c - εHom (liftedStandardSimplexBarycenter 1) R c :=
      coneConstructionHom_boundary_zero
        (liftedStandardSimplexBarycenter 1) (liftedStandardSimplexContraction 1) R c
    _ = c := by
      rw [sub_eq_self]
      dsimp [c]
      rw [barycentricSubdivisionInDeg]
      change εHom (liftedStandardSimplexBarycenter 1) R
        ((((singularChainComplex R).obj
          (SimplexCategory.toTop.obj ⦋1⦌)).d 1 0).hom
          (simplexToChain (standardSimplexIdentity 1) R)) = 0
      let a : (TopCat.toSSet.obj
          (SimplexCategory.toTop.obj ⦋1⦌)).obj (Opposite.op ⦋0⦌) →₀ R :=
        simplexToChain
          ((TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋1⦌)).δ
            (0 : Fin 2) (standardSimplexIdentity 1)) R
      let b : (TopCat.toSSet.obj
          (SimplexCategory.toTop.obj ⦋1⦌)).obj (Opposite.op ⦋0⦌) →₀ R :=
        simplexToChain
          ((TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋1⦌)).δ
            (1 : Fin 2) (standardSimplexIdentity 1)) R
      have hd : ((((singularChainComplex R).obj
          (SimplexCategory.toTop.obj ⦋1⦌)).d 1 0).hom
          (simplexToChain (standardSimplexIdentity 1) R) :
            (TopCat.toSSet.obj
              (SimplexCategory.toTop.obj ⦋1⦌)).obj (Opposite.op ⦋0⦌) →₀ R) =
          a - b := by
        exact singularChainComplex_differential_desc_zero R
          (standardSimplexIdentity 1)
      rw [hd, map_sub]
      simp [a, b, εHom, simplexToChain_eq_single]

lemma barycentricSubdivision_chainMap_of_standardSimplex
    (R : Type u) [CommRing R] (p q : ℕ)
    (h_id :
      (((singularChainComplex R).obj
        (SimplexCategory.toTop.obj ⦋p⦌)).d p q).hom
          (((barycentricSubdivisionInDeg R p).app
            (SimplexCategory.toTop.obj ⦋p⦌)).hom
            (simplexToChain (standardSimplexIdentity p) R)) =
        ((barycentricSubdivisionInDeg R q).app
          (SimplexCategory.toTop.obj ⦋p⦌)).hom
          ((((singularChainComplex R).obj
            (SimplexCategory.toTop.obj ⦋p⦌)).d p q).hom
            (simplexToChain (standardSimplexIdentity p) R)))
    (X : TopCat.{u}) :
    (barycentricSubdivisionInDeg R p).app X ≫
        ((singularChainComplex R).obj X).d p q =
      ((singularChainComplex R).obj X).d p q ≫
        (barycentricSubdivisionInDeg R q).app X := by
  apply ModuleCat.hom_ext
  apply (singularChainComplexBasis R X p).ext
  intro σ
  let f : SimplexCategory.toTop.obj ⦋p⦌ ⟶ X := singularSimplexTopMap σ
  let e : ((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋p⦌)).X p :=
    simplexToChain (standardSimplexIdentity p) R
  have hσ :
      ((((singularChainComplex R).map f).f p).hom e) =
        simplexToChain σ R := by
    dsimp [f, e]
    change Finsupp.mapDomain
        ((TopCat.toSSet.map (singularSimplexTopMap σ)).app (Opposite.op ⦋p⦌))
        (Finsupp.single (standardSimplexIdentity p) 1) =
      Finsupp.single σ 1
    rw [Finsupp.mapDomain_single]
    rfl
  have hsdp :
      ((barycentricSubdivisionInDeg R p).app X).hom
          ((((singularChainComplex R).map f).f p).hom e) =
        (((singularChainComplex R).map f).f p).hom
          (((barycentricSubdivisionInDeg R p).app
            (SimplexCategory.toTop.obj ⦋p⦌)).hom e) :=
    congrArg (fun k ↦ k.hom e)
      ((barycentricSubdivisionInDeg R p).naturality f)
  have hsdq (z : ((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋p⦌)).X q) :
      ((barycentricSubdivisionInDeg R q).app X).hom
          ((((singularChainComplex R).map f).f q).hom z) =
        (((singularChainComplex R).map f).f q).hom
          (((barycentricSubdivisionInDeg R q).app
            (SimplexCategory.toTop.obj ⦋p⦌)).hom z) :=
    congrArg (fun k ↦ k.hom z)
      ((barycentricSubdivisionInDeg R q).naturality f)
  have hcomm (z : ((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋p⦌)).X p) :
      (((singularChainComplex R).obj X).d p q).hom
          ((((singularChainComplex R).map f).f p).hom z) =
        (((singularChainComplex R).map f).f q).hom
          ((((singularChainComplex R).obj
            (SimplexCategory.toTop.obj ⦋p⦌)).d p q).hom z) :=
    congrArg (fun k ↦ k.hom z)
      (((singularChainComplex R).map f).comm p q)
  change (((singularChainComplex R).obj X).d p q).hom
      (((barycentricSubdivisionInDeg R p).app X).hom
        (simplexToChain σ R)) =
    ((barycentricSubdivisionInDeg R q).app X).hom
      ((((singularChainComplex R).obj X).d p q).hom
        (simplexToChain σ R))
  have htail :
      (((singularChainComplex R).map f).f q).hom
          (((barycentricSubdivisionInDeg R q).app
            (SimplexCategory.toTop.obj ⦋p⦌)).hom
            ((((singularChainComplex R).obj
              (SimplexCategory.toTop.obj ⦋p⦌)).d p q).hom e)) =
        ((barycentricSubdivisionInDeg R q).app X).hom
          ((((singularChainComplex R).obj X).d p q).hom
            ((((singularChainComplex R).map f).f p).hom e)) := by
    exact (hsdq _).symm.trans (congrArg _ (hcomm e).symm)
  have hmiddle :
      (((singularChainComplex R).map f).f q).hom
          ((((singularChainComplex R).obj
            (SimplexCategory.toTop.obj ⦋p⦌)).d p q).hom
            (((barycentricSubdivisionInDeg R p).app
              (SimplexCategory.toTop.obj ⦋p⦌)).hom e)) =
        ((barycentricSubdivisionInDeg R q).app X).hom
          ((((singularChainComplex R).obj X).d p q).hom
            ((((singularChainComplex R).map f).f p).hom e)) := by
    exact (congrArg (fun z ↦ (((singularChainComplex R).map f).f q).hom z)
      h_id).trans htail
  have hall :
      (((singularChainComplex R).obj X).d p q).hom
          (((barycentricSubdivisionInDeg R p).app X).hom
            ((((singularChainComplex R).map f).f p).hom e)) =
        ((barycentricSubdivisionInDeg R q).app X).hom
          ((((singularChainComplex R).obj X).d p q).hom
            ((((singularChainComplex R).map f).f p).hom e)) := by
    exact (congrArg (fun z ↦ (((singularChainComplex R).obj X).d p q).hom z)
      hsdp).trans ((hcomm _).trans hmiddle)
  simpa only [hσ] using hall

lemma barycentricSubdivision_chainMap_one (R : Type u) [CommRing R]
    (X : TopCat.{u}) :
    (barycentricSubdivisionInDeg R 1).app X ≫
        ((singularChainComplex R).obj X).d 1 0 =
      ((singularChainComplex R).obj X).d 1 0 ≫
        (barycentricSubdivisionInDeg R 0).app X :=
  barycentricSubdivision_chainMap_of_standardSimplex R 1 0
    (barycentricSubdivision_chainMap_one_standardSimplex R) X

lemma barycentricSubdivision_chainMap_succ_standardSimplex (R : Type u) [CommRing R]
    (n : ℕ)
    (H : ∀ X : TopCat.{u},
      (barycentricSubdivisionInDeg R (n + 1)).app X ≫
          ((singularChainComplex R).obj X).d (n + 1) n =
        ((singularChainComplex R).obj X).d (n + 1) n ≫
          (barycentricSubdivisionInDeg R n).app X) :
    (((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋n + 2⦌)).d (n + 2) (n + 1)).hom
        (((barycentricSubdivisionInDeg R (n + 2)).app
          (SimplexCategory.toTop.obj ⦋n + 2⦌)).hom
          (simplexToChain (standardSimplexIdentity (n + 2)) R)) =
      ((barycentricSubdivisionInDeg R (n + 1)).app
        (SimplexCategory.toTop.obj ⦋n + 2⦌)).hom
        ((((singularChainComplex R).obj
          (SimplexCategory.toTop.obj ⦋n + 2⦌)).d (n + 2) (n + 1)).hom
          (simplexToChain (standardSimplexIdentity (n + 2)) R)) := by
  let S : TopCat.{u} := SimplexCategory.toTop.obj ⦋n + 2⦌
  let b : S := liftedStandardSimplexBarycenter (n + 2)
  let K : TopCat.Homotopy (𝟙 S)
      (TopCat.ofHom (ContinuousMap.const S b)) :=
    liftedStandardSimplexContraction (n + 2)
  let e : ((singularChainComplex R).obj S).X (n + 2) :=
    simplexToChain (standardSimplexIdentity (n + 2)) R
  let c₀ : ((singularChainComplex R).obj S).X (n + 1) :=
    (((singularChainComplex R).obj S).d (n + 2) (n + 1)).hom e
  let c : (TopCat.toSSet.obj S).obj (Opposite.op ⦋n + 1⦌) →₀ R :=
    ((barycentricSubdivisionInDeg R (n + 1)).app S).hom c₀
  rw [barycentricSubdivisionInDeg_succ_apply_standardSimplexIdentity]
  have hH :
      (((singularChainComplex R).obj S).d (n + 1) n).hom c =
        ((barycentricSubdivisionInDeg R n).app S).hom
          ((((singularChainComplex R).obj S).d (n + 1) n).hom c₀) :=
    congrArg (fun k ↦ k.hom c₀) (H S)
  have hd2 :
      (((singularChainComplex R).obj S).d (n + 1) n).hom c₀ = 0 :=
    congrArg (fun k ↦ k.hom e)
      (((singularChainComplex R).obj S).d_comp_d (n + 2) (n + 1) n)
  have hdc :
      (((singularChainComplex R).obj S).d (n + 1) n).hom c = 0 := by
    exact hH.trans ((congrArg
      (fun z ↦ ((barycentricSubdivisionInDeg R n).app S).hom z)
      hd2).trans ((barycentricSubdivisionInDeg R n).app S).hom.map_zero)
  have hconeZero :
      coneConstructionHomTopCat b K R n
          (0 : (TopCat.toSSet.obj S).obj (Opposite.op ⦋n⦌) →₀ R) = 0 :=
    (coneConstructionHomTopCat b K R n).map_zero
  calc
    _ = c - coneConstructionHomTopCat b K R n
          ((((singularChainComplex R).obj S).d (n + 1) n).hom c) :=
      coneConstructionHomTopCat_boundary b K R c
    _ = c := by
      rw [hdc]
      exact (congrArg (fun z ↦ c - z) hconeZero).trans (sub_zero c)

lemma barycentricSubdivision_chainMap_succ (R : Type u) [CommRing R]
    (n : ℕ)
    (H : ∀ X : TopCat.{u},
      (barycentricSubdivisionInDeg R (n + 1)).app X ≫
          ((singularChainComplex R).obj X).d (n + 1) n =
        ((singularChainComplex R).obj X).d (n + 1) n ≫
          (barycentricSubdivisionInDeg R n).app X)
    (X : TopCat.{u}) :
    (barycentricSubdivisionInDeg R (n + 2)).app X ≫
        ((singularChainComplex R).obj X).d (n + 2) (n + 1) =
      ((singularChainComplex R).obj X).d (n + 2) (n + 1) ≫
        (barycentricSubdivisionInDeg R (n + 1)).app X :=
  barycentricSubdivision_chainMap_of_standardSimplex R (n + 2) (n + 1)
    (barycentricSubdivision_chainMap_succ_standardSimplex R n H) X

lemma barycentricSubdivision_chainMap (R : Type u) [CommRing R]
    (n : ℕ) (X : TopCat.{u}) :
    (barycentricSubdivisionInDeg R (n + 1)).app X ≫
        ((singularChainComplex R).obj X).d (n + 1) n =
      ((singularChainComplex R).obj X).d (n + 1) n ≫
        (barycentricSubdivisionInDeg R n).app X := by
  induction n generalizing X with
  | zero => exact barycentricSubdivision_chainMap_one R X
  | succ n ih =>
      exact barycentricSubdivision_chainMap_succ R n (fun Y ↦ ih Y) X

def barycentricSubdivision (R : Type u) [CommRing R] :
    singularChainComplex R ⟶ singularChainComplex R where
  app X :=
    { f := fun n ↦ (barycentricSubdivisionInDeg R n).app X
      comm' := by
        intro i j hij
        rw [ComplexShape.down_Rel] at hij
        subst i
        exact barycentricSubdivision_chainMap R j X }
  naturality X Y f := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact (barycentricSubdivisionInDeg R n).naturality f

lemma barycentricSubdivisionInDeg_iterate_naturality
    (R : Type u) [CommRing R] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n k : ℕ)
    (c : ((singularChainComplex R).obj X).X n) :
    (((barycentricSubdivisionInDeg R n).app Y).hom)^[k]
        ((((singularChainComplex R).map f).f n).hom c) =
      (((singularChainComplex R).map f).f n).hom
        (((((barycentricSubdivisionInDeg R n).app X).hom)^[k]) c) := by
  let sdX : ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj X).X n :=
    ((barycentricSubdivisionInDeg R n).app X).hom
  let sdY : ((singularChainComplex R).obj Y).X n →ₗ[R]
      ((singularChainComplex R).obj Y).X n :=
    ((barycentricSubdivisionInDeg R n).app Y).hom
  let mapf : ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj Y).X n :=
    (((singularChainComplex R).map f).f n).hom
  change sdY^[k] (mapf c) = mapf (sdX^[k] c)
  apply (Function.Semiconj.iterate_right ?_ k c).symm
  intro z
  exact (congrArg (fun q ↦ q.hom z)
    ((barycentricSubdivisionInDeg R n).naturality f)).symm

end

end Submission.SingularExcision
