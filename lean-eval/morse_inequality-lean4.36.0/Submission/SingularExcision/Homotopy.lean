import Submission.SingularExcision.ChainMap

/-!
# The barycentric subdivision homotopy

This file constructs the chain homotopy between barycentric subdivision and the identity that is
used to prove the open-cover subcomplex inclusion is a quasi-isomorphism.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u

/-- The singular-chain functor evaluated in one degree. -/
private abbrev singularChainEval (R : Type u) [Ring R] (n : ℕ) :=
  singularChainComplex R ⋙
    HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n

private abbrev singularChainNatTransLinearMap
    (R : Type u) [Ring R] (n m : ℕ)
    (s : singularChainEval R n ⟶ singularChainEval R m)
    (X : TopCat.{u}) :
    ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj X).X m :=
  (s.app X).hom

/-- The differential of the singular-chain functor, viewed degreewise as a
natural transformation. -/
private def singularChainDifferential (R : Type u) [Ring R] (n : ℕ) :
    singularChainEval R (n + 1) ⟶ singularChainEval R n where
  app X := ((singularChainComplex R).obj X).d (n + 1) n
  naturality _ _ f := ((singularChainComplex R).map f).comm (n + 1) n

private abbrev standardSimplexTop (n : ℕ) : TopCat.{u} :=
  SimplexCategory.toTop.obj ⦋n⦌

private def standardSimplexChain
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularChainComplex R).obj (standardSimplexTop n)).X n :=
  simplexToChain (standardSimplexIdentity n) R

/-- Extend a chain on the standard `n`-simplex naturally over all singular
`n`-simplices, allowing the target chain to have a different degree. -/
private def singularChainNatTransOfStandardChain
    (R : Type u) [Ring R] (n m : ℕ)
    (c : ((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋n⦌)).X m) :
    singularChainEval R n ⟶ singularChainEval R m where
  app X := ModuleCat.ofHom <|
    (singularChainComplexBasis R X n).constr ℕ (fun σ ↦
      (((singularChainComplex R).map (singularSimplexTopMap σ)).f m).hom c)
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply (singularChainComplexBasis R _ n).ext
    intro σ
    change ((singularChainComplexBasis R Y n).constr ℕ (fun τ ↦
          (((singularChainComplex R).map (singularSimplexTopMap τ)).f m).hom c))
        ((((singularChainComplex R).map f).f n).hom
          (singularChainComplexBasis R X n σ)) =
      (((singularChainComplex R).map f).f m).hom
        (((singularChainComplexBasis R X n).constr ℕ (fun τ ↦
          (((singularChainComplex R).map (singularSimplexTopMap τ)).f m).hom c))
          (singularChainComplexBasis R X n σ))
    rw [Module.Basis.constr_basis, singularChainComplexBasis_apply,
      singularChainComplex_map, ← singularChainComplexBasis_apply,
      Module.Basis.constr_basis, singularSimplexTopMap_naturality]
    have h := congrArg (fun k ↦ (k.f m).hom c)
      ((singularChainComplex R).map_comp (singularSimplexTopMap σ) f)
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply] using h

/-- One positive-degree step of the subdivision homotopy recursion. -/
private def barycentricSubdivisionHomotopyStep
    (R : Type u) [CommRing R] (n : ℕ)
    (s : singularChainEval R n ⟶ singularChainEval R (n + 1)) :
    singularChainEval R (n + 1) ⟶ singularChainEval R (n + 2) :=
  let S := standardSimplexTop (n + 1)
  let e := standardSimplexChain R (n + 1)
  let sd_e : ((singularChainComplex R).obj S).X (n + 1) :=
    ((barycentricSubdivisionInDeg R (n + 1)).app S).hom e
  let s_de : ((singularChainComplex R).obj S).X (n + 1) :=
    (s.app S).hom
      ((((singularChainComplex R).obj S).d (n + 1) n).hom e)
  singularChainNatTransOfStandardChain R (n + 1) (n + 2) <|
    coneConstructionHomTopCat (liftedStandardSimplexBarycenter (n + 1))
      (liftedStandardSimplexContraction (n + 1)) R (n + 1)
      (e - sd_e - s_de)

/-- The recursively constructed degree-raising maps in the subdivision
homotopy. -/
private def barycentricSubdivisionHomotopyInDeg
    (R : Type u) [CommRing R] :
    (n : ℕ) → singularChainEval R n ⟶ singularChainEval R (n + 1) :=
  fun n ↦ match n with
  | 0 => 0
  | n + 1 =>
      barycentricSubdivisionHomotopyStep R n
        (barycentricSubdivisionHomotopyInDeg R n)
termination_by n => n

private abbrev barycentricSubdivisionLinearMap
    (R : Type u) [CommRing R] (n : ℕ) (X : TopCat.{u}) :
    ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj X).X n :=
  ((barycentricSubdivisionInDeg R n).app X).hom

private abbrev barycentricSubdivisionHomotopyLinearMap
    (R : Type u) [CommRing R] (n : ℕ) (X : TopCat.{u}) :
    ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj X).X (n + 1) :=
  ((barycentricSubdivisionHomotopyInDeg R n).app X).hom

private lemma barycentricSubdivisionHomotopyStep_apply_standardSimplex
    (R : Type u) [CommRing R] (n : ℕ)
    (s : singularChainEval R n ⟶ singularChainEval R (n + 1)) :
    ((barycentricSubdivisionHomotopyStep R n s).app
        (standardSimplexTop (n + 1))).hom
        (standardSimplexChain R (n + 1)) =
      coneConstructionHomTopCat
        (liftedStandardSimplexBarycenter (n + 1))
        (liftedStandardSimplexContraction (n + 1)) R (n + 1)
        (standardSimplexChain R (n + 1) -
          barycentricSubdivisionLinearMap R (n + 1)
            (standardSimplexTop (n + 1)) (standardSimplexChain R (n + 1)) -
          singularChainNatTransLinearMap R n (n + 1) s
            (standardSimplexTop (n + 1))
            ((((singularChainComplex R).obj
              (standardSimplexTop (n + 1))).d (n + 1) n).hom
              (standardSimplexChain R (n + 1)))) := by
  unfold barycentricSubdivisionHomotopyStep
  dsimp only
  unfold standardSimplexChain standardSimplexTop
  unfold singularChainNatTransOfStandardChain
  dsimp only
  change
    ((singularChainComplexBasis R
      (SimplexCategory.toTop.obj ⦋n + 1⦌) (n + 1)).constr ℕ
        (fun σ ↦
          ((((singularChainComplex R).map
            (singularSimplexTopMap σ)).f (n + 2)).hom _ :
              ((singularChainComplex R).obj
                (SimplexCategory.toTop.obj ⦋n + 1⦌)).X (n + 2))))
        (singularChainComplexBasis R
          (SimplexCategory.toTop.obj ⦋n + 1⦌) (n + 1)
          (standardSimplexIdentity (n + 1))) = _
  rw [Module.Basis.constr_basis,
    singularSimplexTopMap_standardSimplexIdentity,
    (singularChainComplex R).map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma barycentricSubdivisionHomotopyInDeg_succ_apply_standardSimplex
    (R : Type u) [CommRing R] (n : ℕ) :
    barycentricSubdivisionHomotopyLinearMap R (n + 1)
        (standardSimplexTop (n + 1)) (standardSimplexChain R (n + 1)) =
      coneConstructionHomTopCat
        (liftedStandardSimplexBarycenter (n + 1))
        (liftedStandardSimplexContraction (n + 1)) R (n + 1)
        (standardSimplexChain R (n + 1) -
          barycentricSubdivisionLinearMap R (n + 1)
            (standardSimplexTop (n + 1)) (standardSimplexChain R (n + 1)) -
          barycentricSubdivisionHomotopyLinearMap R n
            (standardSimplexTop (n + 1))
            ((((singularChainComplex R).obj
              (standardSimplexTop (n + 1))).d (n + 1) n).hom
              (standardSimplexChain R (n + 1)))) := by
  change ((barycentricSubdivisionHomotopyInDeg R (n + 1)).app
    (standardSimplexTop (n + 1))).hom (standardSimplexChain R (n + 1)) = _
  rw [barycentricSubdivisionHomotopyInDeg.eq_def]
  exact barycentricSubdivisionHomotopyStep_apply_standardSimplex R n
    (barycentricSubdivisionHomotopyInDeg R n)

private lemma barycentricSubdivisionHomotopyInDeg_zero_comm
    (R : Type u) [CommRing R] :
    𝟙 (singularChainEval R 0) =
      barycentricSubdivisionHomotopyInDeg R 0 ≫
          singularChainDifferential R 0 +
        barycentricSubdivisionInDeg R 0 := by
  simp [barycentricSubdivisionHomotopyInDeg, barycentricSubdivisionInDeg]

private lemma singularChainNatTrans_eq_of_standardChain
    (R : Type u) [Ring R] (n : ℕ)
    (f g : singularChainEval R n ⟶ singularChainEval R n)
    (h :
      singularChainNatTransLinearMap R n n f (standardSimplexTop n)
          (standardSimplexChain R n) =
        singularChainNatTransLinearMap R n n g (standardSimplexTop n)
          (standardSimplexChain R n)) :
    f = g := by
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply (singularChainComplexBasis R X n).ext
  intro σ
  let p : standardSimplexTop n ⟶ X := singularSimplexTopMap σ
  let e := standardSimplexChain R n
  have he :
      ((((singularChainComplex R).map p).f n).hom e) =
        simplexToChain σ R := by
    dsimp [p, e, standardSimplexChain, standardSimplexTop]
    change Finsupp.mapDomain
        ((TopCat.toSSet.map (singularSimplexTopMap σ)).app
          (Opposite.op ⦋n⦌))
        (Finsupp.single (standardSimplexIdentity n) 1) =
      Finsupp.single σ 1
    rw [Finsupp.mapDomain_single]
    rfl
  have hf := congrArg (fun q ↦ q.hom e) (f.naturality p)
  have hg := congrArg (fun q ↦ q.hom e) (g.naturality p)
  change singularChainNatTransLinearMap R n n f X
      ((((singularChainComplex R).map p).f n).hom e) =
    (((singularChainComplex R).map p).f n).hom
      (singularChainNatTransLinearMap R n n f (standardSimplexTop n) e) at hf
  change singularChainNatTransLinearMap R n n g X
      ((((singularChainComplex R).map p).f n).hom e) =
    (((singularChainComplex R).map p).f n).hom
      (singularChainNatTransLinearMap R n n g (standardSimplexTop n) e) at hg
  change singularChainNatTransLinearMap R n n f X
      (simplexToChain σ R) =
    singularChainNatTransLinearMap R n n g X
      (simplexToChain σ R)
  rw [← he, hf, hg, h]

set_option backward.isDefEq.respectTransparency false in
/-- The inductive cone calculation on the fundamental chain of a standard
simplex. -/
private lemma barycentricSubdivisionHomotopy_standard_comm_of
    (R : Type u) [CommRing R] (n : ℕ) :
    let S := standardSimplexTop (n + 1)
    let e := standardSimplexChain R (n + 1)
    let de :=
      (((singularChainComplex R).obj S).d (n + 1) n).hom e
    (((singularChainComplex R).obj S).d (n + 1) n).hom
          (barycentricSubdivisionHomotopyLinearMap R n S de) +
        barycentricSubdivisionLinearMap R n S de = de →
      e =
        barycentricSubdivisionHomotopyLinearMap R n S de +
          (((singularChainComplex R).obj S).d (n + 2) (n + 1)).hom
            (barycentricSubdivisionHomotopyLinearMap R (n + 1) S e) +
          barycentricSubdivisionLinearMap R (n + 1) S e := by
  dsimp only
  intro hde
  let S := standardSimplexTop (n + 1)
  let e := standardSimplexChain R (n + 1)
  let b : S := liftedStandardSimplexBarycenter (n + 1)
  let K : TopCat.Homotopy (𝟙 S)
      (TopCat.ofHom (ContinuousMap.const S b)) :=
    liftedStandardSimplexContraction (n + 1)
  let de : ((singularChainComplex R).obj S).X n :=
    (((singularChainComplex R).obj S).d (n + 1) n).hom e
  let c : ((singularChainComplex R).obj S).X (n + 1) :=
    e - barycentricSubdivisionLinearMap R (n + 1) S e -
      barycentricSubdivisionHomotopyLinearMap R n S de
  have hsd :
      (((singularChainComplex R).obj S).d (n + 1) n).hom
          (barycentricSubdivisionLinearMap R (n + 1) S e) =
        barycentricSubdivisionLinearMap R n S de := by
    have h := congrArg (fun q ↦ q.hom e)
      (barycentricSubdivision_chainMap R n S)
    exact h
  have hdc :
      (((singularChainComplex R).obj S).d (n + 1) n).hom c = 0 := by
    dsimp [c]
    rw [map_sub, map_sub, hsd]
    rw [← hde]
    abel
  have hs :
      barycentricSubdivisionHomotopyLinearMap R (n + 1) S e =
        coneConstructionHomTopCat b K R (n + 1) c := by
    exact barycentricSubdivisionHomotopyInDeg_succ_apply_standardSimplex R n
  have hboundary :
      (((singularChainComplex R).obj S).d (n + 2) (n + 1)).hom
          (barycentricSubdivisionHomotopyLinearMap R (n + 1) S e) = c := by
    rw [hs]
    let lowerCone : ((singularChainComplex R).obj S).X (n + 1) :=
      coneConstructionHomTopCat b K R n
        ((((singularChainComplex R).obj S).d (n + 1) n).hom c)
    have hlowerCone : lowerCone = 0 := by
      dsimp [lowerCone]
      rw [hdc, map_zero]
    calc
      _ = c - lowerCone :=
        coneConstructionHomTopCat_boundary b K R c
      _ = c := by rw [hlowerCone, sub_zero]
  rw [hboundary]
  dsimp [c]
  abel

private lemma barycentricSubdivisionHomotopyInDeg_succ_comm
    (R : Type u) [CommRing R] (n : ℕ) :
    𝟙 (singularChainEval R (n + 1)) =
      singularChainDifferential R n ≫
          barycentricSubdivisionHomotopyInDeg R n +
        barycentricSubdivisionHomotopyInDeg R (n + 1) ≫
          singularChainDifferential R (n + 1) +
        barycentricSubdivisionInDeg R (n + 1) := by
  induction n with
  | zero =>
      apply singularChainNatTrans_eq_of_standardChain R 1
      change standardSimplexChain R 1 =
        barycentricSubdivisionHomotopyLinearMap R 0 (standardSimplexTop 1)
            ((((singularChainComplex R).obj
              (standardSimplexTop 1)).d 1 0).hom
              (standardSimplexChain R 1)) +
          (((singularChainComplex R).obj
            (standardSimplexTop 1)).d 2 1).hom
            (barycentricSubdivisionHomotopyLinearMap R 1
              (standardSimplexTop 1) (standardSimplexChain R 1)) +
          barycentricSubdivisionLinearMap R 1 (standardSimplexTop 1)
            (standardSimplexChain R 1)
      apply barycentricSubdivisionHomotopy_standard_comm_of R 0
      let S := standardSimplexTop 1
      let e := standardSimplexChain R 1
      let de : ((singularChainComplex R).obj S).X 0 :=
        (((singularChainComplex R).obj S).d 1 0).hom e
      have h0App := congrArg
        (fun q : singularChainEval R 0 ⟶ singularChainEval R 0 ↦
          q.app S) (barycentricSubdivisionHomotopyInDeg_zero_comm R)
      have h0De := congrArg (fun q ↦ q.hom de) h0App
      change de =
        (((singularChainComplex R).obj S).d 1 0).hom
            (barycentricSubdivisionHomotopyLinearMap R 0 S de) +
          barycentricSubdivisionLinearMap R 0 S de at h0De
      exact h0De.symm
  | succ n ih =>
      apply singularChainNatTrans_eq_of_standardChain R (n + 2)
      let S := standardSimplexTop (n + 2)
      let e := standardSimplexChain R (n + 2)
      let de : ((singularChainComplex R).obj S).X (n + 1) :=
        (((singularChainComplex R).obj S).d (n + 2) (n + 1)).hom e
      have hdd :
          (((singularChainComplex R).obj S).d (n + 1) n).hom de = 0 := by
        have h := congrArg (fun q ↦ q.hom e)
          (((singularChainComplex R).obj S).d_comp_d (n + 2) (n + 1) n)
        exact h
      have ihApp := congrArg
        (fun q : singularChainEval R (n + 1) ⟶
            singularChainEval R (n + 1) ↦ q.app S) ih
      have ihDe := congrArg (fun q ↦ q.hom de) ihApp
      change de =
        barycentricSubdivisionHomotopyLinearMap R n S
            ((((singularChainComplex R).obj S).d (n + 1) n).hom de) +
          (((singularChainComplex R).obj S).d (n + 2) (n + 1)).hom
            (barycentricSubdivisionHomotopyLinearMap R (n + 1) S de) +
          barycentricSubdivisionLinearMap R (n + 1) S de at ihDe
      rw [hdd, map_zero, zero_add] at ihDe
      change e =
        barycentricSubdivisionHomotopyLinearMap R (n + 1) S de +
          (((singularChainComplex R).obj S).d (n + 3) (n + 2)).hom
            (barycentricSubdivisionHomotopyLinearMap R (n + 2) S e) +
          barycentricSubdivisionLinearMap R (n + 2) S e
      apply barycentricSubdivisionHomotopy_standard_comm_of R (n + 1)
      exact ihDe.symm

private def barycentricSubdivisionHomotopyHom
    (R : Type u) [CommRing R] (X : TopCat.{u}) (i j : ℕ) :
    ((singularChainComplex R).obj X).X i ⟶
      ((singularChainComplex R).obj X).X j :=
  if h : i + 1 = j then
    (barycentricSubdivisionHomotopyInDeg R i).app X ≫
      eqToHom (congrArg
        (fun k ↦ ((singularChainComplex R).obj X).X k) h)
  else 0

@[simp]
private lemma barycentricSubdivisionHomotopyHom_self_succ
    (R : Type u) [CommRing R] (X : TopCat.{u}) (i : ℕ) :
    barycentricSubdivisionHomotopyHom R X i (i + 1) =
      (barycentricSubdivisionHomotopyInDeg R i).app X := by
  rw [barycentricSubdivisionHomotopyHom]
  split_ifs with h
  · have hh : h = (rfl : i + 1 = i + 1) := Subsingleton.elim _ _
    rw [hh]
    exact Category.comp_id _
  · exact (h rfl).elim

/-- Barycentric subdivision is naturally chain homotopic to the identity. -/
def barycentricSubdivisionHomotopicId
    (R : Type u) [CommRing R] (X : TopCat.{u}) :
    Homotopy (𝟙 ((singularChainComplex R).obj X))
      ((barycentricSubdivision R).app X) where
  hom := barycentricSubdivisionHomotopyHom R X
  zero i j hij := by
    rw [barycentricSubdivisionHomotopyHom]
    split_ifs with h
    · exfalso
      apply hij
      rw [ComplexShape.down_Rel]
      omega
    · rfl
  comm i := by
    cases i with
    | zero =>
        have hApp := congrArg
          (fun q : singularChainEval R 0 ⟶ singularChainEval R 0 ↦
            q.app X) (barycentricSubdivisionHomotopyInDeg_zero_comm R)
        rw [Homotopy.dNext_zero_chainComplex,
          Homotopy.prevD_chainComplex]
        rw [zero_add, barycentricSubdivisionHomotopyHom_self_succ]
        exact hApp
    | succ n =>
        have hApp := congrArg
          (fun q : singularChainEval R (n + 1) ⟶
              singularChainEval R (n + 1) ↦ q.app X)
          (barycentricSubdivisionHomotopyInDeg_succ_comm R n)
        rw [Homotopy.dNext_succ_chainComplex,
          Homotopy.prevD_chainComplex]
        rw [barycentricSubdivisionHomotopyHom_self_succ,
          barycentricSubdivisionHomotopyHom_self_succ]
        exact hApp

lemma barycentricSubdivisionHomotopy_apply_simplex
    (R : Type u) [CommRing R] (X : TopCat.{u}) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    (((barycentricSubdivisionHomotopicId R X).hom n (n + 1)).hom
        (simplexToChain σ R)) =
      (((singularChainComplex R).map
        (singularSimplexTopMap σ)).f (n + 1)).hom
        (((barycentricSubdivisionHomotopicId R
          (SimplexCategory.toTop.obj ⦋n⦌)).hom n (n + 1)).hom
          (simplexToChain (standardSimplexIdentity n) R)) := by
  change (barycentricSubdivisionHomotopyHom R X n (n + 1)).hom
      (simplexToChain σ R) =
    (((singularChainComplex R).map
      (singularSimplexTopMap σ)).f (n + 1)).hom
      ((barycentricSubdivisionHomotopyHom R
        (standardSimplexTop n) n (n + 1)).hom
        (standardSimplexChain R n))
  rw [barycentricSubdivisionHomotopyHom_self_succ,
    barycentricSubdivisionHomotopyHom_self_succ]
  change barycentricSubdivisionHomotopyLinearMap R n X
      (simplexToChain σ R) =
    (((singularChainComplex R).map
      (singularSimplexTopMap σ)).f (n + 1)).hom
      (barycentricSubdivisionHomotopyLinearMap R n
        (standardSimplexTop n) (standardSimplexChain R n))
  let p : standardSimplexTop n ⟶ X := singularSimplexTopMap σ
  let e := standardSimplexChain R n
  have he :
      ((((singularChainComplex R).map p).f n).hom e) =
        simplexToChain σ R := by
    dsimp [p, e, standardSimplexChain, standardSimplexTop]
    change Finsupp.mapDomain
        ((TopCat.toSSet.map (singularSimplexTopMap σ)).app
          (Opposite.op ⦋n⦌))
        (Finsupp.single (standardSimplexIdentity n) 1) =
      Finsupp.single σ 1
    rw [Finsupp.mapDomain_single]
    rfl
  have hnat := congrArg (fun q ↦ q.hom e)
    ((barycentricSubdivisionHomotopyInDeg R n).naturality p)
  change barycentricSubdivisionHomotopyLinearMap R n X
      ((((singularChainComplex R).map p).f n).hom e) =
    (((singularChainComplex R).map p).f (n + 1)).hom
      (barycentricSubdivisionHomotopyLinearMap R n
        (standardSimplexTop n) e) at hnat
  rw [he] at hnat
  exact hnat

end

end Submission.SingularExcision
