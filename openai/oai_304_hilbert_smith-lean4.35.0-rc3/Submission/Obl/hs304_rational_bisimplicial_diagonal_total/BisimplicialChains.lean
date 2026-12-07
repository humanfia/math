/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.TotalComplex
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ChainFunctor
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.FreeModels

/-! # Diagonal and total chains of a bisimplicial set -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicTopology Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev BiSet := (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⥤ Type

variable (R : Type) [CommRing R]

/-- The diagonal simplicial set of a bisimplicial set. -/
def diagonal : BiSet ⥤ SSet :=
  (whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- Free simplicial chains, using the standard Finsupp model of a free module. -/
noncomputable def freeChains : SSet ⥤ ChainComplex (ModuleCat R) ℕ :=
  (SimplicialObject.whiskering _ _).obj (ModuleCat.free R) ⋙
    alternatingFaceMapComplex (ModuleCat R)

theorem freeChains_d (X : SSet) (n : ℕ) :
    ((freeChains R).obj X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (ModuleCat.free R).map (X.δ i) := by
  apply AlgebraicTopology.alternatingFaceMapComplex_obj_d

/-- The Finsupp construction agrees naturally with Mathlib's simplicial chains. -/
noncomputable def freeChainsIso : freeChains R ≅
    (SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R) :=
  Functor.isoWhiskerRight
    ((SimplicialObject.whiskering _ _).mapIso (FreeModels.freeSigmaIso R))
    (alternatingFaceMapComplex (ModuleCat R))

/-- Chains on the diagonal. -/
noncomputable def diagonalChains : BiSet ⥤ ChainComplex (ModuleCat R) ℕ :=
  diagonal ⋙ freeChains R

/-- The commuting bicomplex obtained by applying free chains in each direction. -/
noncomputable def bicomplex : BiSet ⥤
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  Functor.curry ⋙ (SimplicialObject.whiskering _ _).obj (freeChains R) ⋙
    alternatingFaceMapComplex (ChainComplex (ModuleCat R) ℕ)

theorem bicomplex_d_horizontal (X : BiSet) (n t : ℕ) :
    (((bicomplex R).obj X).d (n + 1) n).f t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (ModuleCat.free R).map (X.map ((SimplexCategory.δ i).op, 𝟙 (op ⦋t⦌))) := by
  let Z : SimplicialObject (ChainComplex (ModuleCat R) ℕ) :=
    ((SimplicialObject.whiskering _ _).obj (freeChains R)).obj (Functor.curry.obj X)
  change (HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) t).map
    (((alternatingFaceMapComplex _).obj Z).d (n + 1) n) = _
  rw [alternatingFaceMapComplex_obj_d]
  simp only [AlternatingFaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

/-- Total chains, with Mathlib's standard differential signs. -/
noncomputable def totalChains : BiSet ⥤ ChainComplex (ModuleCat R) ℕ :=
  bicomplex R ⋙ HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.down ℕ)

/-- The bisimplicial simplex representing evaluation in bidegree `(p,q)`. -/
def model (p q : ℕ) : BiSet := coyoneda.obj (op (op ⦋p⦌, op ⦋q⦌))

/-- Diagonal chains, as a single complex of natural functors. -/
noncomputable def diagonalComplex : ChainComplex (BiSetᵒᵖᵒᵖ ⥤ ModuleCat R) ℕ :=
  ChainFunctor.ofFunctor ((opOpEquivalence BiSet).functor ⋙ diagonalChains R)

/-- Total chains, as a single complex of natural functors. -/
noncomputable def totalComplex : ChainComplex (BiSetᵒᵖᵒᵖ ⥤ ModuleCat R) ℕ :=
  ChainFunctor.ofFunctor ((opOpEquivalence BiSet).functor ⋙ totalChains R)

/-- A diagonal-chain degree has the diagonal rectangular simplex as its model. -/
noncomputable def diagonalBasis (n : ℕ) :
    AcyclicModels.ModelBasis ((diagonalComplex R).X n) :=
  FreeModels.freeEvaluationBasis R (op ⦋n⦌, op ⦋n⦌)

/-- A free chain in a fixed bidegree, regarded as a natural functor. -/
noncomputable def cell (p q : ℕ) : BiSetᵒᵖᵒᵖ ⥤ ModuleCat R :=
  (opOpEquivalence BiSet).functor ⋙
    (evaluation _ (Type)).obj (op ⦋p⦌, op ⦋q⦌) ⋙ ModuleCat.free R

/-- The inclusion of one bidegree in its total degree. -/
noncomputable def cellInclusion (p q n : ℕ) (h : p + q = n) :
    cell R p q ⟶ (totalComplex R).X n where
  app X := ((bicomplex R).obj X.unop.unop).ιTotal (ComplexShape.down ℕ) p q n h
  naturality _X _Y f :=
    (HomologicalComplex₂.ιTotal_map _ _ ((bicomplex R).map f.unop.unop)
      (ComplexShape.down ℕ) p q n h).symm

/-- The total degree is the coproduct of its bidegrees, naturally in the
bisimplicial set. -/
noncomputable def totalDegreeToSum (n : ℕ) : (totalComplex R).X n ⟶
    ∐ (fun d : {ij : ℕ × ℕ // ij.1 + ij.2 = n} => cell R d.1.1 d.1.2) where
  app X := ((bicomplex R).obj X.unop.unop).totalDesc
    (c₁₂ := ComplexShape.down ℕ) (i₁₂ := n)
    (fun p q h => (Sigma.ι
      (fun d : {ij : ℕ × ℕ // ij.1 + ij.2 = n} => cell R d.1.1 d.1.2)
      ⟨(p, q), h⟩).app X)
  naturality X Y f := by
    apply HomologicalComplex₂.total.hom_ext (K := (bicomplex R).obj X.unop.unop)
      (ComplexShape.down ℕ)
    intro p q h
    change ((bicomplex R).obj X.unop.unop).ιTotal (ComplexShape.down ℕ) p q n h ≫
      (HomologicalComplex₂.total.map ((bicomplex R).map f.unop.unop)
        (ComplexShape.down ℕ)).f n ≫ _ = _
    rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ι_totalDesc,
      HomologicalComplex₂.ι_totalDesc_assoc]
    exact (Sigma.ι
      (fun d : {ij : ℕ × ℕ // ij.1 + ij.2 = n} => cell R d.1.1 d.1.2)
      ⟨(p, q), h⟩).naturality f

/-- The natural coproduct presentation of a total-chain degree. -/
noncomputable def totalDegreeIso (n : ℕ) : (totalComplex R).X n ≅
    ∐ (fun d : {ij : ℕ × ℕ // ij.1 + ij.2 = n} => cell R d.1.1 d.1.2) where
  hom := totalDegreeToSum R n
  inv := Sigma.desc (fun d => cellInclusion R d.1.1 d.1.2 n d.2)
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply HomologicalComplex₂.total.hom_ext (K := (bicomplex R).obj X.unop.unop)
      (ComplexShape.down ℕ)
    intro p q h
    simp [totalDegreeToSum, cellInclusion, totalComplex, ChainFunctor.ofFunctor, totalChains]
  inv_hom_id := by
    apply Sigma.hom_ext
    intro d
    rw [Sigma.ι_comp_desc_assoc]
    apply NatTrans.ext
    funext X
    simp [totalDegreeToSum, cellInclusion]

/-- Each total-chain degree is freely modelled on all rectangular simplices
on that degree's finite diagonal. -/
noncomputable def totalBasis (n : ℕ) : AcyclicModels.ModelBasis ((totalComplex R).X n) :=
  AcyclicModels.ModelBasis.ofIso (totalDegreeIso R n)
    (AcyclicModels.ModelBasis.coproduct _
      (fun d => FreeModels.freeEvaluationBasis R (op ⦋d.1.1⦌, op ⦋d.1.2⦌)))

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains
