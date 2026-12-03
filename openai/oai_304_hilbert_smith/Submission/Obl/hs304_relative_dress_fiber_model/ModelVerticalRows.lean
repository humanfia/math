import Submission.Obl.hs304_relative_dress_fiber_model.ModelEdge

namespace Submission.Obl.hs304_relative_dress_fiber_model

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Transpose the two simplex variables before taking chains. -/
def modelColumnSimplicialSet (p : C(E, B)) : SimplicialObject SSet.{0} :=
  (DressModel.rowSpaces p ⋙ TopCat.toSSet).flip

theorem modelColumnSimplicialSet_obj (p : C(E, B)) (a : SimplexCategoryᵒᵖ) :
    (modelColumnSimplicialSet p).obj a = rowColumnSSet p a.unop.len := rfl

theorem modelColumnSimplicialSet_map (p : C(E, B)) {s s' : ℕ} (f : ⦋s'⦌ ⟶ ⦋s⦌) :
    (modelColumnSimplicialSet p).map f.op = rowColumnRestrict p f := rfl

/-- The model may equally be formed by first taking chains in each column. -/
def dressAsColumnsIso (R : Type) [Ring R] (p : C(E, B)) :
    DressModel.dress R p ≅
      (AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).obj
        (modelColumnSimplicialSet p ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)) :=
  HomologicalComplex.Hom.isoOfComponents (dressColumnIso R p) (by
    intro s s' hs
    obtain rfl : s = s' + 1 := hs.symm
    ext t : 1
    simp only [HomologicalComplex.comp_f]
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    conv_rhs =>
      change ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).obj
        (TopCat.toSSet.obj ((DressModel.rowSpaces p).obj (op ⦋t⦌)) ⋙
          sigmaConst.obj (ModuleCat.of R R))).d (s' + 1) s'
      rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    change (∑ i : Fin (s' + 2), (-1 : ℤ) ^ i.val •
      SSet.chainComplexMap (rowColumnRestrict p (SimplexCategory.δ i))
        (ModuleCat.of R R)).f t =
      ∑ i : Fin (s' + 2), (-1 : ℤ) ^ i.val •
        (SSet.chainComplexMap (rowColumnRestrict p (SimplexCategory.δ i))
          (ModuleCat.of R R)).f t
    simpa only [HomologicalComplex.Hom.fAddMonoidHom_apply,
      HomologicalComplex.zsmul_f_apply] using
      map_sum (HomologicalComplex.Hom.fAddMonoidHom t)
        (fun i : Fin (s' + 2) => (-1 : ℤ) ^ i.val •
          SSet.chainComplexMap (rowColumnRestrict p (SimplexCategory.δ i))
            (ModuleCat.of R R)) Finset.univ)

/-- The vertical-homology row of Dress's bicomplex is the alternating
complex of the simplicial column homology objects. -/
def dressVerticalHomologyRowIso (R : Type) [Ring R] (p : C(E, B)) (q : ℕ) :
    ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.dress R p) ≅
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).obj
        (modelColumnSimplicialSet p ⋙ SSet.homologyFunctor (ModuleCat.of R R) q) :=
  ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapIso (dressAsColumnsIso R p) ≪≫
      (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
        (homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q)).app
          (modelColumnSimplicialSet p ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} R)).obj
            (ModuleCat.of R R))

/-- The natural column coproduct comparison is exactly the simplicial
section-homology coefficient row. -/
def modelSectionSimplicialHomologyIso {C : Type*} [Category* C] [Abelian C]
    [HasCoproducts.{0} C] [AB4OfSize.{0} C] (p : C(E, B)) (M : C) (q : ℕ) :
    modelColumnSimplicialSet p ⋙ SSet.homologyFunctor M q ≅
      CoefficientRow.sectionModules p M q :=
  NatIso.ofComponents (fun a => rowColumnHomologyIso p M a.unop.len q)
    (fun {a b} f => by
      change SSet.homologyMap (rowColumnRestrict p f.unop) M q ≫
          (rowColumnHomologyIso p M b.unop.len q).hom =
        (rowColumnHomologyIso p M a.unop.len q).hom ≫ _
      rw [rowColumnHomologyIso_restrict]
      rfl)

/-- The actual vertical homology row of Dress's bicomplex is the
alternating complex of the section-homology coefficients. -/
def dressSectionHomologyRowIso (R : Type) [Ring R] (p : C(E, B)) (q : ℕ) :
    ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.dress R p) ≅
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).obj
        (CoefficientRow.sectionModules p (ModuleCat.of R R) q) :=
  dressVerticalHomologyRowIso R p q ≪≫
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).mapIso
      (modelSectionSimplicialHomologyIso p (ModuleCat.of R R) q)

/-- The positive fiber edge of the explicit relative Dress bicomplex. -/
def relativeDress_fiber_edge (R : Type) [Ring R] [SimplyConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) (n : ℕ) (hn : 0 < n) :
    (((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.relativeDress R p)).homology 1 ≅
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj
          (ModuleCat.of R R)).obj (TopCat.of (Fiber p b)) :=
  relativeDress_fiber_edge_of_rowIso R p hp b n hn (dressSectionHomologyRowIso R p n)

end

end Submission.Obl.hs304_relative_dress_fiber_model
