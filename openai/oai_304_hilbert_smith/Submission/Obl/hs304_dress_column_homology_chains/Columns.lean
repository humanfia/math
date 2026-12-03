import Submission.Obl.hs304_dress_column_homology_chains.Bisimplicial
import Submission.Obl.hs304_dress_column_homology_chains.ColumnAlgebra
import Submission.Obl.hs304_dress_column_homology_chains.ColumnModel
import Submission.Obl.hs304_dress_column_homology_chains.SimplexGeometry
import Submission.Obl.hs304_dress_column_homology_chains.Sums

open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_dress_column_homology_chains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

abbrev integralHomology (q : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

/-- The literal mapping-path space used in the frozen statement. -/
abbrev mappingPathSpace (f : C(X, B)) (b : B) :=
  {z : X × C(unitInterval, B) // z.2 0 = f z.1 ∧ z.2 1 = b}

/-- Its continuous projection onto the source. -/
def mappingPathProjection (f : C(X, B)) (b : B) : C(mappingPathSpace f b, X) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The simplicial section model has constant homology coefficients over a
simply connected source. -/
def columnSectionCoefficientsIso [SimplyConnectedSpace X]
    (f : C(X, B)) (x : X) (b : B) (hx : f x = b) (q : ℕ) :
    ColumnModel.secFunctor (mappingPathProjection f b) ⋙ integralHomology q ≅
    TopCat.toSSet.obj (TopCat.of X) ⋙
      sigmaConst.obj ((integralHomology q).obj (TopCat.of (Path b b))) := by
  let π := mappingPathProjection f b
  let A := TopCat.toSSet.obj (TopCat.of X)
  let W := ColumnModel.secFunctor π
  let H := integralHomology q
  let M := H.obj (TopCat.of (Path b b))
  let S (n : SimplexCategoryᵒᵖ) (a : A.obj n) : TopCat.{0} :=
    TopCat.of (ColumnModel.Sec π (ColumnModel.Δt n.unop) (ColumnModel.sMap a))
  let K (n : SimplexCategoryᵒᵖ) (a : A.obj n) := H.obj (S n a)
  let ι (n : SimplexCategoryᵒᵖ) (a : A.obj n) : K n a ⟶ (W ⋙ H).obj n :=
    H.map (TopCat.sigmaι (S n) a)
  have hι (n : SimplexCategoryᵒᵖ) : IsColimit (Cofan.mk ((W ⋙ H).obj n) (ι n)) := by
    let s := Sums.sigmaSingularHomologyIso (S n) (ModuleCat.of ℤ ℤ) q
    have hs : Sigma.desc (ι n) = s.hom := by
      apply Sigma.hom_ext
      intro a
      rw [Sigma.ι_comp_desc]
      exact (Sums.sigmaSingularHomologyIso_ι (S n) (ModuleCat.of ℤ ℤ) q a).symm
    have hdesc : IsIso (Sigma.desc (ι n)) := by rw [hs]; infer_instance
    exact Classical.choice ((Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).2
      (by
        change IsIso (Sigma.desc (ι n))
        exact hdesc))
  let e (n : SimplexCategoryᵒᵖ) (a : A.obj n) : K n a ≅ M :=
    simplexPullbackHomologyIso f x b hx n.unop (ColumnModel.sMap a) q
  let res {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (a : A.obj n) :
      S n a ⟶ S m (A.map g a) :=
    TopCat.ofHom (restrictSections π (ColumnModel.sMap a)
      (SimplexCategory.toTop.map g.unop).hom)
  let r {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (a : A.obj n) := H.map (res g a)
  refine simplicialCoproductCoordinatesIso A (W ⋙ H) K ι hι M e r ?_ ?_
  · intro n m g a
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp]
    rfl
  · intro n m g a
    exact simplexPullbackHomologyIso_naturality_of_formula f x b hx n.unop m.unop g.unop
      (ColumnModel.sMap a) q (res g a).hom (fun _ _ ↦ rfl)

/-- The column chain-complex comparison for any compatible fiberwise model. -/
def dressColumnHomologyIso (X B : TopCat.{0}) (x : X) (b : B) (f : C(X, B))
    (hx : f x = b) [SimplyConnectedSpace X]
    (V : SimplicialObject TopCat.{0})
    (e : ∀ n : SimplexCategoryᵒᵖ,
      V.obj n ≃ₜ Fiberwise (mappingPathProjection f b) (SimplexCategory.toTop.obj n.unop))
    (he : ∀ (n m : SimplexCategoryᵒᵖ) (g : n ⟶ m) (v : V.obj n),
      (e m (V.map g v)).val.1 = (e n v).val.1 ∧
      (e m (V.map g v)).val.2 =
        ((e n v).val.2).comp (SimplexCategory.toTop.map g.unop).hom)
    (q : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
      (HomologicalComplex₂.flip
        ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
          (V ⋙ (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)))) ≅
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      ((integralHomology q).obj (TopCat.of (Path b b)))).obj X := by
  let π := mappingPathProjection f b
  let hmodel : V ⋙ TopCat.toSSet ≅ (ColumnModel.secFunctor π ⋙ TopCat.toSSet).flip :=
    Functor.isoWhiskerRight
      (hs304_dress_row_homology_chains.fiberwiseModelIso π V e he) TopCat.toSSet ≪≫
      (ColumnModel.bisimplicialIso π).symm
  exact columnHomologyIsoOfSectionModel V (ColumnModel.secFunctor π) X _ q hmodel
    (columnSectionCoefficientsIso f x b hx q)

end

end Submission.Obl.hs304_dress_column_homology_chains
