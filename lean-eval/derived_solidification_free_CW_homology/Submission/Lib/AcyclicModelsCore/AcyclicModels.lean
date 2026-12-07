import Mathlib
import ChallengeDeps
import Submission.Lib.AcyclicModelsCore.RelativeNullHomotopy

/-! Degreewise model lifts for the singular complex. -/

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace Submission.Lib.AcyclicModelsCore

section Transpose

variable {T C : Type*} [Category* T] [Category* C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι}

/-- Transpose a functor to complexes into a complex of functors. -/
def complexOfFunctor (F : T ⥤ HomologicalComplex C c) : HomologicalComplex (T ⥤ C) c where
  X i := F ⋙ HomologicalComplex.eval C c i
  d i j := {
    app t := (F.obj t).d i j
    naturality t t' f := (F.map f).comm i j }
  shape i j hij := by
    ext t
    exact (F.obj t).shape i j hij
  d_comp_d' i j k hij hjk := by
    ext t
    exact (F.obj t).d_comp_d i j k

def complexOfFunctorIso (F : T ⥤ HomologicalComplex C c) :
    (complexOfFunctor F).asFunctor ≅ F := Iso.refl _

end Transpose

section ModelLifts

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  (R : C) [Projective R]

abbrev singularDegree (n : ℕ) : TopCat.{0} ⥤ C :=
  ((singularChainComplexFunctor C).obj R) ⋙ HomologicalComplex.eval C (.down ℕ) n

/-- To lift a morphism out of singular n-chains through an exact short
complex of functors, exactness is needed only at the standard n-simplex. -/
def modelLift (n : ℕ) (S : ShortComplex (TopCat.{0} ⥤ C))
    (hS : (S.map ((evaluation TopCat C).obj (SimplexCategory.toTop.obj ⦋n⦌))).Exact)
    (f : singularDegree R n ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    singularDegree R n ⟶ S.X₁ := by
  let adj := singularChainComplexFunctorAdjunction C n
  let a := adj.homEquiv R S.X₂ f
  have ha : a ≫ S.g.app (SimplexCategory.toTop.obj ⦋n⦌) = 0 := by
    change (adj.unit.app R ≫ f.app _) ≫ S.g.app _ = 0
    rw [Category.assoc, ← NatTrans.comp_app, hf]
    exact comp_zero
  exact (adj.homEquiv R S.X₁).symm (hS.liftFromProjective a ha)

theorem modelLift_comp (n : ℕ) (S : ShortComplex (TopCat.{0} ⥤ C))
    (hS : (S.map ((evaluation TopCat C).obj (SimplexCategory.toTop.obj ⦋n⦌))).Exact)
    (f : singularDegree R n ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    modelLift R n S hS f hf ≫ S.f = f := by
  apply (singularChainComplexFunctorAdjunction C n).homEquiv R S.X₂ |>.injective
  rw [Adjunction.homEquiv_naturality_right]
  delta modelLift
  rw [Equiv.apply_symm_apply]
  exact hS.liftFromProjective_comp _ _

end ModelLifts

section ModelNullhomotopy

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  (R : C) [Projective R]

abbrev singularCochainOfFunctors : CochainComplex (TopCat.{0} ⥤ C) ℤ :=
  complexOfFunctor (((singularChainComplexFunctor C).obj R) ⋙
    ComplexShape.embeddingDownNat.extendFunctor C)

omit [Projective R] in
theorem singularCochain_strictlyLE : (singularCochainOfFunctors R).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro m hm
  apply Functor.isZero
  intro X
  apply HomologicalComplex.isZero_extend_X
  intro n hn
  change -(n : ℤ) = m at hn
  lia

def singularCochainXIso (n : ℕ) (m : ℤ)
    (h : ComplexShape.embeddingDownNat.f n = m) :
    (singularCochainOfFunctors R).X m ≅ singularDegree R n :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (ComplexShape.embeddingDownNat.extendFunctorCompEvalIso C h)

set_option backward.isDefEq.respectTransparency false in
/-- A complex acyclic on all simplex models receives only nullhomotopic maps
from the singular complex, in the category of functors. -/
theorem singular_nullhomotopy_on_models
    (L : CochainComplex (TopCat.{0} ⥤ C) ℤ)
    (hL : ∀ n : ℕ, (L.asFunctor.obj (SimplexCategory.toTop.obj ⦋n⦌)).Acyclic)
    (f : singularCochainOfFunctors R ⟶ L) : Nonempty (Homotopy f 0) := by
  have := singularCochain_strictlyLE R
  apply nullhomotopy_from_relative_lifts f 0
  intro m hm a ha
  let n := (-m).toNat
  have hn : ComplexShape.embeddingDownNat.f n = m := by
    change -(n : ℤ) = m
    change -((-m).toNat : ℤ) = m
    omega
  let e := singularCochainXIso R n m hn
  let S := L.sc' (m - 1) m (m + 1)
  have hS : (S.map ((evaluation TopCat C).obj (SimplexCategory.toTop.obj ⦋n⦌))).Exact := by
    change ((L.asFunctor.obj (SimplexCategory.toTop.obj ⦋n⦌)).sc' (m - 1) m (m + 1)).Exact
    exact ((L.asFunctor.obj (SimplexCategory.toTop.obj ⦋n⦌)).exactAt_iff'
      (m - 1) m (m + 1) (CochainComplex.prev ℤ m) (CochainComplex.next ℤ m)).mp (hL n m)
  have he : (e.inv ≫ a) ≫ S.g = 0 := by
    change (e.inv ≫ a) ≫ L.d m (m + 1) = 0
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun b ↦ e.inv ≫ b) ha).trans (comp_zero))
  refine ⟨e.hom ≫ modelLift R n S hS (e.inv ≫ a) he, ?_⟩
  change (e.hom ≫ modelLift R n S hS (e.inv ≫ a) he) ≫ S.f = a
  calc
    (e.hom ≫ modelLift R n S hS (e.inv ≫ a) he) ≫ S.f =
        e.hom ≫ (modelLift R n S hS (e.inv ≫ a) he ≫ S.f) := Category.assoc _ _ _
    _ = e.hom ≫ (e.inv ≫ a) :=
      congrArg (fun b ↦ e.hom ≫ b) (modelLift_comp R n S hS (e.inv ≫ a) he)
    _ = (e.hom ≫ e.inv) ≫ a := (Category.assoc _ _ _).symm
    _ = a := (congrArg (fun b ↦ b ≫ a) e.hom_inv_id).trans (Category.id_comp a)

end ModelNullhomotopy

end Submission.Lib.AcyclicModelsCore
