-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SemialgebraicWitt.Restricted
import Submission.Lib.HS304CategoricalForms.TriangularFunctor
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
  [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]
  {D : Duality C} {E : Duality B}

/-- The actual comparison with a dual triangle, retaining the specified shift
comparison on the native exact duality functor. -/
def nativeDualTriangleComparison (F : ExactDualityFunctor D E) (T : Triangle C) :
    letI := F.commShift
    F.functor.mapTriangle.obj (D.dualTriangle T) ≅
      E.dualTriangle (F.functor.mapTriangle.obj T) := by
  letI := D.commShift
  letI := E.commShift
  letI := F.commShift
  letI := D.additive
  letI := E.additive
  letI := F.additive
  letI : NatTrans.CommShift F.comparison.hom ℤ := F.comparisonShift
  let OT := (triangleOpEquivalence C).functor.obj (op T)
  exact
    (Functor.mapTriangleCompIso D.functor F.functor).symm.app OT ≪≫
    (Functor.mapTriangleIso F.comparison).app OT ≪≫
    (Functor.mapTriangleCompIso F.functor.op E.functor).app OT ≪≫
    E.functor.mapTriangle.mapIso
      (F.functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T).symm

/-- Components of the comparison of full dual triangles. -/
theorem nativeDualTriangleComparison_components (F : ExactDualityFunctor D E)
    (T : Triangle C) :
    (nativeDualTriangleComparison F T).hom.hom₁ =
        (F.toDualityFunctor.compare T.obj₃).hom ∧
    (nativeDualTriangleComparison F T).hom.hom₃ =
        (F.toDualityFunctor.compare T.obj₁).hom := by
  constructor
  · change (𝟙 _ ≫ (F.toDualityFunctor.compare T.obj₃).hom ≫
      𝟙 _ ≫ E.functor.map (𝟙 _)) = _
    simp
  · change (𝟙 _ ≫ (F.toDualityFunctor.compare T.obj₁).hom ≫
      𝟙 _ ≫ E.functor.map (𝟙 _)) = _
    simp

/-- An exact native duality functor is an exact functor for the accepted
categorical forms API, with its full connecting comparison. -/
def categoricalFunctor (F : DualityFunctor D E) :
    Submission.Lib.HS304CategoricalForms.DualityFunctor
      (categoricalDuality D) (categoricalDuality E) where
  functor := F.functor
  comparison := F.comparison
  coherent := F.coherent

/-- The form structures have the same actual pairing. -/
def categoricalForm (A : D.Form) : (categoricalDuality D).Form where
  obj := A.obj
  pairing := A.pairing
  symmetric := A.symmetric

/-- Forgetting the change of presentation of a form. -/
def nativeForm (A : (categoricalDuality D).Form) : D.Form where
  obj := A.obj
  pairing := A.pairing
  symmetric := A.symmetric

/-- Lagrangians use the same distinguished triangle and connecting square. -/
def categoricalLagrangian (A : D.Form) (L : A.Lagrangian) :
    letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
    (categoricalForm A).Lagrangian := by
  letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
  exact
    { obj := L.obj
      inclusion := L.inclusion
      connecting := L.connecting
      distinguished := L.distinguished
      selfdual := L.selfdual }

/-- The reverse passage also keeps the whole lagrangian triangle. -/
def nativeLagrangian (A : (categoricalDuality D).Form)
    (L : letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift; A.Lagrangian) : (nativeForm A).Lagrangian := by
  letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
  exact
    { obj := L.obj
      inclusion := L.inclusion
      connecting := L.connecting
      distinguished := L.distinguished
      selfdual := L.selfdual }

/-- The native exactness fields imply the categorical connecting identity. -/
theorem categoricalFunctor_exact (F : ExactDualityFunctor D E) :
    letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
    letI : (categoricalDuality E).functor.CommShift ℤ := E.commShift
    letI : (categoricalFunctor F.toDualityFunctor).functor.CommShift ℤ := F.commShift
    (categoricalFunctor F.toDualityFunctor).Exact := by
  letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
  letI : (categoricalDuality E).functor.CommShift ℤ := E.commShift
  letI : (categoricalFunctor F.toDualityFunctor).functor.CommShift ℤ := F.commShift
  refine ⟨⟨F.distinguished⟩, ?_⟩
  intro T
  have h := (nativeDualTriangleComparison F T).hom.comm₃
  rw [(nativeDualTriangleComparison_components F T).1,
    (nativeDualTriangleComparison_components F T).2] at h
  exact h

/-- Native exact duality functors transport the entire distinguished
lagrangian, by the accepted categorical transport theorem. -/
def nativeMapLagrangian (F : ExactDualityFunctor D E) (A : D.Form)
    (L : A.Lagrangian) : (F.toDualityFunctor.mapForm A).Lagrangian := by
  letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
  letI : (categoricalDuality E).functor.CommShift ℤ := E.commShift
  letI : (categoricalFunctor F.toDualityFunctor).functor.CommShift ℤ := F.commShift
  letI : (categoricalFunctor F.toDualityFunctor).Exact := categoricalFunctor_exact F
  exact nativeLagrangian _
    ((categoricalFunctor F.toDualityFunctor).mapLagrangian
      (categoricalForm A) (categoricalLagrangian A L))

/-- A full faithful exact functor reflects the connecting square when the
image self-duality has the prescribed biduality and duality components. -/
theorem native_reflect_selfdual (F : ExactDualityFunctor D E)
    [F.functor.Full] [F.functor.Faithful] (A : D.Form) (l : C) (i : l ⟶ A.obj)
    (δ : D.obj l ⟶ l⟦(1 : ℤ)⟧)
    (s : letI := F.commShift
      F.functor.mapTriangle.obj (A.lagrangianTriangle l i δ) ≅
        E.dualTriangle (F.functor.mapTriangle.obj (A.lagrangianTriangle l i δ)))
    (h₁ : s.hom.hom₁ = F.functor.map (D.eta l).hom ≫
      (F.toDualityFunctor.compare (D.obj l)).hom)
    (h₃ : s.hom.hom₃ = (F.toDualityFunctor.compare l).hom) :
    δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta l).hom =
      (D.dualTriangle (A.lagrangianTriangle l i δ)).mor₃ := by
  letI := F.commShift
  let S := A.lagrangianTriangle l i δ
  let c := nativeDualTriangleComparison F S
  let f := s.hom ≫ c.inv
  let g := F.functor.mapTriangle.preimage f
  have hg : F.functor.mapTriangle.map g = f := Functor.map_preimage _ _
  have h₁' : s.hom.hom₁ = F.functor.map (D.eta l).hom ≫ c.hom.hom₁ := by
    rw [(nativeDualTriangleComparison_components F S).1]
    exact h₁
  have h₃' : s.hom.hom₃ = c.hom.hom₃ := by
    rw [(nativeDualTriangleComparison_components F S).2]
    exact h₃
  have hg₁ : g.hom₁ = (D.eta l).hom := by
    apply F.functor.map_injective
    calc
      F.functor.map g.hom₁ = f.hom₁ := congrArg TriangleMorphism.hom₁ hg
      _ = F.functor.map (D.eta l).hom := by
        dsimp only [f]
        rw [comp_hom₁, h₁', Category.assoc,
          Iso.hom_inv_id_triangle_hom₁]
        exact Category.comp_id _
  have hg₃ : g.hom₃ = 𝟙 (D.obj l) := by
    apply F.functor.map_injective
    calc
      F.functor.map g.hom₃ = f.hom₃ := congrArg TriangleMorphism.hom₃ hg
      _ = F.functor.map (𝟙 (D.obj l)) := by
        dsimp only [f]
        rw [comp_hom₃, h₃', Iso.hom_inv_id_triangle_hom₃]
        exact (F.functor.map_id _).symm
  have hc := g.comm₃
  rw [hg₁, hg₃] at hc
  exact hc.trans (Category.id_comp _)

end
end Submission.Lib.HS304SemialgebraicWitt
