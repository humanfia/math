-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.DualityFunctor
import Submission.Lib.HS304CategoricalForms.TriangularForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Exact functors preserving duality transport actual lagrangian triangles. -/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality Submission.Lib.HS304CategoricalForms.DualityFunctor

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ]

namespace Duality

variable (D : Duality C) [D.functor.CommShift ℤ]

/-- The dual triangle construction as a contravariant functor. -/
noncomputable def dualTriangleFunctor : (Triangle C)ᵒᵖ ⥤ Triangle C :=
  (triangleOpEquivalence C).functor ⋙ D.functor.mapTriangle

end Duality

namespace DualityFunctor

variable {D : Duality C} {E : Duality B} (F : DualityFunctor D E)
  [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [F.functor.CommShift ℤ]
  [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject B] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- Exactness, including compatibility of the duality comparison with
connecting morphisms. The other two squares follow from naturality. -/
class Exact : Prop where
  triangulated : F.functor.IsTriangulated
  connecting : ∀ T : Triangle C,
    (F.functor.mapTriangle.obj (D.dualTriangle T)).mor₃ ≫
        (shiftFunctor B (1 : ℤ)).map (F.compare T.obj₃).hom =
      (F.compare T.obj₁).hom ≫ (E.dualTriangle (F.functor.mapTriangle.obj T)).mor₃

scoped instance [hF : F.Exact] : F.functor.IsTriangulated := hF.triangulated

/-- An exact duality comparison is an isomorphism of the full triangles. -/
noncomputable def dualTriangleComparison [F.Exact] (T : Triangle C) :
    F.functor.mapTriangle.obj (D.dualTriangle T) ≅
      E.dualTriangle (F.functor.mapTriangle.obj T) :=
  Triangle.isoMk _ _ (F.compare T.obj₃) (F.compare T.obj₂) (F.compare T.obj₁)
    (F.naturality T.mor₂) (F.naturality T.mor₁) (Exact.connecting T)

variable [F.Exact]

/-- The third object of the transported lagrangian triangle is changed
from F(DL) to D(FL) by the duality comparison. -/
noncomputable def lagrangianTriangleIso (A : D.Form) (L : A.Lagrangian) :
    F.functor.mapTriangle.obj L.triangle ≅
      (F.mapForm A).lagrangianTriangle (F.functor.obj L.obj)
        (F.functor.map L.inclusion)
        ((F.compare L.obj).inv ≫ F.functor.map L.connecting ≫
          (F.functor.commShiftIso (1 : ℤ)).hom.app L.obj) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (F.compare L.obj) (by
    change F.functor.map L.inclusion ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.map L.inclusion
    simp) (by
    change F.functor.map (A.pairing.hom ≫ D.map L.inclusion) ≫ (F.compare L.obj).hom =
      𝟙 _ ≫ (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
        E.map (F.functor.map L.inclusion)
    rw [F.functor.map_comp, Category.assoc, F.naturality L.inclusion]
    simp only [Category.id_comp, Category.assoc]) (by
    change (F.functor.map L.connecting ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app L.obj) ≫
        (shiftFunctor B (1 : ℤ)).map (𝟙 _) =
      (F.compare L.obj).hom ≫ (F.compare L.obj).inv ≫ F.functor.map L.connecting ≫
        (F.functor.commShiftIso (1 : ℤ)).hom.app L.obj
    rw [(shiftFunctor B (1 : ℤ)).map_id (F.functor.obj L.obj)]
    exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc (F.compare L.obj) _).symm)

/-- The transported self-duality diagram is obtained from the original
self-dual triangle, the exact comparison, and the change of its third object. -/
noncomputable def transportedSelfdualIso (A : D.Form) (L : A.Lagrangian) :
    (F.mapForm A).lagrangianTriangle (F.functor.obj L.obj)
        (F.functor.map L.inclusion)
        ((F.compare L.obj).inv ≫ F.functor.map L.connecting ≫
          (F.functor.commShiftIso (1 : ℤ)).hom.app L.obj) ≅
      E.dualTriangle ((F.mapForm A).lagrangianTriangle (F.functor.obj L.obj)
        (F.functor.map L.inclusion)
        ((F.compare L.obj).inv ≫ F.functor.map L.connecting ≫
          (F.functor.commShiftIso (1 : ℤ)).hom.app L.obj)) :=
  (F.lagrangianTriangleIso A L).symm ≪≫
    F.functor.mapTriangle.mapIso L.selfdualIso ≪≫
    F.dualTriangleComparison L.triangle ≪≫
    (E.dualTriangleFunctor.mapIso (F.lagrangianTriangleIso A L).op).symm

@[simp] theorem transportedSelfdualIso_hom₁ (A : D.Form) (L : A.Lagrangian) :
    (F.transportedSelfdualIso A L).hom.hom₁ = (E.eta (F.functor.obj L.obj)).hom := by
  change 𝟙 _ ≫ F.functor.map (D.eta L.obj).hom ≫
      (F.compare (D.obj L.obj)).hom ≫ E.map (F.compare L.obj).inv = _
  rw [Category.id_comp, ← Category.assoc, F.coherence L.obj, Category.assoc,
    ← E.map_comp, Iso.inv_hom_id, E.map_id, Category.comp_id]

@[simp] theorem transportedSelfdualIso_hom₂ (A : D.Form) (L : A.Lagrangian) :
    (F.transportedSelfdualIso A L).hom.hom₂ = (F.mapForm A).pairing.hom := by
  change 𝟙 _ ≫ F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom ≫ E.map (𝟙 _) = _
  rw [E.map_id, Category.comp_id, Category.id_comp]
  rfl

@[simp] theorem transportedSelfdualIso_hom₃ (A : D.Form) (L : A.Lagrangian) :
    (F.transportedSelfdualIso A L).hom.hom₃ = 𝟙 _ := by
  change (F.compare L.obj).inv ≫ F.functor.map (𝟙 _) ≫
    (F.compare L.obj).hom ≫ E.map (𝟙 _) = _
  rw [F.functor.map_id, E.map_id, Category.comp_id, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- Exact functors preserving duality send lagrangians to lagrangians. -/
noncomputable def mapLagrangian (A : D.Form) (L : A.Lagrangian) : (F.mapForm A).Lagrangian where
  obj := F.functor.obj L.obj
  inclusion := F.functor.map L.inclusion
  connecting := (F.compare L.obj).inv ≫ F.functor.map L.connecting ≫
    (F.functor.commShiftIso (1 : ℤ)).hom.app L.obj
  distinguished := Pretriangulated.isomorphic_distinguished _
    (F.functor.map_distinguished _ L.distinguished) _ (F.lagrangianTriangleIso A L).symm
  selfdual := by
    have h := (F.transportedSelfdualIso A L).hom.comm₃
    rw [F.transportedSelfdualIso_hom₁ A L, F.transportedSelfdualIso_hom₃ A L] at h
    exact h.trans (Category.id_comp _)

theorem map_isNeutral (A : D.Form) (hA : A.IsNeutral) : (F.mapForm A).IsNeutral := by
  obtain ⟨L⟩ := hA
  exact ⟨F.mapLagrangian A L⟩

variable [HasBinaryBiproducts C] [HasBinaryBiproducts B]
  [D.functor.Additive] [E.functor.Additive] [F.functor.Additive] [D.Exact] [E.Exact]

-- Keep the exact source/target dualities in the public quotient API.
set_option linter.unusedSectionVars false

/-- The induced map on the concrete quotient by neutral distinguished triangles. -/
noncomputable def mapWittGroup : WittGroup D →+ WittGroup E :=
  liftWittGroup D ((formToWitt E).comp F.mapFormGroup) (by
    intro A hA
    change formToWitt E (F.mapFormGroup (formClass D A)) = 0
    rw [F.mapFormGroup_formClass]
    exact wittClass_neutral E _ (F.map_isNeutral A hA))

@[simp] theorem mapWittGroup_wittClass (A : D.Form) :
    F.mapWittGroup (wittClass D A) = wittClass E (F.mapForm A) := by
  change formToWitt E (F.mapFormGroup (formClass D A)) = _
  rw [F.mapFormGroup_formClass]
  rfl

@[simp] theorem mapWittGroup_projectorClass (A : D.Form) (e : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hs : A.SelfAdjoint e) :
    F.mapWittGroup (wittProjectorClass D A e he hs) =
      wittProjectorClass E (F.mapForm A) (F.functor.map e)
        (F.map_idempotent e he) (F.map_selfAdjoint A e hs) := by
  change formToWitt E (F.mapFormGroup (projectorClass D A e he hs)) = _
  rw [F.mapFormGroup_projectorClass]
  rfl

/-- Compatible natural isomorphisms induce the same map on Witt groups. -/
theorem mapWittGroup_eq_of_natIso (G : DualityFunctor D E)
    [G.functor.CommShift ℤ] [G.Exact] [G.functor.Additive]
    (η : F.functor ≅ G.functor)
    (hη : ∀ X : C, (η.app (D.obj X)).hom ≫ (G.compare X).hom ≫
      E.map (η.app X).hom = (F.compare X).hom) :
    F.mapWittGroup = G.mapWittGroup := by
  apply wittGroup_hom_ext D
  intro A
  rw [F.mapWittGroup_wittClass, G.mapWittGroup_wittClass]
  exact wittClass_isometry E (F.isometryOfNatIso G η hη A)

end DualityFunctor
end Submission.Lib.HS304CategoricalForms
