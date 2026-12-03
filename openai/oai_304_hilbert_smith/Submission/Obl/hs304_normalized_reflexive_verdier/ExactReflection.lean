import Submission.Obl.hs304_normalized_reflexive_verdier.DualTriangleComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_normalized_reflexive_verdier

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {D : Duality C} {E : Duality B} (F : ExactDualityFunctor D E)

local instance : D.functor.CommShift ℤ := D.commShift
local instance : E.functor.CommShift ℤ := E.commShift
local instance : F.functor.CommShift ℤ := F.commShift
local instance : D.functor.Additive := D.additive
local instance : E.functor.Additive := E.additive
local instance : F.functor.Additive := F.additive
local instance : NatTrans.CommShift F.comparison.hom ℤ := F.comparisonShift

/-- Twice applying the exact comparison gives the actual bidual triangle comparison. -/
def doubleDualTriangleComparison (T : Triangle C) :
    F.functor.mapTriangle.obj (D.dualTriangle (D.dualTriangle T)) ≅
      E.dualTriangle (E.dualTriangle (F.functor.mapTriangle.obj T)) :=
  dualTriangleComparison F (D.dualTriangle T) ≪≫
    (((triangleOpEquivalence B).functor ⋙ E.functor.mapTriangle).mapIso
      (dualTriangleComparison F T).op).symm

@[simp] theorem doubleDualTriangleComparison_hom₁ (T : Triangle C) :
    (doubleDualTriangleComparison F T).hom.hom₁ =
      (F.compare (D.obj T.obj₁)).hom ≫ E.map (F.compare T.obj₁).inv := by
  dsimp [doubleDualTriangleComparison]
  rw [dualTriangleComparison_hom₁]
  change (F.compare (D.obj T.obj₁)).hom ≫
    E.map ((dualTriangleComparison F T).inv.hom₃) = _
  have h : (dualTriangleComparison F T).inv.hom₃ = (F.compare T.obj₁).inv := by
    apply (cancel_mono (F.compare T.obj₁).hom).mp
    rw [Iso.inv_hom_id]
    have hi := congrArg (fun a => a.hom₃) (dualTriangleComparison F T).inv_hom_id
    simpa only [comp_hom₃, dualTriangleComparison_hom₃, id_hom₃] using hi
  rw [h]
  rfl

@[simp] theorem doubleDualTriangleComparison_hom₃ (T : Triangle C) :
    (doubleDualTriangleComparison F T).hom.hom₃ =
      (F.compare (D.obj T.obj₃)).hom ≫ E.map (F.compare T.obj₃).inv := by
  dsimp [doubleDualTriangleComparison]
  rw [dualTriangleComparison_hom₃]
  change (F.compare (D.obj T.obj₃)).hom ≫
    E.map ((dualTriangleComparison F T).inv.hom₁) = _
  have h : (dualTriangleComparison F T).inv.hom₁ = (F.compare T.obj₃).inv := by
    apply (cancel_mono (F.compare T.obj₃).hom).mp
    rw [Iso.inv_hom_id]
    have hi := congrArg (fun a => a.hom₁) (dualTriangleComparison F T).inv_hom_id
    simpa only [comp_hom₁, dualTriangleComparison_hom₁, id_hom₁] using hi
  rw [h]
  rfl

/-- Biduality coherence is exactly the first component of the double comparison. -/
theorem doubleDualTriangleComparison_eta₁ (T : Triangle C) :
    F.functor.map (D.eta T.obj₁).hom ≫
      (doubleDualTriangleComparison F T).hom.hom₁ =
        (E.eta (F.functor.obj T.obj₁)).hom := by
  rw [doubleDualTriangleComparison_hom₁, ← Category.assoc, F.coherent,
    Category.assoc, ← E.map_comp, Iso.inv_hom_id, E.map_id, Category.comp_id]

/-- The third component is the same biduality coherence on the third object. -/
theorem doubleDualTriangleComparison_eta₃ (T : Triangle C) :
    F.functor.map (D.eta T.obj₃).hom ≫
      (doubleDualTriangleComparison F T).hom.hom₃ =
        (E.eta (F.functor.obj T.obj₃)).hom := by
  rw [doubleDualTriangleComparison_hom₃, ← Category.assoc, F.coherent,
    Category.assoc, ← E.map_comp, Iso.inv_hom_id, E.map_id, Category.comp_id]

/-- A faithful exact duality functor which reflects distinguished triangles
also reflects exactness of the duality, including bidual connecting squares. -/
theorem duality_isExact_of_faithful [F.functor.Faithful]
    (hE : E.IsExact)
    (hreflect : ∀ T : Triangle C,
      F.functor.mapTriangle.obj T ∈ distTriang B → T ∈ distTriang C) : D.IsExact := by
  constructor
  · intro T hT
    apply hreflect
    exact isomorphic_distinguished _ (hE.1 _ (F.distinguished T hT)) _
      (dualTriangleComparison F T)
  · intro T
    let e := doubleDualTriangleComparison F T
    have h : (F.functor.mapTriangle.obj T).mor₃ ≫
          (shiftFunctor B (1 : ℤ)).map (F.functor.map (D.eta T.obj₁).hom) =
        F.functor.map (D.eta T.obj₃).hom ≫
          (F.functor.mapTriangle.obj (D.dualTriangle (D.dualTriangle T))).mor₃ := by
      apply (cancel_mono ((shiftFunctor B (1 : ℤ)).map e.hom.hom₁)).mp
      calc
        _ = (F.functor.mapTriangle.obj T).mor₃ ≫
            (shiftFunctor B (1 : ℤ)).map
              (F.functor.map (D.eta T.obj₁).hom ≫ e.hom.hom₁) := by
              rw [Functor.map_comp, Category.assoc]
        _ = (F.functor.mapTriangle.obj T).mor₃ ≫
            (shiftFunctor B (1 : ℤ)).map (E.eta (F.functor.obj T.obj₁)).hom := by
              rw [doubleDualTriangleComparison_eta₁]
        _ = (E.eta (F.functor.obj T.obj₃)).hom ≫
            (E.dualTriangle (E.dualTriangle (F.functor.mapTriangle.obj T))).mor₃ :=
              hE.2 _
        _ = (F.functor.map (D.eta T.obj₃).hom ≫ e.hom.hom₃) ≫
            (E.dualTriangle (E.dualTriangle (F.functor.mapTriangle.obj T))).mor₃ := by
              rw [doubleDualTriangleComparison_eta₃]
        _ = _ := by rw [Category.assoc, ← e.hom.comm₃, Category.assoc]
    apply F.functor.map_injective
    apply (cancel_mono ((F.functor.commShiftIso (1 : ℤ)).hom.app
      (D.obj (D.obj T.obj₁)))).mp
    simp only [Functor.map_comp, Category.assoc]
    rw [F.functor.commShiftIso_hom_naturality]
    simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Category.assoc] at h
    exact h

end
end Submission.Obl.hs304_normalized_reflexive_verdier
