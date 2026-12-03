import Submission.Lib.HS304CategoricalForms.RestrictedDuality
import Submission.Lib.HS304CategoricalForms.DualityFunctor
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.CategoricalLocalization

open CategoryTheory Opposite

noncomputable section

variable {C : Type 1} [Category.{1} C]
  (D : Submission.Lib.HS304CategoricalForms.Duality C) (W : MorphismProperty C)
  (hW : ∀ {X Y : C} (f : X ⟶ Y), W f → W (D.map f))

include hW

/-- The original contravariant functor followed by actual localization inverts W. -/
theorem opposite_inverts : W.IsInvertedBy (D.functor.rightOp ⋙ W.Q.op) := by
  intro X Y f hf
  haveI : IsIso (W.Q.map (D.map f)) := Localization.inverts W.Q W _ (hW f hf)
  change IsIso ((W.Q.map (D.map f)).op)
  infer_instance

/-- A strict lift with unchanged object representatives. -/
def liftedOpposite : W.Localization ⥤ W.Localizationᵒᵖ :=
  Localization.Construction.lift (D.functor.rightOp ⋙ W.Q.op) (opposite_inverts D W hW)

/-- The contravariant functor on the actual categorical localization. -/
def functor : W.Localizationᵒᵖ ⥤ W.Localization := (liftedOpposite D W hW).leftOp

/-- On global morphisms, the descended functor is the actual original dual. -/
theorem map_Q_op {X Y : C} (f : X ⟶ Y) :
    (functor D W hW).map (W.Q.map f).op = W.Q.map (D.map f) := by
  have h := CategoryTheory.Functor.congr_hom
    (Localization.Construction.fac (D.functor.rightOp ⋙ W.Q.op)
      (opposite_inverts D W hW)) f
  exact congrArg Quiver.Hom.unop h

/-- The bidual map on global objects, before extending its naturality. -/
def bidualOnCore : W.Q ⟶ W.Q ⋙ (functor D W hW).rightOp ⋙ functor D W hW where
  app X := W.Q.map (D.eta X).hom
  naturality X Y f := by
    change W.Q.map f ≫ W.Q.map (D.eta Y).hom =
      W.Q.map (D.eta X).hom ≫ (functor D W hW).map
        ((functor D W hW).map (W.Q.map f).op).op
    rw [map_Q_op, map_Q_op, ← W.Q.map_comp, ← W.Q.map_comp, D.bidual_naturality]

/-- The bidual map on the entire localization. -/
def bidualHom : 𝟭 W.Localization ⟶ (functor D W hW).rightOp ⋙ functor D W hW :=
  Localization.Construction.natTransExtension (bidualOnCore D W hW)

theorem bidualHom_app (X : C) :
    (bidualHom D W hW).app (W.Q.obj X) = W.Q.map (D.eta X).hom := by
  exact Localization.Construction.NatTransExtension.app_eq
    (W := W) (F₁ := 𝟭 W.Localization)
    (F₂ := (functor D W hW).rightOp ⋙ functor D W hW) (bidualOnCore D W hW) X

local instance bidualHom_app_isIso (X : W.Localization) :
    IsIso ((bidualHom D W hW).app X) := by
  obtain ⟨⟨X⟩⟩ := X
  change IsIso ((bidualHom D W hW).app (W.Q.obj X))
  rw [bidualHom_app]
  infer_instance

/-- Biduality on the categorical localization. -/
def bidual : 𝟭 W.Localization ≅ (functor D W hW).rightOp ⋙ functor D W hW := by
  letI : IsIso (bidualHom D W hW) := NatIso.isIso_of_isIso_app _
  exact asIso (bidualHom D W hW)

/-- Localization retains the original, coherent biduality. -/
def duality : Submission.Lib.HS304CategoricalForms.Duality W.Localization where
  functor := functor D W hW
  bidual := bidual D W hW
  coherence := by
    rintro ⟨⟨X⟩⟩
    change (bidualHom D W hW).app (W.Q.obj (D.obj X)) ≫
      (functor D W hW).map ((bidualHom D W hW).app (W.Q.obj X)).op = 𝟙 _
    rw [bidualHom_app, bidualHom_app, map_Q_op, ← W.Q.map_comp, D.coherence]
    exact W.Q.map_id _

/-- The projection comparison is the identity on every actual object. -/
def projectionComparison : D.functor ⋙ W.Q ≅ W.Q.op ⋙ functor D W hW :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change W.Q.map (D.map f.unop) ≫ 𝟙 _ =
      𝟙 _ ≫ (functor D W hW).map (W.Q.map f.unop).op
    rw [Category.comp_id, Category.id_comp, map_Q_op])

/-- The genuine localization projection preserves the inherited duality. -/
def projection : Submission.Lib.HS304CategoricalForms.DualityFunctor D (duality D W hW) where
  functor := W.Q
  comparison := projectionComparison D W hW
  coherent X := by
    change W.Q.map (D.eta X).hom ≫ 𝟙 _ =
      (bidualHom D W hW).app (W.Q.obj X) ≫
        (functor D W hW).map (𝟙 (W.Q.obj (D.obj X))).op
    rw [bidualHom_app]
    change W.Q.map (D.eta X).hom ≫ 𝟙 _ =
      W.Q.map (D.eta X).hom ≫
        (functor D W hW).map (𝟙 (op (W.Q.obj (D.obj X))))
    exact congrArg (fun z : W.Q.obj (D.obj (D.obj X)) ⟶ W.Q.obj (D.obj (D.obj X)) =>
      W.Q.map (D.eta X).hom ≫ z)
        ((functor D W hW).map_id (op (W.Q.obj (D.obj X)))).symm

section Additive

variable [Preadditive C] [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions]
  [D.functor.Additive]

/-- Additivity descends along the actual localization. -/
theorem functor_additive : (functor D W hW).Additive := by
  apply (Localization.functor_additive_iff W.Q.op W.op (functor D W hW)).mpr
  exact CategoryTheory.Functor.additive_of_iso (projectionComparison D W hW)

end Additive

section Shift

open CategoryTheory.Pretriangulated.Opposite

variable [HasShift C ℤ] [W.IsCompatibleWithShift ℤ] [D.functor.CommShift ℤ]

local instance projectionLifting :
    Localization.Lifting W.Q.op W.op (D.functor ⋙ W.Q) (functor D W hW) :=
  ⟨(projectionComparison D W hW).symm⟩

/-- The descended dual has the shift comparison induced by the original dual. -/
@[instance_reducible] def commShift : (functor D W hW).CommShift ℤ :=
  CategoryTheory.Functor.commShiftOfLocalization W.Q.op W.op ℤ
    (D.functor ⋙ W.Q) (functor D W hW)

/-- The actual projection comparison respects the specified shift signs. -/
theorem projectionComparison_commShift :
    letI := commShift D W hW
    NatTrans.CommShift (projectionComparison D W hW).hom ℤ := by
  letI := commShift D W hW
  change NatTrans.CommShift
    (Localization.Lifting.iso W.Q.op W.op (D.functor ⋙ W.Q) (functor D W hW)).inv ℤ
  infer_instance

end Shift

end
end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.CategoricalLocalization
