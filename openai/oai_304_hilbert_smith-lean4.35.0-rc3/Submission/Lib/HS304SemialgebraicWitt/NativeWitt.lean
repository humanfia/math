-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SemialgebraicWitt.NativeFunctor

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

section Relations

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] (D : Duality C)

/-- Each native defining relation vanishes in the native quotient. -/
theorem nativeWitt_relation (x : FreeAbelianGroup D.Form) (h : WittRelation D x) :
    QuotientAddGroup.mk' (wittRelations D) x = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure h)

theorem nativeWittClass_isometry {A B : D.Form} (e : A.Isometry B) :
    wittClass D A = wittClass D B := by
  apply sub_eq_zero.mp
  exact (map_sub (QuotientAddGroup.mk' (wittRelations D)) _ _).symm.trans
    (nativeWitt_relation D _ (WittRelation.isometry A B e))

theorem nativeWittClass_orthogonal {A B E : D.Form} (h : A.IsOrthogonalSum B E) :
    wittClass D E = wittClass D A + wittClass D B := by
  have hz : wittClass D E - wittClass D A - wittClass D B = 0 := by
    simpa only [map_sub, wittClass] using
      nativeWitt_relation D _ (WittRelation.orthogonal A B E h)
  exact sub_eq_zero.mp (by simpa only [sub_sub] using hz)

theorem nativeWittClass_opposite {A B : D.Form} (h : A.IsOpposite B) :
    wittClass D A + wittClass D B = 0 := by
  simpa only [map_add, wittClass] using
    nativeWitt_relation D _ (WittRelation.opposite A B h)

theorem nativeWittClass_neutral {A : D.Form} (h : A.IsNeutral) : wittClass D A = 0 :=
  nativeWitt_relation D _ (WittRelation.neutral A h)

/-- The native form classes generate its explicit integral quotient. -/
theorem nativeWitt_hom_ext {G : Type*} [AddCommGroup G]
    (f g : WittGroup D →+ G)
    (h : ∀ A : D.Form, f (wittClass D A) = g (wittClass D A)) : f = g := by
  have hf : f.comp (QuotientAddGroup.mk' (wittRelations D)) =
      g.comp (QuotientAddGroup.mk' (wittRelations D)) :=
    FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations D) x
  exact DFunLike.congr_fun hf a

end Relations

section Functor

variable {C B : Type*} [Category* C] [Category* B]
  [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

local instance nativeCategoricalSourceAdditive : (categoricalDuality D).functor.Additive := D.additive
local instance nativeCategoricalTargetAdditive : (categoricalDuality E).functor.Additive := E.additive

/-- Isometries of native forms transport by the accepted categorical theorem. -/
def nativeMapIsometry (F : DualityFunctor D E) {A A' : D.Form}
    (e : A.Isometry A') : (F.mapForm A).Isometry (F.mapForm A') := by
  let e' : (categoricalForm A).Isometry (categoricalForm A') :=
    { iso := e.iso, preserves := e.preserves }
  let k := (categoricalFunctor F).mapIsometry e'
  exact { iso := k.iso, preserves := k.preserves }

/-- The block-pairing relation is preserved through the actual biproduct
comparison, including when its sum form is given by an arbitrary isometry. -/
theorem nativeMapOrthogonal (F : DualityFunctor D E) (hF : F.functor.Additive)
    {A A' Z : D.Form} (h : A.IsOrthogonalSum A' Z) :
    (F.mapForm A).IsOrthogonalSum (F.mapForm A') (F.mapForm Z) := by
  letI : (categoricalFunctor F).functor.Additive := hF
  obtain ⟨e, he⟩ := h
  let e' : (categoricalForm Z).Isometry
      ((categoricalForm A).orthogonalSum (categoricalForm A')) :=
    { iso := e, preserves := he }
  let k := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    ((categoricalFunctor F).mapIsometry e')
    ((categoricalFunctor F).mapOrthogonalIsometry (categoricalForm A) (categoricalForm A'))
  exact ⟨k.iso, k.preserves⟩

/-- Opposite native pairings remain opposite under an additive functor. -/
theorem nativeMapOpposite (F : DualityFunctor D E) (hF : F.functor.Additive)
    {A A' : D.Form} (h : A.IsOpposite A') :
    (F.mapForm A).IsOpposite (F.mapForm A') := by
  letI := hF
  obtain ⟨e, he⟩ := h
  refine ⟨F.functor.mapIso e, ?_⟩
  change F.functor.map e.hom ≫
      (F.functor.map A'.pairing.hom ≫ (F.compare A'.obj).hom) ≫
        E.map (F.functor.map e.hom) =
      -(F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom)
  calc
    _ = F.functor.map e.hom ≫ F.functor.map A'.pairing.hom ≫
        F.functor.map (D.map e.hom) ≫ (F.compare A.obj).hom := by
      rw [Category.assoc, ← F.naturality e.hom]
    _ = F.functor.map (e.hom ≫ A'.pairing.hom ≫ D.map e.hom) ≫
        (F.compare A.obj).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := by rw [he, F.functor.map_neg, Preadditive.neg_comp]

/-- Full faithful functors reflect isometries of their image forms. -/
def nativeReflectIsometry (F : DualityFunctor D E)
    [F.functor.Full] [F.functor.Faithful] {A A' : D.Form}
    (e : (F.mapForm A).Isometry (F.mapForm A')) : A.Isometry A' := by
  let d := F.functor.preimageIso e.iso
  have hd : F.functor.map d.hom = e.iso.hom := F.functor.map_preimage _
  refine { iso := d, preserves := ?_ }
  apply F.functor.map_injective
  apply (cancel_mono (F.compare A.obj).hom).mp
  calc
    _ = F.functor.map d.hom ≫
        (F.functor.map A'.pairing.hom ≫ (F.compare A'.obj).hom) ≫
          E.map (F.functor.map d.hom) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [F.naturality d.hom]
    _ = F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom := by
      rw [hd]
      exact e.preserves

/-- Full faithful additive functors reflect the actual orthogonal relation. -/
theorem nativeReflectOrthogonal (F : DualityFunctor D E) (hF : F.functor.Additive)
    [F.functor.Full] [F.functor.Faithful] {A A' Z : D.Form}
    (h : (F.mapForm A).IsOrthogonalSum (F.mapForm A') (F.mapForm Z)) :
    A.IsOrthogonalSum A' Z := by
  letI : (categoricalFunctor F).functor.Additive := hF
  obtain ⟨e, he⟩ := h
  let S := nativeForm ((categoricalForm A).orthogonalSum (categoricalForm A'))
  let e' : (categoricalForm (F.mapForm Z)).Isometry
      ((categoricalForm (F.mapForm A)).orthogonalSum (categoricalForm (F.mapForm A'))) :=
    { iso := e, preserves := he }
  let t := (categoricalFunctor F).mapOrthogonalIsometry (categoricalForm A) (categoricalForm A')
  let k := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ e'
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ t)
  let e'' : (F.mapForm Z).Isometry (F.mapForm S) :=
    { iso := k.iso, preserves := k.preserves }
  let g := nativeReflectIsometry F e''
  exact ⟨g.iso, g.preserves⟩

/-- The opposite-pairing relation is likewise reflected integrally. -/
theorem nativeReflectOpposite (F : DualityFunctor D E) (hF : F.functor.Additive)
    [F.functor.Full] [F.functor.Faithful] {A A' : D.Form}
    (h : (F.mapForm A).IsOpposite (F.mapForm A')) : A.IsOpposite A' := by
  letI : (categoricalFunctor F).functor.Additive := hF
  obtain ⟨e, he⟩ := h
  let N := nativeForm (categoricalForm A).neg
  let e' : (categoricalForm (F.mapForm A)).neg.Isometry (categoricalForm (F.mapForm A')) :=
    { iso := e, preserves := he }
  let t := (categoricalFunctor F).mapNegativeIsometry (categoricalForm A)
  let k := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ t e'
  let e'' : (F.mapForm N).Isometry (F.mapForm A') :=
    { iso := k.iso, preserves := k.preserves }
  let g := nativeReflectIsometry F e''
  exact ⟨g.iso, g.preserves⟩

/-- The actual native Witt map induced by an exact duality functor. -/
def nativeMapWittGroup (F : ExactDualityFunctor D E) : WittGroup D →+ WittGroup E :=
  QuotientAddGroup.lift (wittRelations D)
    (FreeAbelianGroup.lift (fun A : D.Form => wittClass E (F.toDualityFunctor.mapForm A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift
        (fun A : D.Form => wittClass E (F.toDualityFunctor.mapForm A)) r = 0
      cases hr with
      | isometry A B e =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero] using
            nativeWittClass_isometry E (nativeMapIsometry F.toDualityFunctor e)
      | orthogonal A B Z h =>
          simp only [map_sub, FreeAbelianGroup.lift_apply_of]
          rw [nativeWittClass_orthogonal E
            (nativeMapOrthogonal F.toDualityFunctor F.additive h)]
          abel
      | opposite A B h =>
          simpa only [map_add, FreeAbelianGroup.lift_apply_of] using
            nativeWittClass_opposite E (nativeMapOpposite F.toDualityFunctor F.additive h)
      | neutral A h =>
          obtain ⟨L⟩ := h
          simpa only [FreeAbelianGroup.lift_apply_of] using
            nativeWittClass_neutral E ⟨nativeMapLagrangian F A L⟩)

theorem nativeMapWittGroup_class (F : ExactDualityFunctor D E) (A : D.Form) :
    nativeMapWittGroup F (wittClass D A) =
      wittClass E (F.toDualityFunctor.mapForm A) := rfl

end Functor
end
end Submission.Lib.HS304SemialgebraicWitt
