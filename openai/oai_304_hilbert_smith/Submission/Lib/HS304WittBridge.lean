-- Adapted from: here:o004 (session x0605).
-- Library intake by o166/x0611 from x0605 commit 9496d52; proof source unchanged.
import Submission.Lib.HS304CategoricalForms.TriangularFunctor
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Submission.Lib.HS304SheafWitt.Forms
import Submission.Lib.HS304CategoricalForms.NeutralForms


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Shift-compatible duality comparisons give the full exact connecting square. -/

open Submission.Lib.HS304CategoricalForms
open Submission.Lib.HS304CategoricalForms.Duality
open Submission.Lib.HS304CategoricalForms.Duality.Form
open scoped Submission.Lib.HS304CategoricalForms.Duality
  Submission.Lib.HS304CategoricalForms.DualityFunctor

namespace Submission.Lib.HS304WittBridge.Witt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ]
  [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject B] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

namespace DualityFunctor

variable {D : Duality C} {E : Duality B} (F : DualityFunctor D E)
  [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [F.functor.CommShift ℤ]
  [NatTrans.CommShift F.comparison.hom ℤ]

/-- The standard functorial comparisons of mapped and opposite triangles
transport a shift-compatible duality comparison to whole triangles. -/
noncomputable def triangleComparisonOfCommShift (T : Triangle C) :
    F.functor.mapTriangle.obj (D.dualTriangle T) ≅
      E.dualTriangle (F.functor.mapTriangle.obj T) :=
  (Functor.mapTriangleCompIso D.functor F.functor).symm.app
      ((triangleOpEquivalence C).functor.obj (op T)) ≪≫
    (Functor.mapTriangleIso F.comparison).app
      ((triangleOpEquivalence C).functor.obj (op T)) ≪≫
    (Functor.mapTriangleCompIso F.functor.op E.functor).app
      ((triangleOpEquivalence C).functor.obj (op T)) ≪≫
    E.functor.mapTriangle.mapIso (F.functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T).symm

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] in
@[simp] theorem triangleComparisonOfCommShift_hom₁ (T : Triangle C) :
    (triangleComparisonOfCommShift F T).hom.hom₁ = (F.compare T.obj₃).hom := by
  change 𝟙 _ ≫ (F.compare T.obj₃).hom ≫ 𝟙 _ ≫ E.functor.map (𝟙 _) = _
  simp

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] in
@[simp] theorem triangleComparisonOfCommShift_hom₃ (T : Triangle C) :
    (triangleComparisonOfCommShift F T).hom.hom₃ = (F.compare T.obj₁).hom := by
  change 𝟙 _ ≫ (F.compare T.obj₁).hom ≫ 𝟙 _ ≫ E.functor.map (𝟙 _) = _
  simp

/-- For an exact underlying functor, the ordinary shift compatibility of
its actual duality comparison implies the precise exact-duality condition. -/
theorem exact_of_comparison_commShift [F.functor.IsTriangulated] : F.Exact where
  triangulated := inferInstance
  connecting T := by
    have h := (triangleComparisonOfCommShift F T).hom.comm₃
    rw [triangleComparisonOfCommShift_hom₁ F T,
      triangleComparisonOfCommShift_hom₃ F T] at h
    exact h

end DualityFunctor
end Submission.Lib.HS304WittBridge.Witt


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Bridge to the accepted sheaf/Witt carrier

The accepted package bundles additivity and shift data in its duality and
presents the Witt group in one quotient. The parent algebra first presents
the group of forms and then quotients by neutral triangles. These explicit
conversions identify the same forms and actual lagrangian triangles.
-/

open Submission.Lib.HS304CategoricalForms
open Submission.Lib.HS304CategoricalForms.Duality
open Submission.Lib.HS304CategoricalForms.Duality.Form
open scoped Submission.Lib.HS304CategoricalForms.Duality
  Submission.Lib.HS304CategoricalForms.DualityFunctor

namespace Submission.Lib.HS304WittBridge.Witt.SharedBridge

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Forget only the bundled additive/shift fields of the shared duality. -/
def parentDuality (D : Submission.Lib.HS304SheafWitt.Duality C) : Duality C where
  functor := D.functor
  bidual := D.bidual
  coherence := D.coherence

scoped instance parentDuality_additive (D : Submission.Lib.HS304SheafWitt.Duality C) :
    (parentDuality D).functor.Additive := D.additive

scoped instance parentDuality_commShift (D : Submission.Lib.HS304SheafWitt.Duality C) :
    (parentDuality D).functor.CommShift ℤ := D.commShift

variable (D : Submission.Lib.HS304SheafWitt.Duality C)

/-- Preserve the actual object, pairing and symmetry in the parent presentation. -/
def parentForm (A : D.Form) : (parentDuality D).Form where
  obj := A.obj
  pairing := A.pairing
  symmetric := A.symmetric

/-- The inverse conversion on actual forms. -/
def sharedForm (A : (parentDuality D).Form) : D.Form where
  obj := A.obj
  pairing := A.pairing
  symmetric := A.symmetric

@[simp] theorem parentForm_sharedForm (A : (parentDuality D).Form) :
    parentForm D (sharedForm D A) = A := by cases A; rfl

@[simp] theorem sharedForm_parentForm (A : D.Form) :
    sharedForm D (parentForm D A) = A := by cases A; rfl

def parentIsometry {A B : D.Form} (f : A.Isometry B) :
    (parentForm D A).Isometry (parentForm D B) where
  iso := f.iso
  preserves := f.preserves

def sharedIsometry {A B : (parentDuality D).Form} (f : A.Isometry B) :
    (sharedForm D A).Isometry (sharedForm D B) where
  iso := f.iso
  preserves := f.preserves

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The shared exactness predicate supplies the parent exact duality,
including its specified biduality connecting square. -/
theorem parentDuality_exact (hD : D.IsExact) : (parentDuality D).Exact where
  triangulated := by
    let := D.commShift
    refine ⟨fun T hT => ?_⟩
    let U := ((triangleOpEquivalence C).inverse.obj T).unop
    have hU : U ∈ distTriang C := unop_distinguished T hT
    have hDU := hD.1 U hU
    let e := D.functor.mapTriangle.mapIso ((triangleOpEquivalence C).counitIso.app T)
    exact Pretriangulated.isomorphic_distinguished _ hDU _ e.symm
  bidual T := hD.2 T

/-- Shared lagrangians retain the exact same connecting map and self-dual square. -/
def parentLagrangian {A : D.Form} (L : A.Lagrangian) : (parentForm D A).Lagrangian where
  obj := L.obj
  inclusion := L.inclusion
  connecting := L.connecting
  distinguished := L.distinguished
  selfdual := L.selfdual

def sharedLagrangian {A : (parentDuality D).Form} (L : A.Lagrangian) :
    (sharedForm D A).Lagrangian where
  obj := L.obj
  inclusion := L.inclusion
  connecting := L.connecting
  distinguished := L.distinguished
  selfdual := L.selfdual

theorem parent_neutral_iff (A : D.Form) : (parentForm D A).IsNeutral ↔ A.IsNeutral := by
  constructor
  · rintro ⟨L⟩
    exact ⟨sharedLagrangian D L⟩
  · rintro ⟨L⟩
    exact ⟨parentLagrangian D L⟩

section Groups

variable [HasBinaryBiproducts C]

/-- Each defining shared relation vanishes in its actual quotient. -/
theorem shared_relation_zero {z : FreeAbelianGroup D.Form}
    (hz : Submission.Lib.HS304SheafWitt.WittRelation D z) :
    QuotientAddGroup.mk' (Submission.Lib.HS304SheafWitt.wittRelations D) z = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hz)

theorem shared_class_isometry {A B : D.Form} (f : A.Isometry B) :
    Submission.Lib.HS304SheafWitt.wittClass D A =
      Submission.Lib.HS304SheafWitt.wittClass D B := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure
    (Submission.Lib.HS304SheafWitt.WittRelation.isometry A B f)

theorem shared_class_orthogonal {A B E : D.Form} (h : A.IsOrthogonalSum B E) :
    Submission.Lib.HS304SheafWitt.wittClass D E =
      Submission.Lib.HS304SheafWitt.wittClass D A +
        Submission.Lib.HS304SheafWitt.wittClass D B := by
  have hz := shared_relation_zero D
    (Submission.Lib.HS304SheafWitt.WittRelation.orthogonal A B E h)
  apply sub_eq_zero.mp
  simpa only [_root_.map_sub, _root_.map_add, sub_sub, Submission.Lib.HS304SheafWitt.wittClass] using hz

theorem shared_class_opposite {A B : D.Form} (h : A.IsOpposite B) :
    Submission.Lib.HS304SheafWitt.wittClass D A +
      Submission.Lib.HS304SheafWitt.wittClass D B = 0 := by
  have hz := shared_relation_zero D
    (Submission.Lib.HS304SheafWitt.WittRelation.opposite A B h)
  simpa only [_root_.map_add, Submission.Lib.HS304SheafWitt.wittClass] using hz

theorem shared_class_neutral {A : D.Form} (h : A.IsNeutral) :
    Submission.Lib.HS304SheafWitt.wittClass D A = 0 :=
  shared_relation_zero D (Submission.Lib.HS304SheafWitt.WittRelation.neutral A h)

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The parent orthogonal-sum constructor satisfies the shared block-pairing relation. -/
theorem sharedForm_isOrthogonal (A B : (parentDuality D).Form) :
    (sharedForm D A).IsOrthogonalSum (sharedForm D B) (sharedForm D (A.orthogonalSum B)) := by
  refine ⟨Iso.refl _, ?_⟩
  change 𝟙 _ ≫ _ ≫ D.map (𝟙 _) = _
  rw [D.map_id, Category.id_comp]
  exact (Category.comp_id _).trans rfl

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] in
/-- Opposite forms in the parent construction satisfy the shared relation. -/
theorem sharedForm_isOpposite (A : (parentDuality D).Form) :
    (sharedForm D A).IsOpposite (sharedForm D A.neg) := by
  refine ⟨Iso.refl _, ?_⟩
  change 𝟙 _ ≫ (-A.pairing.hom) ≫ D.map (𝟙 _) = -A.pairing.hom
  rw [D.map_id, Category.id_comp]
  exact Category.comp_id _

variable [(parentDuality D).Exact]

/-- The two-stage parent quotient maps to the accepted simultaneous presentation. -/
noncomputable def toShared : WittGroup (parentDuality D) →+
    Submission.Lib.HS304SheafWitt.WittGroup D :=
  liftWittClasses (parentDuality D)
    (fun A => Submission.Lib.HS304SheafWitt.wittClass D (sharedForm D A))
    (fun f => shared_class_isometry D (sharedIsometry D f))
    (fun A B => shared_class_orthogonal D (sharedForm_isOrthogonal D A B))
    (fun A hA => by
      obtain ⟨L⟩ := hA
      exact shared_class_neutral D ⟨sharedLagrangian D L⟩)

omit [(parentDuality D).Exact] in
@[simp] theorem toShared_wittClass (A : (parentDuality D).Form) :
    toShared D (wittClass (parentDuality D) A) =
      Submission.Lib.HS304SheafWitt.wittClass D (sharedForm D A) := by
  rfl

/-- Every shared relation maps to zero in the parent quotient. -/
noncomputable def toParent : Submission.Lib.HS304SheafWitt.WittGroup D →+
    WittGroup (parentDuality D) :=
  QuotientAddGroup.lift (Submission.Lib.HS304SheafWitt.wittRelations D)
    (FreeAbelianGroup.lift (fun A => wittClass (parentDuality D) (parentForm D A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro z hz
      change FreeAbelianGroup.lift
        (fun A => wittClass (parentDuality D) (parentForm D A)) z = 0
      cases hz with
      | isometry A B f =>
        simp only [_root_.map_sub, FreeAbelianGroup.lift_apply_of,
          wittClass_isometry (parentDuality D) (parentIsometry D f), sub_self]
      | orthogonal A B E h =>
        obtain ⟨e, he⟩ := h
        let f : (parentForm D E).Isometry ((parentForm D A).orthogonalSum (parentForm D B)) :=
          { iso := e, preserves := he }
        have hc := (wittClass_isometry (parentDuality D) f).trans
          (wittClass_orthogonal (parentDuality D) (parentForm D A) (parentForm D B))
        simp only [_root_.map_sub, FreeAbelianGroup.lift_apply_of, hc]
        abel
      | opposite A B h =>
        obtain ⟨e, he⟩ := h
        let f : (parentForm D A).neg.Isometry (parentForm D B) :=
          { iso := e, preserves := he }
        have hc := (wittClass_isometry (parentDuality D) f).symm.trans
          (wittClass_negative (parentDuality D) (parentForm D A))
        simp only [_root_.map_add, FreeAbelianGroup.lift_apply_of, hc, add_neg_cancel]
      | neutral A h =>
        obtain ⟨L⟩ := h
        simpa only [FreeAbelianGroup.lift_apply_of] using
          wittClass_neutral (parentDuality D) (parentForm D A) ⟨parentLagrangian D L⟩)

@[simp] theorem toParent_wittClass (A : D.Form) :
    toParent D (Submission.Lib.HS304SheafWitt.wittClass D A) =
      wittClass (parentDuality D) (parentForm D A) :=
  FreeAbelianGroup.lift_apply_of _ A

omit [(parentDuality D).Exact] in
/-- Shared Witt homomorphisms are determined by actual form classes. -/
theorem shared_hom_ext {G : Type*} [AddCommGroup G]
    (f g : Submission.Lib.HS304SheafWitt.WittGroup D →+ G)
    (h : ∀ A : D.Form,
      f (Submission.Lib.HS304SheafWitt.wittClass D A) =
        g (Submission.Lib.HS304SheafWitt.wittClass D A)) : f = g := by
  let q := QuotientAddGroup.mk' (Submission.Lib.HS304SheafWitt.wittRelations D)
  have hfree : f.comp q = g.comp q := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective
    (Submission.Lib.HS304SheafWitt.wittRelations D) x
  exact DFunLike.congr_fun hfree z

/-- The two actual integral Witt presentations are canonically isomorphic. -/
noncomputable def wittEquivOfParentExact : WittGroup (parentDuality D) ≃+
    Submission.Lib.HS304SheafWitt.WittGroup D where
  toFun := toShared D
  invFun := toParent D
  left_inv x := by
    have h : (toParent D).comp (toShared D) = AddMonoidHom.id _ := by
      apply wittGroup_hom_ext (parentDuality D)
      intro A
      simp only [AddMonoidHom.comp_apply, toShared_wittClass, toParent_wittClass,
        parentForm_sharedForm, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : (toShared D).comp (toParent D) = AddMonoidHom.id _ := by
      apply shared_hom_ext D
      intro A
      simp only [AddMonoidHom.comp_apply, toShared_wittClass, toParent_wittClass,
        sharedForm_parentForm, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  map_add' := (toShared D).map_add

@[simp] theorem wittEquivOfParentExact_wittClass (A : (parentDuality D).Form) :
    wittEquivOfParentExact D (wittClass (parentDuality D) A) =
      Submission.Lib.HS304SheafWitt.wittClass D (sharedForm D A) := toShared_wittClass D A

end Groups

variable [HasBinaryBiproducts C]

/-- Exactness on the accepted carrier identifies its Witt group with the
categorical presentation, without changing any actual form. -/
noncomputable def wittEquiv (hD : D.IsExact) : WittGroup (parentDuality D) ≃+
    Submission.Lib.HS304SheafWitt.WittGroup D := by
  letI := parentDuality_exact D hD
  exact wittEquivOfParentExact D

@[simp] theorem wittEquiv_wittClass (hD : D.IsExact) (A : (parentDuality D).Form) :
    wittEquiv D hD (wittClass (parentDuality D) A) =
      Submission.Lib.HS304SheafWitt.wittClass D (sharedForm D A) := by
  let := parentDuality_exact D hD
  exact wittEquivOfParentExact_wittClass D A

end Triangulated
end Submission.Lib.HS304WittBridge.Witt.SharedBridge


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Actual duality-preserving functors act on the accepted Witt presentation. -/

open Submission.Lib.HS304CategoricalForms
open scoped Submission.Lib.HS304CategoricalForms.Duality
  Submission.Lib.HS304CategoricalForms.DualityFunctor

namespace Submission.Lib.HS304WittBridge.Witt.SharedBridge

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {D : Submission.Lib.HS304SheafWitt.Duality C}
  {E : Submission.Lib.HS304SheafWitt.Duality B}

/-- Forgetting bundled structure preserves the specified functor and comparison. -/
def parentFunctor (F : Submission.Lib.HS304SheafWitt.DualityFunctor D E) :
    DualityFunctor (parentDuality D) (parentDuality E) where
  functor := F.functor
  comparison := F.comparison
  coherent := F.coherent

scoped instance parentFunctor_commShift
    (F : Submission.Lib.HS304SheafWitt.DualityFunctor D E) [F.functor.CommShift ℤ] :
    (parentFunctor F).functor.CommShift ℤ :=
  inferInstanceAs (F.functor.CommShift ℤ)

scoped instance parentFunctor_additive
    (F : Submission.Lib.HS304SheafWitt.DualityFunctor D E) [F.functor.Additive] :
    (parentFunctor F).functor.Additive := inferInstanceAs F.functor.Additive

@[simp] theorem parentFunctor_mapForm
    (F : Submission.Lib.HS304SheafWitt.DualityFunctor D E) (A : D.Form) :
    (parentFunctor F).mapForm (parentForm D A) = parentForm E (F.mapForm A) := rfl

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- The shared shift-compatible comparison implies the whole connecting square. -/
theorem parentFunctor_exact (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D E) :
    let := F.commShift
    (parentFunctor F.toDualityFunctor).Exact := by
  let := D.commShift
  let := E.commShift
  let := F.commShift
  let : (parentFunctor F.toDualityFunctor).functor.IsTriangulated := ⟨F.distinguished⟩
  let : NatTrans.CommShift (parentFunctor F.toDualityFunctor).comparison.hom ℤ :=
    F.comparisonShift
  exact DualityFunctor.exact_of_comparison_commShift (parentFunctor F.toDualityFunctor)

variable [HasBinaryBiproducts C] [HasBinaryBiproducts B]

/-- The actual pushforward on the simultaneous sheaf/Witt quotient. -/
noncomputable def mapSharedWittGroup (hD : D.IsExact) (hE : E.IsExact)
    (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D E) :
    Submission.Lib.HS304SheafWitt.WittGroup D →+
      Submission.Lib.HS304SheafWitt.WittGroup E := by
  letI := parentDuality_exact D hD
  letI := parentDuality_exact E hE
  letI := F.commShift
  letI := F.additive
  letI := parentFunctor_exact F
  exact (toShared E).comp ((parentFunctor F.toDualityFunctor).mapWittGroup.comp (toParent D))

@[simp] theorem mapSharedWittGroup_wittClass (hD : D.IsExact) (hE : E.IsExact)
    (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D E) (A : D.Form) :
    mapSharedWittGroup hD hE F (Submission.Lib.HS304SheafWitt.wittClass D A) =
      Submission.Lib.HS304SheafWitt.wittClass E (F.toDualityFunctor.mapForm A) := by
  let := parentDuality_exact D hD
  let := parentDuality_exact E hE
  let := F.commShift
  let := F.additive
  let := parentFunctor_exact F
  simp only [mapSharedWittGroup, AddMonoidHom.comp_apply, toParent_wittClass,
    DualityFunctor.mapWittGroup_wittClass, parentFunctor_mapForm, toShared_wittClass,
    sharedForm_parentForm]

/-- A map characterized by actual form pushforwards is the induced quotient map. -/
theorem mapSharedWittGroup_unique (hD : D.IsExact) (hE : E.IsExact)
    (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D E)
    (f : Submission.Lib.HS304SheafWitt.WittGroup D →+
      Submission.Lib.HS304SheafWitt.WittGroup E)
    (hf : ∀ A : D.Form, f (Submission.Lib.HS304SheafWitt.wittClass D A) =
      Submission.Lib.HS304SheafWitt.wittClass E (F.toDualityFunctor.mapForm A)) :
    f = mapSharedWittGroup hD hE F := by
  apply shared_hom_ext D
  intro A
  rw [hf A, mapSharedWittGroup_wittClass]

/-- Changing the proper functor by a coherent comparison leaves its actual map unchanged. -/
theorem mapSharedWittGroup_eq_of_compatibleIso (hD : D.IsExact) (hE : E.IsExact)
    (F G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D E)
    (e : Submission.Lib.HS304SheafWitt.DualityFunctor.CompatibleIso
      F.toDualityFunctor G.toDualityFunctor) :
    mapSharedWittGroup hD hE F = mapSharedWittGroup hD hE G := by
  apply shared_hom_ext D
  intro A
  rw [mapSharedWittGroup_wittClass, mapSharedWittGroup_wittClass]
  exact shared_class_isometry E (sharedIsometry E
    ((parentFunctor F.toDualityFunctor).isometryOfNatIso
      (parentFunctor G.toDualityFunctor) e.iso e.coherent (parentForm D A)))

/-- A coherent comparison with the identity induces the identity on actual classes. -/
theorem mapSharedWittGroup_identity (hD : D.IsExact)
    (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D D)
    (e : Submission.Lib.HS304SheafWitt.DualityFunctor.IdentityComparison
      F.toDualityFunctor) :
    mapSharedWittGroup hD hD F = AddMonoidHom.id _ := by
  apply shared_hom_ext D
  intro A
  rw [mapSharedWittGroup_wittClass, AddMonoidHom.id_apply]
  let f := (parentFunctor F.toDualityFunctor).isometryOfNatIso
    (DualityFunctor.identity (parentDuality D)) e.iso (fun X => by
      change (e.iso.app (D.obj X)).hom ≫ 𝟙 _ ≫ D.map (e.iso.app X).hom =
        (F.toDualityFunctor.compare X).hom
      rw [Category.id_comp]
      exact e.coherent X) (parentForm D A)
  exact (shared_class_isometry D (sharedIsometry D f)).trans
    (shared_class_isometry D (sharedIsometry D
      (DualityFunctor.identityFormIsometry (parentDuality D) (parentForm D A))))

section Composition

universe v₃ u₃

variable {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃] [HasShift C₃ ℤ]
  [HasZeroObject C₃] [∀ n : ℤ, (shiftFunctor C₃ n).Additive] [Pretriangulated C₃]
  [HasBinaryBiproducts C₃] {H : Submission.Lib.HS304SheafWitt.Duality C₃}

/-- The chosen coherent proper-image comparison gives composition on the quotient. -/
theorem mapSharedWittGroup_composition (hD : D.IsExact) (hE : E.IsExact) (hH : H.IsExact)
    (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D E)
    (G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor E H)
    (K : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D H)
    (e : Submission.Lib.HS304SheafWitt.DualityFunctor.CompositionComparison
      F.toDualityFunctor G.toDualityFunctor K.toDualityFunctor) :
    mapSharedWittGroup hD hH K =
      (mapSharedWittGroup hE hH G).comp (mapSharedWittGroup hD hE F) := by
  apply shared_hom_ext D
  intro A
  simp only [AddMonoidHom.comp_apply, mapSharedWittGroup_wittClass]
  let f := ((parentFunctor F.toDualityFunctor).comp
      (parentFunctor G.toDualityFunctor)).isometryOfNatIso
    (parentFunctor K.toDualityFunctor) e.iso e.coherent (parentForm D A)
  exact (shared_class_isometry H (sharedIsometry H f)).symm.trans
    (shared_class_isometry H (sharedIsometry H
      ((parentFunctor F.toDualityFunctor).compositionFormIsometry
        (parentFunctor G.toDualityFunctor) (parentForm D A))))

end Composition

end Submission.Lib.HS304WittBridge.Witt.SharedBridge
