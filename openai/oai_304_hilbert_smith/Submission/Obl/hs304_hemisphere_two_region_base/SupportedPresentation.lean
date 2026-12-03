-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/SupportedPresentation.lean; only the namespace is renamed.
import Submission.Lib.HS304SupportedWittStages
import Submission.Obl.hs304_hemisphere_two_region_base.Native
import Submission.Obl.hs304_hemisphere_two_region_base.SupportedCover
import Submission.Obl.hs304_hemisphere_two_region_base.ReducedTransport
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

/-! The actual native restricted Witt group and the fixed supported
form/lagrangian presentation, including the original augmentation kernels. -/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SupportedWittStages
open Submission.Obl.hs304_open_core_image_duality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  (D : Duality C) (P : ObjectProperty C) [P.IsTriangulated]
  (hP : ∀ X, P X → P (D.obj X))

private abbrev presentationInclusion := SupportDuality.restrictedExactInclusion D P hP

local instance presentationInclusionFull : (presentationInclusion D P hP).functor.Full :=
  inferInstanceAs P.ι.Full
local instance presentationInclusionFaithful : (presentationInclusion D P hP).functor.Faithful :=
  inferInstanceAs P.ι.Faithful

/-- A native restricted form, on the unchanged ambient pairing. -/
def supportedAmbientForm (A : (SupportDuality.restrictedDuality D P hP).Form) : FormIn D P :=
  ⟨(presentationInclusion D P hP).mapForm A, A.obj.property⟩

/-- The supported presentation retains all native defining relations, and
retains the support condition on the actual mapped lagrangian. -/
def nativeToSupported : WittGroup (SupportDuality.restrictedDuality D P hP) →+ WittIn D P :=
  QuotientAddGroup.lift (wittRelations _) (FreeAbelianGroup.lift (fun A =>
    classIn D P (supportedAmbientForm D P hP A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift (fun A => classIn D P (supportedAmbientForm D P hP A)) r = 0
      cases hr with
      | isometry A B e =>
        simpa only [map_sub, FreeAbelianGroup.lift_apply_of, classIn] using
          relationIn_zero D P _ (RelationIn.isometry (supportedAmbientForm D P hP A)
            (supportedAmbientForm D P hP B) (nativeMapIsometry _ e))
      | orthogonal A B E h =>
        simpa only [map_sub, FreeAbelianGroup.lift_apply_of, classIn] using
          relationIn_zero D P _ (RelationIn.orthogonal (supportedAmbientForm D P hP A)
            (supportedAmbientForm D P hP B) (supportedAmbientForm D P hP E)
            (nativeMapOrthogonal _ (presentationInclusion D P hP).additive h))
      | opposite A B h =>
        simpa only [map_add, FreeAbelianGroup.lift_apply_of, classIn] using
          relationIn_zero D P _ (RelationIn.opposite (supportedAmbientForm D P hP A)
            (supportedAmbientForm D P hP B)
            (nativeMapOpposite _ (presentationInclusion D P hP).additive h))
      | neutral A h =>
        obtain ⟨L⟩ := h
        simpa only [FreeAbelianGroup.lift_apply_of, classIn] using
          relationIn_zero D P _ (RelationIn.neutral (supportedAmbientForm D P hP A)
            (nativeMapLagrangian (presentationInclusion D P hP) A L) L.obj.property))

theorem nativeToSupported_class (A : (SupportDuality.restrictedDuality D P hP).Form) :
    nativeToSupported D P hP (wittClass _ A) = classIn D P (supportedAmbientForm D P hP A) := rfl

private theorem supported_mem_image (A : FormIn D P) :
    (presentationInclusion D P hP).functor.essImage A.val.obj :=
  ⟨⟨A.val.obj, A.property⟩, ⟨Iso.refl _⟩⟩

private def supportedPreimageClass (A : FormIn D P) :
    WittGroup (SupportDuality.restrictedDuality D P hP) :=
  preimageClass (presentationInclusion D P hP).toDualityFunctor A.val (supported_mem_image D P hP A)

/-- Reflect the four supported relations through the actual fully faithful
exact inclusion. Supported lagrangians have displayed source objects. -/
def supportedToNative : WittIn D P →+ WittGroup (SupportDuality.restrictedDuality D P hP) :=
  QuotientAddGroup.lift (relationsIn D P) (FreeAbelianGroup.lift (supportedPreimageClass D P hP)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro r hr
    change FreeAbelianGroup.lift (supportedPreimageClass D P hP) r = 0
    let I := presentationInclusion D P hP
    letI := I.additive
    cases hr with
    | isometry A B e =>
      simpa only [map_sub, FreeAbelianGroup.lift_apply_of, supportedPreimageClass, sub_eq_zero] using
        preimageClass_isometry I.toDualityFunctor _ _ e
    | orthogonal A B E h =>
      obtain ⟨e, he⟩ := h
      have him : I.functor.essImage (Form.orthSum A.val B.val).obj :=
        Functor.essImage.ofIso e (supported_mem_image D P hP E)
      have hsum := (preimageClass_isometry I.toDualityFunctor
        (supported_mem_image D P hP E) him (Form.isometryOfIsOrthogonalSum e he)).trans
          (preimageClass_orthSum I.toDualityFunctor
            (supported_mem_image D P hP A) (supported_mem_image D P hP B) him)
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, supportedPreimageClass]
      rw [hsum]
      abel
    | opposite A B h =>
      obtain ⟨e, he⟩ := h
      have hneg : I.functor.essImage (Form.neg A.val).obj := supported_mem_image D P hP A
      have hb := (preimageClass_isometry I.toDualityFunctor
        (supported_mem_image D P hP B) hneg (Form.Isometry.symm (Form.isometryNegOfIsOpposite e he))).trans
          (preimageClass_neg I.toDualityFunctor (supported_mem_image D P hP A) hneg)
      simp only [map_add, FreeAbelianGroup.lift_apply_of, supportedPreimageClass]
      rw [hb, add_neg_cancel]
    | neutral A L hL =>
      simpa only [FreeAbelianGroup.lift_apply_of, supportedPreimageClass] using
        preimageClass_lagrangian I (supported_mem_image D P hP A) L
          (show I.functor.essImage L.obj from ⟨⟨L.obj, hL⟩, ⟨Iso.refl _⟩⟩))

theorem supportedToNative_class (A : FormIn D P) :
    supportedToNative D P hP (classIn D P A) = supportedPreimageClass D P hP A := rfl

/-- The displayed supported classes generate their literal quotient. -/
theorem supported_hom_ext {G : Type*} [AddCommGroup G] (f g : WittIn D P →+ G)
    (h : ∀ A : FormIn D P, f (classIn D P A) = g (classIn D P A)) : f = g := by
  have hf : f.comp (QuotientAddGroup.mk' (relationsIn D P)) =
      g.comp (QuotientAddGroup.mk' (relationsIn D P)) := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (relationsIn D P) x
  exact DFunLike.congr_fun hf a

private theorem nativeSupported_left_inverse :
    (supportedToNative D P hP).comp (nativeToSupported D P hP) = AddMonoidHom.id _ := by
  let I := presentationInclusion D P hP
  apply nativeWitt_hom_ext
  intro A
  rw [AddMonoidHom.comp_apply, nativeToSupported_class, supportedToNative_class]
  exact preimageClass_mapForm I.toDualityFunctor A _

private theorem nativeSupported_right_inverse :
    (nativeToSupported D P hP).comp (supportedToNative D P hP) = AddMonoidHom.id _ := by
  let I := presentationInclusion D P hP
  apply supported_hom_ext D P
  intro A
  rw [AddMonoidHom.comp_apply, supportedToNative_class]
  change nativeToSupported D P hP (wittClass _
    (preimageForm I.toDualityFunctor A.val (supported_mem_image D P hP A))) = classIn D P A
  rw [nativeToSupported_class]
  let e := preimageFormIsometry I.toDualityFunctor A.val (supported_mem_image D P hP A)
  apply sub_eq_zero.mp
  simpa only [map_sub, classIn] using relationIn_zero D P _
    (RelationIn.isometry (supportedAmbientForm D P hP
      (preimageForm I.toDualityFunctor A.val (supported_mem_image D P hP A))) A e)

/-- The explicit supported-generator presentation and the native Witt group
of the actual restricted duality are integrally equivalent. -/
def nativePresentationEquiv :
    WittGroup (SupportDuality.restrictedDuality D P hP) ≃+ WittIn D P where
  toFun := nativeToSupported D P hP
  map_add' := (nativeToSupported D P hP).map_add
  invFun := supportedToNative D P hP
  left_inv x := DFunLike.congr_fun (nativeSupported_left_inverse D P hP) x
  right_inv x := DFunLike.congr_fun (nativeSupported_right_inverse D P hP) x

/-- Forgetting the supported presentation recovers the prescribed native
inclusion map on every form class. -/
theorem nativePresentationEquiv_forget :
    (forgetWitt D P).comp (nativePresentationEquiv D P hP).toAddMonoidHom =
      nativeMapWittGroup (presentationInclusion D P hP) := by
  apply nativeWitt_hom_ext
  intro A
  rfl

/-- Any augmentation out of the ambient group commutes with the integral
supported presentation equivalence. -/
theorem nativePresentationEquiv_augmentation {G : Type*} [AddCommGroup G]
    (q : WittGroup D →+ G) :
    (q.comp (forgetWitt D P)).comp (nativePresentationEquiv D P hP).toAddMonoidHom =
      q.comp (nativeMapWittGroup (presentationInclusion D P hP)) := by
  rw [AddMonoidHom.comp_assoc, nativePresentationEquiv_forget]

/-- Naturality of the supported presentation under an exact inclusion
which retains the original ambient pairing comparison. -/
theorem nativeToSupported_naturality (Q : ObjectProperty C) [Q.IsTriangulated]
    (hQ : ∀ X, Q X → Q (D.obj X)) (hPQ : P ≤ Q)
    (F : ExactDualityFunctor (SupportDuality.restrictedDuality D P hP)
      (SupportDuality.restrictedDuality D Q hQ))
    (e : DualityFunctor.CompositionComparison F.toDualityFunctor
      (SupportDuality.restrictedExactInclusion D Q hQ).toDualityFunctor
      (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor) :
    (includeWitt D hPQ).comp (nativeToSupported D P hP) =
      (nativeToSupported D Q hQ).comp (nativeMapWittGroup F) := by
  apply nativeWitt_hom_ext
  intro A
  let Ip := SupportDuality.restrictedExactInclusion D P hP
  let Iq := SupportDuality.restrictedExactInclusion D Q hQ
  let b := (categoricalFunctor F.toDualityFunctor).compositionFormIsometry
    (categoricalFunctor Iq.toDualityFunctor) (categoricalForm A)
  let c := ((categoricalFunctor F.toDualityFunctor).comp
    (categoricalFunctor Iq.toDualityFunctor)).isometryOfNatIso
      (categoricalFunctor Ip.toDualityFunctor) e.iso e.coherent (categoricalForm A)
  let k := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ b) c
  let eA : (Iq.mapForm (F.mapForm A)).Isometry (Ip.mapForm A) := ⟨k.iso, k.preserves⟩
  change classIn D Q (includeForm D hPQ (supportedAmbientForm D P hP A)) =
    classIn D Q (supportedAmbientForm D Q hQ (F.mapForm A))
  symm
  apply sub_eq_zero.mp
  simpa only [map_sub, classIn] using relationIn_zero D Q _ (RelationIn.isometry
    (supportedAmbientForm D Q hQ (F.mapForm A))
    (includeForm D hPQ (supportedAmbientForm D P hP A)) eA)

end

noncomputable section

open Submission.Lib.HS304SphereWittInputs Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304CharacterLattice

local instance presentationTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- The native supported sphere group is the frozen supported presentation,
with unchanged actual ambient forms. -/
def supportedNativePresentationEquiv (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    nativeWitt T hT s W m ≃+
      WittIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
        (nativeProperty (2 * j + 3) s W) :=
  nativePresentationEquiv _ _ (nativeProp_dual T hT s W m)

/-- The native comparison has precisely the two frozen supported presentations,
and retains the actual semialgebraic-to-continuous inclusion map. -/
def supportedNativeComparisonEquiv (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    ComparisonEquiv (supportedNativeComparison T hT W m)
      (supportedComparison T (2 * j + 3) m W) where
  sourceEquiv := supportedNativePresentationEquiv T hT true W m
  targetEquiv := supportedNativePresentationEquiv T hT false W m
  comm x := by
    let hp := nativeProp_mono (sphereObjects_true_le_false (2 * j + 3)) (Set.Subset.refl W)
    let F := supportedNativeFunctor T hT W m
    let Ip := nativeInclusion T hT true W m
    let Iq := nativeInclusion T hT false W m
    let c := reflectDualityFunctorComparison Iq.toDualityFunctor
      (nativeProp (2 * j + 3) false W).fullyFaithfulι
      ((nativeProp (2 * j + 3) false W).lift (nativeProp (2 * j + 3) true W).ι
        (fun A => hp _ A.property)) Ip.toDualityFunctor
      ((nativeProp (2 * j + 3) false W).liftCompιIso _ _)
    let e : DualityFunctor.CompositionComparison F.toDualityFunctor Iq.toDualityFunctor
        Ip.toDualityFunctor := ⟨c.iso, c.coherent⟩
    exact DFunLike.congr_fun (nativeToSupported_naturality _ _ (nativeProp_dual T hT true W m)
      _ (nativeProp_dual T hT false W m) hp F e) x

/-- The actual specified degree push to the point is used as augmentation
on the native supported groups. -/
def supportedNativeAugmentation (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    (supportedNativeComparison T hT W m).target →+ WittGroup (degreeDuality T m TestSpace.point) :=
  (nativeMapWittGroup (degreePush T m
    (ContinuousMap.const (TestSpace.sphere (2 * j + 3)).top
      (⟨0, rfl⟩ : TestSpace.point.top)))).comp
        (nativeMapWittGroup (nativeInclusion T hT false W m))

/-- The native reduced comparison keeps both original point augmentations. -/
def supportedNativeReducedComparison (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    Comparison.{1} :=
  reducedComparison (supportedNativeComparison T hT W m) (supportedNativeAugmentation T hT W m)

end
end Submission.Obl.hs304_hemisphere_two_region_base
