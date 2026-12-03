-- Adapted from: here:o211
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.CategoricalOrthogonality
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.ObjectProperty.Retract

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true

/-!
Exact localization kernels, target triangle lifting, and single-form
representatives for the native integral Witt presentation. No Witt
localization exactness or symmetric surgery theorem is asserted here.
-/

namespace Submission.Lib.HS304WittKernel

open CategoryTheory

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C]

/-- Enlarging the inverted class preserves a strict universal property whenever
its functor already inverts the enlarged class. -/
def enlargedStrictUniversalProperty {L : A ⥤ B} {W V : MorphismProperty A}
    (h : Localization.StrictUniversalPropertyFixedTarget L W C)
    (hWV : W ≤ V) (hV : V.IsInvertedBy L) :
    Localization.StrictUniversalPropertyFixedTarget L V C where
  inverts := hV
  lift F hF := h.lift F (fun _ _ f hf => hF f (hWV f hf))
  fac F _hF := h.fac F _
  uniq := h.uniq

/-- A categorical localization can be enlarged by morphisms it already inverts. -/
theorem isLocalization_of_enlarge (L : A ⥤ B) (W V : MorphismProperty A)
    [L.IsLocalization W] (hWV : W ≤ V) (hV : V.IsInvertedBy L) :
    L.IsLocalization V := by
  let e := Localization.equivalenceFromModel L W
  have hVQ : V.IsInvertedBy W.Q := by
    rw [← MorphismProperty.IsInvertedBy.iff_of_iso V
      (Localization.compEquivalenceFromModelInverseIso L W)]
    exact MorphismProperty.IsInvertedBy.of_comp V L hV e.inverse
  letI : W.Q.IsLocalization V :=
    Functor.IsLocalization.mk' _ _
      (enlargedStrictUniversalProperty
        (Localization.strictUniversalPropertyFixedTargetQ W W.Localization) hWV hVQ)
      (enlargedStrictUniversalProperty
        (Localization.strictUniversalPropertyFixedTargetQ W V.Localization) hWV hVQ)
  exact Functor.IsLocalization.of_equivalence_target W.Q V L e
    (Localization.qCompEquivalenceFromModelFunctorIso L W)

end Submission.Lib.HS304WittKernel

namespace Submission.Lib.HS304WittKernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open scoped ZeroObject

universe v₁ u₁ v₂ u₂

section Kernel

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasZeroObject A]
  [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (F : A ⥤ B) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

/-- The objects actually killed by an exact functor are closed under isomorphisms. -/
theorem kernel_isClosedUnderIsomorphisms : F.kernel.IsClosedUnderIsomorphisms where
  of_iso e h := IsZero.of_iso h (F.mapIso e.symm)

/-- The kernel of an additive exact functor is closed under retracts. -/
theorem kernel_isStableUnderRetracts : F.kernel.IsStableUnderRetracts where
  of_retract r h := by
    apply (IsZero.iff_id_eq_zero _).mpr
    calc
      𝟙 (F.obj _) = F.map r.i ≫ F.map r.r := by rw [← F.map_comp, r.retract, F.map_id]
      _ = 0 := by rw [h.eq_of_tgt (F.map r.i) 0, zero_comp]

/-- The actual kernel has the inherited triangulated structure. -/
theorem kernel_isTriangulated : F.kernel.IsTriangulated := by
  letI := kernel_isClosedUnderIsomorphisms F
  refine
    { toContainsZero := inferInstance
      toIsStableUnderShift := ?_
      toIsTriangulatedClosed₂ := .mk' ?_ }
  · exact ⟨fun n => ⟨fun X hX => IsZero.of_iso
      ((shiftFunctor B n).map_isZero hX) ((F.commShiftIso n).app X)⟩⟩
  · intro T hT h₁ h₃
    exact (F.mapTriangle.obj T).isZero₂_of_isZero₁₃ (F.map_distinguished T hT) h₁ h₃

/-- A morphism has killed cone exactly when its image is invertible. -/
theorem kernel_trW_iff {X Y : A} (f : X ⟶ Y) :
    F.kernel.trW f ↔ IsIso (F.map f) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  letI := kernel_isClosedUnderIsomorphisms F
  exact (F.kernel.trW_iff_of_distinguished (Triangle.mk f g h) hT).trans
    ((F.mapTriangle.obj (Triangle.mk f g h)).isZero₃_iff_isIso₁
      (F.map_distinguished _ hT))

/-- The kernel cone denominators are all inverted by the original exact functor. -/
theorem kernel_trW_isInvertedBy : F.kernel.trW.IsInvertedBy F :=
  fun _ _ f hf => (kernel_trW_iff F f).mp hf

/-- Any subcategory at whose cone morphisms `F` is a localization is killed by
`F`. This direction requires no saturation or support-detection theorem. -/
theorem le_kernel_of_isLocalization (P : ObjectProperty A) [F.IsLocalization P.trW] :
    P ≤ F.kernel := by
  intro X hX
  have hW : P.trW (0 : (0 : A) ⟶ X) :=
    ⟨X, 𝟙 X, 0, contractible_distinguished₁ X, hX⟩
  letI := Localization.inverts F P.trW (0 : (0 : A) ⟶ X) hW
  exact IsZero.of_iso (F.map_isZero (isZero_zero A))
    (asIso (F.map (0 : (0 : A) ⟶ X))).symm

/-- Replacing the stated localization subcategory by the actual kernel
preserves the categorical localization. -/
theorem isLocalization_kernel (P : ObjectProperty A) [F.IsLocalization P.trW] :
    F.IsLocalization F.kernel.trW :=
  isLocalization_of_enlarge F P.trW F.kernel.trW
    (ObjectProperty.trW_monotone (le_kernel_of_isLocalization F P))
    (kernel_trW_isInvertedBy F)

/-- The pretriangulation of the target of an exact localization from a
triangulated category is itself triangulated. -/
theorem target_isTriangulated [CategoryTheory.IsTriangulated A]
    (P : ObjectProperty A) [F.IsLocalization P.trW] :
    CategoryTheory.IsTriangulated B := by
  letI := kernel_isTriangulated F
  letI := isLocalization_kernel F P
  exact Triangulated.Localization.isTriangulated F F.kernel.trW

/-- Every distinguished target triangle is isomorphic to the image of an actual
source distinguished triangle, for the target's specified pretriangulation. -/
theorem target_distinguished_lifts [CategoryTheory.IsTriangulated A]
    (P : ObjectProperty A) [F.IsLocalization P.trW]
    (T : Triangle B) (hT : T ∈ distTriang B) :
    ∃ (S : Triangle A), Nonempty (T ≅ F.mapTriangle.obj S) ∧ S ∈ distTriang A := by
  letI := kernel_isTriangulated F
  letI := isLocalization_kernel F P
  letI := Localization.essSurj_mapArrow F F.kernel.trW
  obtain ⟨S, e, hS⟩ := (F.distTriang_iff T).mp hT
  exact ⟨S, ⟨e⟩, hS⟩

end Kernel

section Duality

open Submission.Lib.HS304SheafWitt

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasZeroObject A]
  [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {D : Duality A} {E : Duality B} (F : ExactDualityFunctor D E)

/-- The coherent comparison makes the exact kernel stable under duality. -/
theorem kernel_duality (X : A) (hX : F.functor.kernel X) :
    F.functor.kernel (D.obj X) := by
  letI := E.additive
  exact IsZero.of_iso (E.functor.map_isZero hX.op) (F.compare X)

/-- The exact kernel is invariant under the chosen involution. -/
theorem kernel_duality_iff (X : A) :
    F.functor.kernel (D.obj X) ↔ F.functor.kernel X := by
  constructor
  · intro hX
    exact IsZero.of_iso (kernel_duality F _ hX) (F.functor.mapIso (D.eta X))
  · exact kernel_duality F X

/-- The actual kernel denominators are stable under the duality on morphisms. -/
theorem kernel_trW_duality {X Y : A} (f : X ⟶ Y)
    (hf : F.functor.kernel.trW f) : F.functor.kernel.trW (D.map f) := by
  letI := F.additive
  letI := F.commShift
  letI : F.functor.IsTriangulated := ⟨F.distinguished⟩
  rw [kernel_trW_iff F.functor] at hf ⊢
  letI := hf
  have h : IsIso ((F.functor.op ⋙ E.functor).map f.op) := by
    dsimp
    infer_instance
  exact (NatIso.isIso_map_iff F.comparison f.op).mpr h

end Duality

end Submission.Lib.HS304WittKernel

namespace Submission.Lib.HS304WittKernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped ZeroObject

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] (D : Duality C)

local instance parentFormAdditive : (parentDuality D).functor.Additive := D.additive

/-- The zero object carries its unique nonsingular symmetric form. -/
noncomputable def zeroForm : D.Form where
  obj := 0
  pairing := (isZero_zero C).iso (by
    letI := D.additive
    exact D.functor.map_isZero (isZero_zero C).op)
  symmetric := (isZero_zero C).eq_of_src _ _

/-- Ordinary orthogonal sums, in the native form presentation. -/
noncomputable def sumForm (A B : D.Form) : D.Form :=
  sharedForm D ((parentForm D A).orthogonalSum (parentForm D B))

/-- Sign reversal, in the native form presentation. -/
def negativeForm (A : D.Form) : D.Form := sharedForm D (parentForm D A).neg

theorem zeroForm_class : wittClass D (zeroForm D) = 0 := by
  have h : (zeroForm D).IsOrthogonalSum (zeroForm D) (zeroForm D) :=
    ⟨isoBiprodZero (isZero_zero C), (isZero_zero C).eq_of_src _ _⟩
  have heq := shared_class_orthogonal D h
  exact add_left_cancel (heq.symm.trans (add_zero _).symm)

theorem sumForm_class (A B : D.Form) :
    wittClass D (sumForm D A B) = wittClass D A + wittClass D B :=
  shared_class_orthogonal D (sharedForm_isOrthogonal D (parentForm D A) (parentForm D B))

theorem negativeForm_class (A : D.Form) :
    wittClass D (negativeForm D A) = -wittClass D A := by
  have h := shared_class_opposite D (sharedForm_isOpposite D (parentForm D A))
  exact eq_neg_of_add_eq_zero_right h

/-- Every native integral Witt class is represented by one actual form. -/
theorem wittClass_surjective : Function.Surjective (wittClass D) := by
  intro x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations D) x
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨zeroForm D, (zeroForm_class D).trans (map_zero _).symm⟩
  | of A => exact ⟨A, rfl⟩
  | neg A _ =>
    exact ⟨negativeForm D A, (negativeForm_class D A).trans (map_neg _ _).symm⟩
  | add a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨sumForm D A B, ?_⟩
    rw [sumForm_class, hA, hB, map_add]

section Supported

variable {B : Type u'} [Category.{v'} B] [Preadditive B] (F : C ⥤ B) [F.Additive]

/-- Orthogonal sum keeps the actual killed-object condition. -/
theorem sumForm_killed (A A' : D.Form)
    (hA : IsZero (F.obj A.obj)) (hA' : IsZero (F.obj A'.obj)) :
    IsZero (F.obj (sumForm D A A').obj) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 (F.obj (A.obj ⊞ A'.obj)) = 0
  calc
    _ = F.map ((biprod.fst : A.obj ⊞ A'.obj ⟶ A.obj) ≫ biprod.inl +
        (biprod.snd : A.obj ⊞ A'.obj ⟶ A'.obj) ≫ biprod.inr) := by
      rw [biprod.total, F.map_id]
    _ = 0 := by
      rw [F.map_add, F.map_comp, F.map_comp,
        hA.eq_of_tgt (F.map biprod.fst) 0, hA'.eq_of_tgt (F.map biprod.snd) 0,
        zero_comp, zero_comp, add_zero]

/-- Classes of single forms on killed objects already form a subgroup. -/
def killedFormClasses : AddSubgroup (WittGroup D) where
  carrier := {x | ∃ A : D.Form, IsZero (F.obj A.obj) ∧ wittClass D A = x}
  zero_mem' := ⟨zeroForm D, F.map_isZero (isZero_zero C), zeroForm_class D⟩
  add_mem' := by
    rintro x y ⟨A, hA, rfl⟩ ⟨A', hA', rfl⟩
    exact ⟨sumForm D A A', sumForm_killed D F A A' hA hA', sumForm_class D A A'⟩
  neg_mem' := by
    rintro x ⟨A, hA, rfl⟩
    exact ⟨negativeForm D A, hA, negativeForm_class D A⟩

/-- The closure in o211 can equivalently be described by a single killed form. -/
theorem killedFormClasses_closure :
    AddSubgroup.closure
      {x : WittGroup D | ∃ A : D.Form, IsZero (F.obj A.obj) ∧ wittClass D A = x} =
      killedFormClasses D F :=
  AddSubgroup.closure_eq (killedFormClasses D F)

/-- Reduction of the kernel inclusion to genuine supported representatives of
individual form classes. The group presentation contributes no further gap. -/
theorem kernel_le_killedFormClasses_iff {G : Type*} [AddCommGroup G]
    (q : WittGroup D →+ G) :
    q.ker ≤ AddSubgroup.closure
      {x : WittGroup D | ∃ A : D.Form, IsZero (F.obj A.obj) ∧ wittClass D A = x} ↔
    ∀ A : D.Form, q (wittClass D A) = 0 →
      ∃ A' : D.Form, IsZero (F.obj A'.obj) ∧ wittClass D A' = wittClass D A := by
  rw [killedFormClasses_closure]
  constructor
  · intro h A hA
    exact h hA
  · intro h x hx
    obtain ⟨A, rfl⟩ := wittClass_surjective D x
    exact h A hx

end Supported
end Submission.Lib.HS304WittKernel

namespace Submission.Lib.HS304WittKernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] (D : Duality C)

/-- An orthogonal split summand of a nonsingular form carries a nonsingular
symmetric pairing. The retraction is the adjoint of the first inclusion. -/
theorem orthogonalComplementForm (A B : D.Form) (K : C)
    (f : A.obj ⟶ B.obj) (r : B.obj ⟶ A.obj) (j : K ⟶ B.obj) (g : B.obj ⟶ K)
    (hfr : f ≫ r = 𝟙 A.obj) (hjg : j ≫ g = 𝟙 K)
    (hfg : f ≫ g = 0) (hjr : j ≫ r = 0)
    (htotal : r ≫ f + g ≫ j = 𝟙 B.obj)
    (hf : f ≫ B.pairing.hom ≫ D.map f = A.pairing.hom)
    (hr : r ≫ A.pairing.hom = B.pairing.hom ≫ D.map f) :
    ∃ Q : D.Form, Q.obj = K ∧ A.IsOrthogonalSum Q B := by
  letI := D.additive
  letI : (parentDuality D).functor.Additive := D.additive
  have map_add {X Y : C} (a b : X ⟶ Y) : D.map (a + b) = D.map a + D.map b := by
    simp [Duality.map]
  have map_sub {X Y : C} (a b : X ⟶ Y) : D.map (a - b) = D.map a - D.map b := by
    simp [Duality.map]
  have hjf : j ≫ B.pairing.hom ≫ D.map f = 0 := by
    rw [← hr, ← Category.assoc, hjr, zero_comp]
  have hfj : f ≫ B.pairing.hom ≫ D.map j = 0 :=
    (parentForm D B).cross_zero_symm j f hjf
  have hproj : g ≫ j = 𝟙 B.obj - r ≫ f := by
    rw [← htotal]
    abel
  let p : K ⟶ D.obj K := j ≫ B.pairing.hom ≫ D.map j
  let pinv : D.obj K ⟶ K := D.map g ≫ B.pairing.inv ≫ g
  have hp₁ : p ≫ pinv = 𝟙 K := by
    calc
      _ = j ≫ B.pairing.hom ≫ D.map (g ≫ j) ≫ B.pairing.inv ≫ g := by
        simp only [p, pinv, D.map_comp, Category.assoc]
      _ = j ≫ g - (j ≫ B.pairing.hom ≫ D.map f) ≫
          D.map r ≫ B.pairing.inv ≫ g := by
        rw [hproj, map_sub, D.map_id, D.map_comp]
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
          Category.id_comp, B.pairing.hom_inv_id_assoc]
      _ = _ := by rw [hjf, zero_comp, sub_zero, hjg]
  have hp₂ : pinv ≫ p = 𝟙 (D.obj K) := by
    calc
      _ = D.map g ≫ B.pairing.inv ≫ (g ≫ j) ≫ B.pairing.hom ≫ D.map j := by
        simp only [p, pinv, Category.assoc]
      _ = D.map g ≫ D.map j - (D.map g ≫ B.pairing.inv ≫ r) ≫
          (f ≫ B.pairing.hom ≫ D.map j) := by
        rw [hproj]
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
          Category.id_comp, B.pairing.inv_hom_id_assoc]
      _ = _ := by rw [hfj, comp_zero, sub_zero, ← D.map_comp, hjg, D.map_id]
  let Q : D.Form :=
    { obj := K
      pairing := ⟨p, pinv, hp₁, hp₂⟩
      symmetric := (parentForm D B).cross_transpose j j }
  let e : B.obj ≅ A.obj ⊞ K :=
    { hom := biprod.lift r g
      inv := biprod.desc f j
      hom_inv_id := by simpa only [biprod.lift_desc] using htotal
      inv_hom_id := by
        ext <;> simp [hfr, hjg, hfg, hjr] }
  refine ⟨Q, rfl, e, ?_⟩
  have hblock : B.pairing.hom =
      (r ≫ A.pairing.hom ≫ D.map r) + (g ≫ p ≫ D.map g) := by
    calc
      _ = (r ≫ f + g ≫ j) ≫ B.pairing.hom ≫ D.map (r ≫ f + g ≫ j) := by
        rw [htotal, D.map_id, Category.id_comp, Category.comp_id]
      _ = _ := by
        rw [map_add, D.map_comp, D.map_comp]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        rw [reassoc_of% hf, reassoc_of% hjf, reassoc_of% hfj]
        simp only [zero_comp, comp_zero, add_zero, zero_add, p, Category.assoc]
  let a₁ : A.obj ⊞ K ⟶ A.obj := biprod.fst
  let a₂ : A.obj ⊞ K ⟶ K := biprod.snd
  have he₁ : e.hom ≫ a₁ = r := biprod.lift_fst _ _
  have he₂ : e.hom ≫ a₂ = g := biprod.lift_snd _ _
  change e.hom ≫ ((a₁ ≫ A.pairing.hom ≫ D.map a₁) +
      (a₂ ≫ p ≫ D.map a₂)) ≫ D.map e.hom = B.pairing.hom
  calc
    _ = ((e.hom ≫ a₁) ≫ A.pairing.hom ≫ D.map (e.hom ≫ a₁)) +
        ((e.hom ≫ a₂) ≫ p ≫ D.map (e.hom ≫ a₂)) := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, D.map_comp, Category.assoc]
    _ = _ := by rw [he₁, he₂]; exact hblock.symm

section Functor

variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasShift C' ℤ]
  [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] [HasBinaryBiproducts C'] {E : Duality C'}

/-- For a pairing-preserving source map which becomes invertible, the Witt
difference is represented by the actual orthogonal complement killed by `F`. -/
theorem killedComplement_of_isometric_map (F : ExactDualityFunctor D E)
    (A B : D.Form) (f : A.obj ⟶ B.obj)
    (hf : f ≫ B.pairing.hom ≫ D.map f = A.pairing.hom)
    (hF : IsIso (F.functor.map f)) :
    ∃ Q : D.Form, IsZero (F.functor.obj Q.obj) ∧
      wittClass D B = wittClass D A + wittClass D Q := by
  let r := B.pairing.hom ≫ D.map f ≫ A.pairing.inv
  have hfr : f ≫ r = 𝟙 A.obj := by
    calc
      _ = (f ≫ B.pairing.hom ≫ D.map f) ≫ A.pairing.inv := by
        simp only [r, Category.assoc]
      _ = _ := by rw [hf, A.pairing.hom_inv_id]
  have hr : r ≫ A.pairing.hom = B.pairing.hom ≫ D.map f := by
    simp only [r, Category.assoc, A.pairing.inv_hom_id, Category.comp_id]
  obtain ⟨K, g, δ, hT⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g δ
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ T hT
  have hδ : δ = 0 := by
    calc
      _ = δ ≫ (shiftFunctor C (1 : ℤ)).map (f ≫ r) := by
        rw [hfr, (shiftFunctor C (1 : ℤ)).map_id, Category.comp_id]
      _ = (δ ≫ (shiftFunctor C (1 : ℤ)).map f) ≫
          (shiftFunctor C (1 : ℤ)).map r := by
        rw [(shiftFunctor C (1 : ℤ)).map_comp, Category.assoc]
      _ = 0 := by
        have hδf : δ ≫ (shiftFunctor C (1 : ℤ)).map f = 0 :=
          comp_distTriang_mor_zero₃₁ T hT
        rw [hδf, zero_comp]
  obtain ⟨j₀, hj₀⟩ := T.coyoneda_exact₃ hT (𝟙 K) (by
    change 𝟙 K ≫ δ = 0
    rw [hδ, comp_zero])
  change K ⟶ B.obj at j₀
  change 𝟙 K = j₀ ≫ g at hj₀
  let j : K ⟶ B.obj := j₀ - j₀ ≫ r ≫ f
  have hjg : j ≫ g = 𝟙 K := by
    simp only [j, Preadditive.sub_comp, Category.assoc, hfg, comp_zero, sub_zero]
    exact hj₀.symm
  have hjr : j ≫ r = 0 := by
    simp only [j, Preadditive.sub_comp, Category.assoc, hfr, Category.comp_id, sub_self]
  let d := 𝟙 B.obj - r ≫ f - g ≫ j
  have hdg : d ≫ g = 0 := by
    simp only [d, Preadditive.sub_comp, Category.assoc, Category.id_comp, hfg,
      comp_zero, hjg, Category.comp_id, sub_zero, sub_self]
  have hdr : d ≫ r = 0 := by
    simp only [d, Preadditive.sub_comp, Category.assoc, Category.id_comp, hfr,
      Category.comp_id, hjr, comp_zero, sub_self]
  obtain ⟨t, ht⟩ := T.coyoneda_exact₂ hT d hdg
  change B.obj ⟶ A.obj at t
  change d = t ≫ f at ht
  have ht₀ : t = 0 := by
    calc
      _ = (t ≫ f) ≫ r := by rw [Category.assoc, hfr, Category.comp_id]
      _ = 0 := by rw [← ht, hdr]
  have hd₀ : 𝟙 B.obj - r ≫ f - g ≫ j = 0 := by
    change d = 0
    rw [ht, ht₀, zero_comp]
  have htotal : r ≫ f + g ≫ j = 𝟙 B.obj :=
    (sub_eq_zero.mp (by simpa only [sub_sub] using hd₀)).symm
  obtain ⟨Q, hQ, hOrthogonal⟩ :=
    orthogonalComplementForm D A B K f r j g hfr hjg hfg hjr htotal hf hr
  letI := F.commShift
  have hK : IsZero (F.functor.obj K) :=
    (F.functor.mapTriangle.obj T).isZero₃_of_isIso₁ (F.distinguished T hT) hF
  refine ⟨Q, ?_, shared_class_orthogonal D hOrthogonal⟩
  rw [hQ]
  exact hK

/-- A neutral source form embedded isometrically through an actual map gives
an actual killed representative of the larger form's Witt class. -/
theorem killedRepresentative_of_neutral_isometric_map (F : ExactDualityFunctor D E)
    (M A : D.Form) (hM : M.IsNeutral) (f : M.obj ⟶ A.obj)
    (hf : f ≫ A.pairing.hom ≫ D.map f = M.pairing.hom)
    (hF : IsIso (F.functor.map f)) :
    ∃ Q : D.Form, IsZero (F.functor.obj Q.obj) ∧ wittClass D Q = wittClass D A := by
  obtain ⟨Q, hQ, hclass⟩ := killedComplement_of_isometric_map D F M A f hf hF
  refine ⟨Q, hQ, ?_⟩
  simpa only [shared_class_neutral D hM, zero_add] using hclass.symm

end Functor

end Submission.Lib.HS304WittKernel
