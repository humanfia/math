import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CategoricalForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

/-!
# Descent of exact duality functors to the fixed Witt quotients

For the frozen `HS304SheafWitt` definitions: an exact duality-preserving
functor carries each of the four generating Witt relations (isometry,
orthogonal sum, opposite form, neutral form) to a relation of the same kind,
hence induces a homomorphism of the actual Witt quotients with the class
formula. Identity and composition comparisons give the identity and
composition laws. No relation is added to any quotient.

The `HS304SheafWitt` duality, form and functor structures were adapted from
the accepted `HS304CategoricalForms` library, whose transport lemmas
(isometries, orthogonal sums, negatives, lagrangians) are reused here through
the definitional bridge `toCat`. The one new categorical input is
`connecting`: the specified shift compatibility of the duality comparison
gives its connecting square on every triangle.
-/

namespace Submission.Obl.hs304_compact_witt_homotopy

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

namespace Descent

universe v₁ v₂ v₃ u₁ u₂ u₃

section Bridge

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]

/-- The categorical duality underlying a frozen sheaf-Witt duality. -/
abbrev toCat (D : Submission.Lib.HS304SheafWitt.Duality C) :
    Submission.Lib.HS304CategoricalForms.Duality C :=
  ⟨D.functor, D.bidual, D.coherence⟩

variable (D : Submission.Lib.HS304SheafWitt.Duality C)

/-- The same form, read in the categorical library. -/
def formToCat (A : D.Form) : (toCat D).Form := ⟨A.obj, A.pairing, A.symmetric⟩

/-- A categorical form, read back as a sheaf-Witt form. -/
def formOfCat (A : (toCat D).Form) : D.Form := ⟨A.obj, A.pairing, A.symmetric⟩

variable {D}

def isometryToCat {A A' : D.Form} (f : A.Isometry A') :
    (formToCat D A).Isometry (formToCat D A') := ⟨f.iso, f.preserves⟩

def isometryOfCat {A A' : (toCat D).Form} (f : A.Isometry A') :
    (formOfCat D A).Isometry (formOfCat D A') := ⟨f.iso, f.preserves⟩

variable {E : Submission.Lib.HS304SheafWitt.Duality B}

/-- The same duality-preserving functor, read in the categorical library. -/
abbrev functorToCat (F : Submission.Lib.HS304SheafWitt.DualityFunctor D E) :
    Submission.Lib.HS304CategoricalForms.DualityFunctor (toCat D) (toCat E) :=
  ⟨F.functor, F.comparison, F.coherent⟩

end Bridge

section Forms

open Submission.Lib.HS304SheafWitt

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- Isometries are carried to isometries by a duality-preserving functor. -/
def mapIsometry (F : DualityFunctor D E) {A A' : D.Form} (f : A.Isometry A') :
    (F.mapForm A).Isometry (F.mapForm A') :=
  isometryOfCat ((functorToCat F).mapIsometry (isometryToCat f))

/-- A compatible isomorphism of duality functors is an isometry on every pushed form. -/
def compatibleIsometry {F G : DualityFunctor D E} (I : F.CompatibleIso G) (A : D.Form) :
    (F.mapForm A).Isometry (G.mapForm A) :=
  isometryOfCat ((functorToCat F).isometryOfNatIso (functorToCat G) I.iso I.coherent
    (formToCat D A))

/-- An identity comparison is an isometry on every pushed form. -/
def identityIsometry {F : DualityFunctor D D} (I : F.IdentityComparison) (A : D.Form) :
    (F.mapForm A).Isometry A where
  iso := I.iso.app A.obj
  preserves := by
    have h : F.functor.map A.pairing.hom ≫ I.iso.hom.app (D.obj A.obj) =
        I.iso.hom.app A.obj ≫ A.pairing.hom := I.iso.hom.naturality A.pairing.hom
    change I.iso.hom.app A.obj ≫ A.pairing.hom ≫ D.map (I.iso.hom.app A.obj) =
      F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom
    rw [← Category.assoc, ← h, Category.assoc]
    exact congrArg (fun z => F.functor.map A.pairing.hom ≫ z) (I.coherent A.obj)

section Composition

variable {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃] [HasShift C₃ ℤ] {H : Duality C₃}

/-- A coherent composition comparison is an isometry on every pushed form. -/
def compositionIsometry {F : DualityFunctor D E} {G : DualityFunctor E H}
    {K : DualityFunctor D H} (I : F.CompositionComparison G K) (A : D.Form) :
    (G.mapForm (F.mapForm A)).Isometry (K.mapForm A) where
  iso := I.iso.app A.obj
  preserves := by
    have h : G.functor.map (F.functor.map A.pairing.hom) ≫ I.iso.hom.app (D.obj A.obj) =
        I.iso.hom.app A.obj ≫ K.functor.map A.pairing.hom := I.iso.hom.naturality A.pairing.hom
    change I.iso.hom.app A.obj ≫ (K.functor.map A.pairing.hom ≫ (K.compare A.obj).hom) ≫
        H.map (I.iso.hom.app A.obj) =
      G.functor.map (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
        (G.compare (F.functor.obj A.obj)).hom
    rw [← Category.assoc, ← Category.assoc, ← h, G.functor.map_comp]
    simp only [Category.assoc]
    exact congrArg (fun z => G.functor.map (F.functor.map A.pairing.hom) ≫ z) (I.coherent A.obj)

end Composition

section Additive

variable [HasBinaryBiproducts C] [HasBinaryBiproducts B]

/-- Orthogonal sums are carried to orthogonal sums by an additive duality functor. -/
theorem map_isOrthogonalSum (F : DualityFunctor D E) [D.functor.Additive] [E.functor.Additive]
    [F.functor.Additive] {A A' A'' : D.Form} (h : A.IsOrthogonalSum A' A'') :
    (F.mapForm A).IsOrthogonalSum (F.mapForm A') (F.mapForm A'') := by
  obtain ⟨g, hg⟩ := h
  let i : (formToCat D A'').Isometry ((formToCat D A).orthogonalSum (formToCat D A')) := ⟨g, hg⟩
  let j := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    ((functorToCat F).mapIsometry i)
    ((functorToCat F).mapOrthogonalIsometry (formToCat D A) (formToCat D A'))
  exact ⟨j.iso, j.preserves⟩

omit [HasBinaryBiproducts C] [HasBinaryBiproducts B] in
/-- Opposite forms are carried to opposite forms by an additive duality functor. -/
theorem map_isOpposite (F : DualityFunctor D E) [D.functor.Additive] [E.functor.Additive]
    [F.functor.Additive] {A A' : D.Form} (h : A.IsOpposite A') :
    (F.mapForm A).IsOpposite (F.mapForm A') := by
  obtain ⟨g, hg⟩ := h
  let i : (formToCat D A).neg.Isometry (formToCat D A') := ⟨g, hg⟩
  let j := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _
      ((functorToCat F).mapNegativeIsometry (formToCat D A)))
    ((functorToCat F).mapIsometry i)
  exact ⟨j.iso, j.preserves⟩

end Additive

end Forms

section Exact

open Submission.Lib.HS304SheafWitt

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {D : Duality C} {E : Duality B}

set_option backward.isDefEq.respectTransparency false in
/-- The specified shift compatibility of an exact duality functor gives the
connecting square of its duality comparison on every triangle. -/
theorem connecting (F : ExactDualityFunctor D E) (T : Triangle C) :
    letI := D.commShift; letI := E.commShift; letI := F.commShift
    (F.functor.mapTriangle.obj (D.dualTriangle T)).mor₃ ≫
        (shiftFunctor B (1 : ℤ)).map (F.compare T.obj₃).hom =
      (F.compare T.obj₁).hom ≫ (E.dualTriangle (F.functor.mapTriangle.obj T)).mor₃ := by
  letI := D.commShift; letI := E.commShift; letI := F.commShift
  letI := D.additive; letI := E.additive; letI := F.additive
  letI := F.comparisonShift
  let T' := (triangleOpEquivalence C).functor.obj (op T)
  let φ := ((Functor.mapTriangleCompIso D.functor F.functor).app T').symm ≪≫
    (Functor.mapTriangleIso F.comparison).app T' ≪≫
    (Functor.mapTriangleCompIso F.functor.op E.functor).app T' ≪≫
    E.functor.mapTriangle.mapIso
      (F.functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T).symm
  have h := φ.hom.comm₃
  dsimp [φ] at h
  dsimp [Duality.dualTriangle, DualityFunctor.compare]
  simpa [T'] using h

/-- An exact sheaf-Witt duality functor is exact in the categorical library's sense. -/
theorem functorToCat_exact (F : ExactDualityFunctor D E) :
    letI := D.commShift; letI := E.commShift; letI := F.commShift
    (functorToCat F.toDualityFunctor).Exact := by
  letI := D.commShift; letI := E.commShift; letI := F.commShift
  exact
    { triangulated := ⟨fun T hT => F.distinguished T hT⟩
      connecting := fun T => connecting F T }

def lagrangianToCat {A : D.Form} (L : A.Lagrangian) :
    letI := D.commShift
    (formToCat D A).Lagrangian :=
  letI := D.commShift
  ⟨L.obj, L.inclusion, L.connecting, L.distinguished, L.selfdual⟩

def lagrangianOfCat {A : (toCat D).Form} (L : letI := D.commShift; A.Lagrangian) :
    (formOfCat D A).Lagrangian :=
  letI := D.commShift
  ⟨L.obj, L.inclusion, L.connecting, L.distinguished, L.selfdual⟩

/-- Exact duality functors carry neutral forms to neutral forms. -/
theorem map_isNeutral (F : ExactDualityFunctor D E) (A : D.Form) (hA : A.IsNeutral) :
    (F.mapForm A).IsNeutral := by
  letI := D.commShift; letI := E.commShift; letI := F.commShift
  letI := functorToCat_exact F
  obtain ⟨L⟩ := hA
  exact ⟨lagrangianOfCat ((functorToCat F.toDualityFunctor).mapLagrangian
    (formToCat D A) (lagrangianToCat L))⟩

end Exact

section Witt

open Submission.Lib.HS304SheafWitt

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]

theorem wittClass_eq_of_isometry (D : Duality C) {A A' : D.Form} (f : A.Isometry A') :
    wittClass D A = wittClass D A' := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (WittRelation.isometry A A' f)

theorem wittClass_orthogonal (D : Duality C) {A A' A'' : D.Form}
    (h : A.IsOrthogonalSum A' A'') : wittClass D A'' = wittClass D A + wittClass D A' := by
  have hz : (QuotientAddGroup.mk' (wittRelations D) (FreeAbelianGroup.of A'' -
      FreeAbelianGroup.of A - FreeAbelianGroup.of A') : WittGroup D) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (WittRelation.orthogonal A A' A'' h))
  simp only [map_sub] at hz
  unfold wittClass
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact hz

theorem wittClass_opposite (D : Duality C) {A A' : D.Form} (h : A.IsOpposite A') :
    wittClass D A + wittClass D A' = 0 := by
  have hz : (QuotientAddGroup.mk' (wittRelations D) (FreeAbelianGroup.of A +
      FreeAbelianGroup.of A') : WittGroup D) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (WittRelation.opposite A A' h))
  simp only [map_add] at hz
  exact hz

theorem wittClass_neutral (D : Duality C) {A : D.Form} (h : A.IsNeutral) :
    wittClass D A = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (WittRelation.neutral A h))

/-- Homomorphisms out of the fixed Witt quotient are determined on form classes. -/
theorem wittGroup_hom_ext (D : Duality C) {G : Type*} [AddCommGroup G]
    (f g : WittGroup D →+ G) (h : ∀ A : D.Form, f (wittClass D A) = g (wittClass D A)) :
    f = g := by
  have hf : f.comp (QuotientAddGroup.mk' (wittRelations D)) =
      g.comp (QuotientAddGroup.mk' (wittRelations D)) :=
    FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations D) x
  exact DFunLike.congr_fun hf a

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

/-- The homomorphism of actual Witt quotients induced by an exact duality functor. -/
noncomputable def wittMap (F : ExactDualityFunctor D E) : WittGroup D →+ WittGroup E :=
  QuotientAddGroup.lift (wittRelations D)
    (FreeAbelianGroup.lift fun A => wittClass E (F.mapForm A)) (by
      letI := D.additive; letI := E.additive; letI := F.additive
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift (fun A => wittClass E (F.mapForm A)) r = 0
      cases hr with
      | isometry A A' f =>
          rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            wittClass_eq_of_isometry E (mapIsometry F.toDualityFunctor f), sub_self]
      | orthogonal A A' A'' h =>
          rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of,
            wittClass_orthogonal E (map_isOrthogonalSum F.toDualityFunctor h)]
          abel
      | opposite A A' h =>
          rw [map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
          exact wittClass_opposite E (map_isOpposite F.toDualityFunctor h)
      | neutral A h =>
          rw [FreeAbelianGroup.lift_apply_of]
          exact wittClass_neutral E (map_isNeutral F A h))

@[simp] theorem wittMap_wittClass (F : ExactDualityFunctor D E) (A : D.Form) :
    wittMap F (wittClass D A) = wittClass E (F.mapForm A) := by
  show (FreeAbelianGroup.lift fun A => wittClass E (F.mapForm A)) (FreeAbelianGroup.of A) = _
  exact FreeAbelianGroup.lift_apply_of _ _

/-- The identity law, from a coherent identity comparison. -/
theorem wittMap_identity (F : ExactDualityFunctor D D)
    (I : F.toDualityFunctor.IdentityComparison) : wittMap F = AddMonoidHom.id _ := by
  apply wittGroup_hom_ext D
  intro A
  rw [wittMap_wittClass, AddMonoidHom.id_apply]
  exact wittClass_eq_of_isometry D (identityIsometry I A)

/-- Compatible duality functors induce the same Witt homomorphism. -/
theorem wittMap_eq_of_compatible (F G : ExactDualityFunctor D E)
    (I : F.toDualityFunctor.CompatibleIso G.toDualityFunctor) : wittMap F = wittMap G := by
  apply wittGroup_hom_ext D
  intro A
  rw [wittMap_wittClass, wittMap_wittClass]
  exact wittClass_eq_of_isometry E (compatibleIsometry I A)

variable {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃] [HasShift C₃ ℤ]
  [HasZeroObject C₃] [∀ n : ℤ, (shiftFunctor C₃ n).Additive] [Pretriangulated C₃]
  [HasBinaryBiproducts C₃] {H : Duality C₃}

/-- The composition law, from a coherent composition comparison. -/
theorem wittMap_composition (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H)
    (K : ExactDualityFunctor D H)
    (I : F.toDualityFunctor.CompositionComparison G.toDualityFunctor K.toDualityFunctor) :
    wittMap K = (wittMap G).comp (wittMap F) := by
  apply wittGroup_hom_ext D
  intro A
  rw [AddMonoidHom.comp_apply, wittMap_wittClass, wittMap_wittClass, wittMap_wittClass]
  exact (wittClass_eq_of_isometry H (compositionIsometry I A)).symm

end Witt

end Descent
end Submission.Obl.hs304_compact_witt_homotopy
