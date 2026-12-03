import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_translated_region_contraction.Degree.SectionNormalization
import Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Lagrangian
import Submission.Obl.hs304_verdier_sphere_line.FormReflection
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# From a cylinder to a neutral difference with a pushed point form

Abstract algebra, for arbitrary exact dualities. Let `s₀, s₁` be the two end
sections of a cylinder and `H` a push of the cylinder back to the base, such that
`s₀ ⋙ H` is isomorphic to the identity as a plain functor, and such that the push
of every cylinder form `s₀ A ⊥ -(s₁ A)` has a lagrangian in a property `S`. If the
`1`-end `H (s₁ X)` of every object of `S` is a point push, then every form `A` in
`S` differs from a pushed point form by a form neutral in `S`.

The pushed `0`-end `G = s₀ ⋙ H` need not be isomorphic to the identity as a
duality functor (in translated degrees its comparisons need not commute with
shifts). It is inverted instead by the section normalization of the identity
through `G`: an exact `G'` with `G' ⋙ G` pairing-compatibly the identity. The
cylinder is applied to `G' A`.
-/

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_compact_cylinder_neutral
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

namespace RegionAlgebra

section Forms

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {D : Duality C}

/-- An identity comparison is an isometry from each mapped form. -/
def identityIsometry {F : DualityFunctor D D} (I : F.IdentityComparison) (A : D.Form) :
    (F.mapForm A).Isometry A where
  iso := I.iso.app A.obj
  preserves := by
    change (I.iso.app A.obj).hom ≫ A.pairing.hom ≫ D.map (I.iso.app A.obj).hom =
      F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom
    rw [← I.coherent A.obj]
    simp only [Iso.app_hom]
    rw [← Category.assoc (F.functor.map A.pairing.hom), I.iso.hom.naturality A.pairing.hom]
    simp only [Functor.id_map, Category.assoc]

variable {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ] {E : Duality B}
  {K : Type*} [Category* K] [Preadditive K] [HasShift K ℤ] {H : Duality K}

/-- Mapping a mapped form is mapping it along the composite. -/
def compMapFormIsometry (F : DualityFunctor D E) (G : DualityFunctor E H) (A : D.Form) :
    (G.mapForm (F.mapForm A)).Isometry ((F.comp G).mapForm A) where
  iso := Iso.refl _
  preserves := by
    change 𝟙 _ ≫ ((F.functor ⋙ G.functor).map A.pairing.hom ≫
        (G.functor.map (F.compare A.obj).hom ≫ (G.compare (F.functor.obj A.obj)).hom)) ≫
          H.map (𝟙 _) =
      G.functor.map (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
        (G.compare (F.functor.obj A.obj)).hom
    simp only [Duality.map_id, Category.id_comp, Category.comp_id, Functor.comp_map,
      Functor.map_comp, Category.assoc]

/-- A form reflected along a fully faithful duality functor maps back to it. -/
def reflectFormIsometry (F : DualityFunctor E D) [F.functor.Full] [F.functor.Faithful]
    (V : B) (A : D.Form) (a : F.functor.obj V ≅ A.obj) :
    (F.mapForm (Submission.Obl.hs304_verdier_sphere_line.reflectForm F V A a)).Isometry A where
  iso := a
  preserves := by
    change a.hom ≫ A.pairing.hom ≫ D.map a.hom =
      F.functor.map (F.functor.preimage ((a.hom ≫ A.pairing.hom ≫ D.map a.hom) ≫
        (F.compare V).inv)) ≫ (F.compare V).hom
    rw [F.functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [HasBinaryBiproducts C]

/-- An isometry onto the chosen orthogonal sum is an orthogonal-sum witness. -/
theorem isOrthogonalSum_of_isometry {A A' Z : D.Form} (e : Z.Isometry (Form.orthSum A A')) :
    A.IsOrthogonalSum A' Z :=
  ⟨e.iso, e.preserves⟩

/-- Orthogonal sums only see the first summand up to isometry. -/
theorem isOrthogonalSum_of_isometry_left {A A₁ A' Z : D.Form} (f : A₁.Isometry A)
    (h : A.IsOrthogonalSum A' Z) : A₁.IsOrthogonalSum A' Z := by
  obtain ⟨g, hg⟩ := h
  exact isOrthogonalSum_of_isometry (Form.Isometry.trans (Form.isometryOfIsOrthogonalSum g hg)
    (Form.Isometry.sum (Form.Isometry.symm f) (Form.Isometry.refl A')))

end Forms

section Opposite

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {D : Duality C}

/-- Opposites only see the first form up to isometry. -/
theorem isOpposite_of_isometry_left {A A₁ A' : D.Form} (f : A₁.Isometry A)
    (h : A.IsOpposite A') : A₁.IsOpposite A' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨f.iso ≪≫ g, ?_⟩
  change (f.iso.hom ≫ g.hom) ≫ A'.pairing.hom ≫ D.map (f.iso.hom ≫ g.hom) = -A₁.pairing.hom
  calc (f.iso.hom ≫ g.hom) ≫ A'.pairing.hom ≫ D.map (f.iso.hom ≫ g.hom)
      = f.iso.hom ≫ (g.hom ≫ A'.pairing.hom ≫ D.map g.hom) ≫ D.map f.iso.hom := by
        simp only [Duality.map_comp, Category.assoc]
    _ = -A₁.pairing.hom := by
        rw [hg, Preadditive.neg_comp, Preadditive.comp_neg, ← f.preserves]

end Opposite

section Cylinder

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
  {CZ : Type*} [Category* CZ] [Preadditive CZ] [HasShift CZ ℤ] [HasZeroObject CZ]
  [∀ n : ℤ, (shiftFunctor CZ n).Additive] [Pretriangulated CZ] [HasBinaryBiproducts CZ]
  {CP : Type*} [Category* CP] [Preadditive CP] [HasShift CP ℤ] [HasZeroObject CP]
  [∀ n : ℤ, (shiftFunctor CP n).Additive] [Pretriangulated CP] [HasBinaryBiproducts CP]
  {D : Duality C} {DZ : Duality CZ} {DP : Duality CP}

/-- The two endpoint relations of the cylinder form `F₀ A ⊥ -(F₁ A)`. -/
theorem cylinderForm_relations (F₀ F₁ : DualityFunctor D DZ) (A : D.Form) :
    ∃ B : DZ.Form, (F₁.mapForm A).IsOpposite B ∧
      (F₀.mapForm A).IsOrthogonalSum B (AbstractCylinder.cylinderForm F₀ F₁ A) := by
  letI := DZ.additive
  refine ⟨Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm DZ
      (Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm DZ (F₁.mapForm A)).neg,
    ⟨Iso.refl _, ?_⟩, ⟨Iso.refl _, ?_⟩⟩
  · change 𝟙 _ ≫ (-(F₁.mapForm A).pairing.hom) ≫ DZ.map (𝟙 _) =
      -(F₁.mapForm A).pairing.hom
    simp
  · refine (Category.id_comp _).trans ?_
    refine (congrArg (fun z => _ ≫ z) (Duality.map_id DZ _)).trans ?_
    exact Category.comp_id _

/-- **Cylinder to neutral difference.** -/
theorem neutralDiff_of_cylinder (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]
    (hSum : ∀ X Y : C, S X → S Y → S (X ⊞ Y))
    (s₀ s₁ : ExactDualityFunctor D DZ) (H : ExactDualityFunctor DZ D)
    (Pp : ExactDualityFunctor DP D) (hPp : Pp.functor.FullyFaithful)
    (κ : s₀.functor ⋙ H.functor ≅ 𝟭 C)
    (cyl : ∀ A : D.Form, S A.obj → ∃ L : (H.toDualityFunctor.mapForm
      (AbstractCylinder.cylinderForm s₀.toDualityFunctor s₁.toDualityFunctor A)).Lagrangian,
        S L.obj)
    (hV : ∀ X : C, S X → ∃ V : CP, Nonempty (H.functor.obj (s₁.functor.obj X) ≅ Pp.functor.obj V))
    (hP : ∀ V : CP, S (Pp.functor.obj V))
    (A : D.Form) (hA : S A.obj) :
    ∃ B : DP.Form, NeutralDiffIn D S A (Pp.toDualityFunctor.mapForm B) := by
  letI := hPp.full
  letI := hPp.faithful
  let G := Submission.Obl.hs304_compact_support_image_duality.composeExact s₀ H
  let I := identityNativeExact D
  let hI : I.functor.FullyFaithful := Functor.FullyFaithful.id C
  let κ' : I.functor ⋙ G.functor ≅ 𝟭 C := Functor.leftUnitor _ ≪≫ κ
  let N := normalizeExactSection I G hI κ'
  let X := N.sectionFunctor.toDualityFunctor.mapForm A
  have hX : S X.obj := S.prop_of_iso (N.underlying.app A.obj).symm hA
  -- the pushed `0`-end of `X` is isometric to `A`
  let e₁ : (H.toDualityFunctor.mapForm (s₀.toDualityFunctor.mapForm X)).Isometry A :=
    Form.Isometry.trans (compMapFormIsometry s₀.toDualityFunctor H.toDualityFunctor X)
      (Form.Isometry.trans
        (compMapFormIsometry N.sectionFunctor.toDualityFunctor G.toDualityFunctor A)
        (identityIsometry N.identity A))
  obtain ⟨L, hL⟩ := cyl X hX
  obtain ⟨B', hopp, hsum⟩ := cylinderForm_relations s₀.toDualityFunctor s₁.toDualityFunctor X
  have hsum' := nativeMapOrthogonal H.toDualityFunctor H.additive hsum
  have hopp' := nativeMapOpposite H.toDualityFunctor H.additive hopp
  obtain ⟨V, ⟨a⟩⟩ := hV X.obj hX
  let Y₁ := H.toDualityFunctor.mapForm (s₁.toDualityFunctor.mapForm X)
  let B₀ := Submission.Obl.hs304_verdier_sphere_line.reflectForm Pp.toDualityFunctor V Y₁ a.symm
  let r := reflectFormIsometry Pp.toDualityFunctor V Y₁ a.symm
  refine ⟨B₀, H.toDualityFunctor.mapForm B', _, isOpposite_of_isometry_left r hopp',
    isOrthogonalSum_of_isometry_left (Form.Isometry.symm e₁) hsum', ?_, L, hL⟩
  obtain ⟨g, -⟩ := hsum'
  obtain ⟨o, -⟩ := hopp'
  have h₀ : S (H.toDualityFunctor.mapForm (s₀.toDualityFunctor.mapForm X)).obj :=
    S.prop_of_iso e₁.iso.symm hA
  have h₁ : S (H.toDualityFunctor.mapForm B').obj :=
    S.prop_of_iso (a.symm ≪≫ o) (hP V)
  exact S.prop_of_iso g.symm (hSum _ _ h₀ h₁)

end Cylinder

end RegionAlgebra

end

end Submission.Obl.hs304_translated_region_contraction
