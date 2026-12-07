import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.SmoothTangentCoordinates
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IntegralFiber
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.TangentCoordinates
open AlgebraicGeometry CategoryTheory IsLocalRing Kummer MonObj GrpObj
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {X : Over (Spec (.of R))}
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
/-- An affine chart containing the whole section, with its augmentation. -/
structure SectionChart (e : Over.mk sR ⟶ X) where
  ring : CommAlgCat.{u} R
  inclusion : test R ring ⟶ X
  openImmersion : IsOpenImmersion inclusion.left
  aug : ring →ₐ[R] R
  based : Spec.map (CommRingCat.ofHom aug.toRingHom) ≫ inclusion.left = e.left
/-- A smooth section over a local base lies entirely in a single chart
standard smooth of the same relative dimension. -/
theorem standard_chart_of_smooth (e : Over.mk sR ⟶ X) (d : ℕ) [h : SmoothOfRelativeDimension d X.hom] :
    ∃ P : SectionChart e, Algebra.IsStandardSmoothOfRelativeDimension d R P.ring := by
  obtain ⟨U, hU, V, hV, hx, hvu, hstd⟩ := h.exists_isStandardSmoothOfRelativeDimension (e.left (closedPoint R))
  have hu : closedPoint R ∈ U := by
    have hv := hvu hx
    change (e.left ≫ X.hom) (closedPoint R) ∈ U at hv
    rw [e.w] at hv
    exact hv
  have hu' : U = ⊤ := by
    simpa using Scheme.preimage_eq_top_of_closedPoint_mem sR (U := U) hu
  subst U
  let v := X.hom.appLE ⊤ V hvu
  let t := (Scheme.ΓSpecIso (.of R)).inv ≫ v
  let := t.hom.toAlgebra
  have ht : Spec.map t = hV.fromSpec ≫ X.hom := by
    rw [show Spec.map t = Spec.map v ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv from Spec.map_comp ..,
      ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hV hvu
  have hr : Set.range e.left ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact (Scheme.preimage_eq_top_of_closedPoint_mem e.left hx).ge (show z ∈ ⊤ from trivial)
  let g := IsOpenImmersion.lift hV.fromSpec e.left hr
  let a := Spec.preimage g
  have ha : t ≫ a = 𝟙 (CommRingCat.of R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ht, show Spec.map a = g from Spec.map_preimage _, ← Category.assoc,
      show g ≫ hV.fromSpec = e.left from IsOpenImmersion.lift_fac .., e.w, Spec.map_id]
    rfl
  let A := CommAlgCat.of R Γ(X.left,V)
  let P : SectionChart e := {
    ring := A
    inclusion := Over.homMk hV.fromSpec ht.symm
    openImmersion := inferInstanceAs (IsOpenImmersion hV.fromSpec)
    aug := ⟨a.hom, fun r ↦ congr($(ha) r)⟩
    based := (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage g)).trans (IsOpenImmersion.lift_fac ..) }
  exact ⟨P, (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).2 v.hom
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv hstd⟩
variable {e : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ X} (P : SectionChart e)
variable {M : Type u} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
local notation "S" => TrivSqZeroExt R M
local notation "prM" => CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom R R M))
private def liftPoint (b : Lifts P.aug M) : {j : thickening sR M ⟶ X // zeroSection sR ≫ j = e} := by
  let b₀ : CommRingCat.of P.ring ⟶ CommRingCat.of S := CommRingCat.ofHom b.val.toRingHom
  let x : Spec (.of S) ⟶ X.left := Spec.map b₀ ≫ P.inclusion.left
  have hw : x ≫ X.hom = (thickening sR M).hom := by
    change (Spec.map _ ≫ _) ≫ _ = Spec.map _ ≫ 𝟙 _
    rw [Category.assoc, P.inclusion.w, Category.comp_id]
    change Spec.map b₀ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext b.val.commutes))
  let j : thickening sR M ⟶ X := Over.homMk x hw
  refine ⟨j, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map prM ≫ Spec.map _ ≫ P.inclusion.left = _
  rw [← Spec.map_comp_assoc, ← P.based]
  exact congrArg (fun t ↦ Spec.map t ≫ P.inclusion.left)
    (CommRingCat.hom_ext (congrArg AlgHom.toRingHom b.prop))
attribute [local instance] Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal.localThickening
/-- All the mixed first-order lifts of a section are represented by the
augmented affine chart containing its closed point. -/
def liftsEquivPoints : Lifts P.aug M ≃ {j : thickening sR M ⟶ X // zeroSection sR ≫ j = e} :=
  Equiv.ofBijective (liftPoint P) (by
    have := P.openImmersion
    constructor
    · intro a b eq
      have E := congrArg (fun t : {j : thickening sR M ⟶ X // zeroSection sR ≫ j = e} ↦ t.val.left) eq
      apply Subtype.ext
      apply AlgHom.toRingHom_injective
      exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp ((cancel_mono P.inclusion.left).mp E))
    · intro j
      have red : Spec.map prM ≫ j.val.left = e.left := congrArg (fun v : Over.mk sR ⟶ X ↦ v.left) j.prop
      have : IsLocalHom (prM).hom := ⟨fun _ ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
      have he : j.val.left (closedPoint S) = e.left (closedPoint R) := by
        rw [← Spec_closedPoint (f := prM)]
        exact congrArg (fun h : Spec (.of R) ⟶ X.left ↦ h (closedPoint R)) red
      have hx : j.val.left (closedPoint S) ∈ P.inclusion.left.opensRange := by
        rw [he, ← P.based]
        exact ⟨_, rfl⟩
      have hr : Set.range j.val.left ⊆ Set.range P.inclusion.left := by
        rintro _ ⟨z,rfl⟩
        exact (Scheme.preimage_eq_top_of_closedPoint_mem j.val.left hx).ge (show z ∈ ⊤ from trivial)
      let g := IsOpenImmersion.lift P.inclusion.left j.val.left hr
      have hg : g ≫ P.inclusion.left = j.val.left := IsOpenImmersion.lift_fac ..
      let b := Spec.preimage g
      have hb : CommRingCat.ofHom (algebraMap R P.ring) ≫ b = CommRingCat.ofHom (TrivSqZeroExt.inlHom R M) := by
        apply Spec.map_injective
        rw [Spec.map_comp, show Spec.map b = g from Spec.map_preimage _,
          ← show P.inclusion.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R P.ring)) from P.inclusion.w,
          ← Category.assoc, hg, j.val.w]
        exact Category.comp_id _
      let c : P.ring →ₐ[R] S := ⟨b.hom, fun r ↦ congr($(hb) r)⟩
      have hc : (TrivSqZeroExt.fstHom R R M).comp c = P.aug := by
        apply AlgHom.toRingHom_injective
        apply congrArg (fun h : CommRingCat.of P.ring ⟶ CommRingCat.of R ↦ h.hom) (a₁ := b ≫ prM) (a₂ := CommRingCat.ofHom P.aug.toRingHom)
        apply Spec.map_inj.mp
        apply (cancel_mono P.inclusion.left).mp
        change Spec.map (b ≫ prM) ≫ P.inclusion.left = _
        rw [Spec.map_comp_assoc, show Spec.map b = g from Spec.map_preimage _, hg, red, P.based]
      exact ⟨⟨c,hc⟩, Subtype.ext (Over.OverMorphism.ext
        ((congrArg (· ≫ P.inclusion.left) (Spec.map_preimage g)).trans hg))⟩)
variable {N : Type u} [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
/-- Changing the square-zero coefficients commutes with passage from affine lifts to points. -/
theorem liftsEquivPoints_map (v : M →ₗ[R] N) (b : Lifts P.aug M) :
    (liftsEquivPoints P (mapLift P.aug v b)).val = change sR v ≫ (liftsEquivPoints P b).val := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.map v).comp b.val).toRingHom) ≫ P.inclusion.left =
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map v).toRingHom) ≫
      Spec.map (CommRingCat.ofHom b.val.toRingHom) ≫ P.inclusion.left
  rw [← Spec.map_comp_assoc]
  rfl
variable (G : Over (Spec (.of R))) [GrpObj G]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.TangentCoordinates
