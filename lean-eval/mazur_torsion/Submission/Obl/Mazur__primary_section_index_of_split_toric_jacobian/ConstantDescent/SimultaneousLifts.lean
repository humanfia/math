import Mathlib
/-! Adapted from the merged o035 branch x0178, SimultaneousLifts.lean.
in a single finite Galois extension. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open AlgebraicGeometry CategoryTheory Limits IntermediateField
universe u
noncomputable section
private abbrev fieldMap {A B : Type u} [Field A] [Field B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
private theorem lift_at_fiber_point {K : Type u} [Field K] {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (b : Spec (.of K) ⟶ Y) (w : (pullback f b : Scheme.{u})) :
    ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧ Nonempty (D ≃+* (pullback f b).residueField w) ∧
      ∃ x : Spec (.of D) ⟶ X, x ≫ f = fieldMap (algebraMap K D) ≫ b := by
  classical
  let W := pullback f b
  let j := pullback.snd f b
  have : IsLocallyArtinian W := .of_locallyQuasiFinite j
  have : IsClosedImmersion (W.fromSpecResidueField w) := isClosed_singleton_iff_isClosedImmersion.mp (isClosed_discrete _)
  let E := W.residueField w
  let φ := Spec.preimage (W.fromSpecResidueField w ≫ j)
  let := φ.hom.toAlgebra
  have : FiniteDimensional K E := by
    change φ.hom.Finite
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    infer_instance
  let e := IsAlgClosed.lift (R := K) (S := E) (M := AlgebraicClosure K)
  let D := e.fieldRange
  let h := e.equivFieldRange
  have : FiniteDimensional K D := Module.Finite.equiv h.toLinearEquiv
  refine ⟨D, this, ⟨h.symm.toRingEquiv⟩, fieldMap h.toRingHom ≫ W.fromSpecResidueField w ≫ pullback.fst f b, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition]
  have hj : W.fromSpecResidueField w ≫ j = Spec.map φ := (Spec.map_preimage _).symm
  change fieldMap h.toRingHom ≫ W.fromSpecResidueField w ≫ j ≫ b = _
  rw [reassoc_of% hj, ← Category.assoc]
  congr 1
  rw [fieldMap, ← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext h.commutes)
/-- If a rational fiber of a finite morphism has a point in a field, then
it has a lift over a finite algebraic extension embedding in that field. -/
theorem algebraic_lift_of_field_lift {K F : Type u} [Field K] [Field F] [Algebra K F]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (b : Spec (.of K) ⟶ Y)
    (x : Spec (.of F) ⟶ X) (hx : x ≫ f = fieldMap (algebraMap K F) ≫ b) :
    ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧ Nonempty (D →+* F) ∧
      ∃ a : Spec (.of D) ⟶ X, a ≫ f = fieldMap (algebraMap K D) ≫ b := by
  let z := (Scheme.SpecToEquivOfField F (pullback f b)) (pullback.lift x (fieldMap (algebraMap K F)) hx)
  obtain ⟨D, hD, ⟨e⟩, a, ha⟩ := lift_at_fiber_point f b z.1
  exact ⟨D, hD, ⟨z.2.hom.comp e.toRingHom⟩, a, ha⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
