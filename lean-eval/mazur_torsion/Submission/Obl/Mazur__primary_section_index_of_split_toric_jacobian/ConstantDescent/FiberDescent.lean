import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.ConstantKummer
/-! Adapted from the merged o035 branch x0178, FiberDescent.lean.
 Field-valued points in a finite fiber with rational geometric points. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.HeckeChartTrace
universe u
noncomputable section
private abbrev fieldMorphism {K E : Type u} [Field K] [Field E] (i : K →+* E) :=
  Spec.map (CommRingCat.ofHom i)
/-- If all geometric points of a finite rational fiber descend, all its
points over an arbitrary field extension descend, including the specified
point and its chosen embedding into that extension. -/
theorem descends_of_geometric_fiber {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (b : Spec (.of K) ⟶ Y)
    (h : ∀ (z : Spec (.of (AlgebraicClosure K)) ⟶ X),
      z ≫ f = fieldMorphism (algebraMap K (AlgebraicClosure K)) ≫ b →
      ∃ v : Spec (.of K) ⟶ X, fieldMorphism (algebraMap K (AlgebraicClosure K)) ≫ v = z)
    (F : Type u) [Field F] [Algebra K F] (x : Spec (.of F) ⟶ X)
    (hx : x ≫ f = fieldMorphism (algebraMap K F) ≫ b) :
    ∃ v : Spec (.of K) ⟶ X, fieldMorphism (algebraMap K F) ≫ v = x := by
  let W := pullback f b
  let j := pullback.snd f b
  obtain ⟨⟨w,φ⟩, hw⟩ := (Scheme.SpecToEquivOfField F W).symm.surjective
    (pullback.lift x (fieldMorphism (algebraMap K F)) hx)
  change Spec.map φ ≫ W.fromSpecResidueField w = _ at hw
  let E := W.residueField w
  let ι := Spec.preimage (W.fromSpecResidueField w ≫ j)
  let := ι.hom.toAlgebra
  have hι : W.fromSpecResidueField w ≫ j = Spec.map ι := (Spec.map_preimage _).symm
  have := IsLocallyArtinian.of_locallyQuasiFinite j
  have : IsClosedImmersion (W.fromSpecResidueField w) := isClosed_singleton_iff_isClosedImmersion.mp (isClosed_discrete _)
  have : FiniteDimensional K E := by
    change ι.hom.Finite
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    infer_instance
  let e := IsAlgClosed.lift (R := K) (S := E) (M := AlgebraicClosure K)
  let z := W.fromSpecResidueField w ≫ pullback.fst f b
  have hz : z ≫ f = Spec.map ι ≫ b := by
    dsimp only [z]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hι]
  have he : fieldMorphism e.toRingHom ≫ Spec.map ι = fieldMorphism (algebraMap K (AlgebraicClosure K)) := by
    rw [fieldMorphism, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext e.commutes)
  obtain ⟨v, hv⟩ := h (fieldMorphism e.toRingHom ≫ z) (by
    rw [Category.assoc, hz, ← Category.assoc, he])
  have : Epi (fieldMorphism e.toRingHom) := by
    let := e.toRingHom.toAlgebra
    exact field_base_epi E (AlgebraicClosure K)
  have hdesc : Spec.map ι ≫ v = z := (cancel_epi (fieldMorphism e.toRingHom)).mp (by
    rw [← Category.assoc, he, hv])
  have hφ : Spec.map φ ≫ Spec.map ι = fieldMorphism (algebraMap K F) := by
    rw [← hι, ← Category.assoc, hw]
    exact pullback.lift_snd ..
  refine ⟨v, ?_⟩
  rw [← hφ, Category.assoc, hdesc]
  change Spec.map φ ≫ W.fromSpecResidueField w ≫ pullback.fst f b = _
  rw [← Category.assoc, hw, pullback.lift_fst]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
