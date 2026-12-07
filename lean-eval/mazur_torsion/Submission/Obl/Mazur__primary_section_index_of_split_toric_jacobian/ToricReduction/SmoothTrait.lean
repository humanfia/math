-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, SmoothTrait.
import Submission.Lib.AbelianTorsionPoints
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
private abbrev sp {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) := Spec.map (CommRingCat.ofHom φ)
/-- Every residue section of a smooth scheme lifts over a complete local ring. -/
theorem lift_smooth_residue_section {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (y : Spec (.of (ResidueField R)) ⟶ X) (hy : y ≫ f = sp (residue R)) :
    ∃ z : Spec (.of R) ⟶ X, z ≫ f = 𝟙 _ ∧ sp (residue R) ≫ z = y := by
  obtain ⟨A, i, hi, him⟩ : ∃ (A : CommRingCat.{u}) (i : Spec A ⟶ X),
      IsOpenImmersion i ∧ y (closedPoint (ResidueField R)) ∈ Set.range i := by
    let w := y (closedPoint (ResidueField R))
    exact ⟨_, X.affineCover.f (X.affineCover.idx w), X.affineCover.map_prop _, X.affineCover.covers w⟩
  have hr : Set.range y ⊆ Set.range i := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (closedPoint (ResidueField R))]
    exact him
  let c := Spec.preimage (IsOpenImmersion.lift i y hr)
  have hc : Spec.map c ≫ i = y := (congrArg (· ≫ i) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac ..)
  let t := Spec.preimage (i ≫ f)
  let := t.hom.toAlgebra
  have : Algebra.Smooth R A := by
    change t.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    dsimp only [t]
    rw [Spec.map_preimage]
    infer_instance
  have he : t ≫ c = CommRingCat.ofHom (residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map t = _ from Spec.map_preimage _, ← Category.assoc, hc, hy]
  let φ : A →ₐ[R] R ⧸ maximalIdeal R := { c.hom with commutes' := fun r => congr($(he) r) }
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete φ
  refine ⟨sp ψ.toRingHom ≫ i, ?_, ?_⟩
  · rw [Category.assoc, ← Spec.map_preimage (i ≫ f)]
    change Spec.map _ ≫ Spec.map t = _
    rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext ψ.commutes)
  · change Spec.map _ ≫ Spec.map _ ≫ i = y
    rw [← Spec.map_comp_assoc, ← hc]
    apply congrArg (· ≫ i)
    rw [Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext fun z => DFunLike.congr_fun hψ z)
/-- A smooth morphism lifts an integral point once its residue point lifts. -/
theorem lift_through_smooth_of_residue {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    (s : Spec (.of R) ⟶ Y) (x : Spec (.of (ResidueField R)) ⟶ X)
    (hx : x ≫ f = sp (residue R) ≫ s) : ∃ y : Spec (.of R) ⟶ X, y ≫ f = s ∧ sp (residue R) ≫ y = x := by
  let z := pullback.lift x (sp (residue R)) hx
  obtain ⟨w, hw, hz⟩ := lift_smooth_residue_section R (pullback.snd f s) z (pullback.lift_snd ..)
  exact ⟨w ≫ pullback.fst f s, by rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.id_comp],
    by rw [← Category.assoc, hz, pullback.lift_fst]⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
