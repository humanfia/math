import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Lift
import Submission.Lib.RelativeTangent
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open AlgebraicGeometry CategoryTheory IsLocalRing Infinitesimal
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type u} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
variable {X Y : Over (Spec (.of R))}
attribute [local instance] Infinitesimal.localThickening
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
local notation "prM" => CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom R R M))
local notation "inM" => CommRingCat.ofHom (TrivSqZeroExt.inlHom R M)
/-- Translate pointed lifts on square-zero test schemes into lifts of ring
homomorphisms on the local rings at the closed section. -/
theorem lift_stalk_jet (e : Over.mk sR ⟶ X) (f : X ⟶ Y)
    (lift : ∀ a : thickening sR M ⟶ Y, zeroSection sR ≫ a = e ≫ f →
      ∃ j : thickening sR M ⟶ X, zeroSection sR ≫ j = e ∧ j ≫ f = a)
    (t : Y.left.presheaf.stalk (f.left (e.left (closedPoint R))) ⟶ .of (TrivSqZeroExt R M))
    (hfst : t ≫ prM = f.left.stalkMap _ ≫ Scheme.stalkClosedPointTo e.left)
    (hbase : Y.hom.stalkMap _ ≫ t =
      (Y.hom.stalkMap _ ≫ f.left.stalkMap _ ≫ Scheme.stalkClosedPointTo e.left) ≫ inM) :
    ∃ b : X.left.presheaf.stalk (e.left (closedPoint R)) ⟶ .of (TrivSqZeroExt R M),
      b ≫ prM = Scheme.stalkClosedPointTo e.left ∧ f.left.stalkMap _ ≫ b = t := by
  let x := e.left (closedPoint R)
  let y := f.left x
  let ev := Scheme.stalkClosedPointTo e.left
  have hev : Spec.map ev ≫ X.left.fromSpecStalk x = e.left :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk e.left
  have hef : Spec.map (f.left.stalkMap x ≫ ev) ≫ Y.left.fromSpecStalk y = (e ≫ f).left := by
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hev]
    rfl
  let a₀ := Spec.map t ≫ Y.left.fromSpecStalk y
  have haw : a₀ ≫ Y.hom = (thickening sR M).hom := by
    change (Spec.map t ≫ _) ≫ Y.hom = Spec.map inM ≫ sR
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, hbase, Spec.map_comp_assoc, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc (Spec.map _) (Y.left.fromSpecStalk _),
      hef, (e ≫ f).w]
    rfl
  let a : thickening sR M ⟶ Y := Over.homMk a₀ haw
  have ha : zeroSection sR ≫ a = e ≫ f := by
    apply Over.OverMorphism.ext
    change Spec.map prM ≫ Spec.map t ≫ _ = _
    rw [← Spec.map_comp_assoc, hfst, hef]
  obtain ⟨j, h₀, hj⟩ := lift a ha
  have hj₀ : Spec.map prM ≫ j.left = e.left := congrArg (·.left) h₀
  have : IsLocalHom (prM).hom := ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
  have hx : j.left (closedPoint (TrivSqZeroExt R M)) = x := by
    rw [← Spec_closedPoint (f := prM)]
    exact congrArg (fun h : Spec (.of R) ⟶ X.left => h (closedPoint R)) hj₀
  obtain ⟨b, hb⟩ : ∃ b : X.left.presheaf.stalk x ⟶ .of (TrivSqZeroExt R M),
      Spec.map b ≫ X.left.fromSpecStalk x = j.left := by
    rw [← hx]
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk j.left⟩
  refine ⟨b, ?_, ?_⟩
  · apply Spec.map_injective
    apply (cancel_mono (X.left.fromSpecStalk x)).mp
    rw [Spec.map_comp_assoc, hb, hj₀, hev]
  · apply Spec.map_injective
    apply (cancel_mono (Y.left.fromSpecStalk y)).mp
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hb]
    exact congrArg (·.left) hj
/-- Evaluation along a section identifies the residue field at the closed
section with that of the base local ring. -/
theorem section_residue_character (e : Over.mk sR ⟶ X) :
    ∃ ρ : R →+* ResidueField (X.left.presheaf.stalk (e.left (closedPoint R))),
      (∀ b, ρ (Scheme.stalkClosedPointTo e.left b) = residue _ b) ∧
      Function.Surjective ρ ∧ ∀ r, ρ r = 0 ↔ r ∈ maximalIdeal R := by
  let x := e.left (closedPoint R)
  let B := X.left.presheaf.stalk x
  let ev := Scheme.stalkClosedPointTo e.left
  let t := Spec.preimage (X.left.fromSpecStalk x ≫ X.hom)
  have he : t ≫ ev = 𝟙 (CommRingCat.of R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, e.w, Spec.map_id]
    rfl
  have ht (r : R) : ev (t r) = r := congr($(he) r)
  let ρ := (residue B).comp t.hom
  let l := ResidueField.map ev.hom
  have hl (r : R) : l (ρ r) = residue R r := by
    change residue R (ev (t r)) = residue R r
    rw [ht]
  have hρ (b : B) : ρ (ev b) = residue B b := l.injective (hl (ev b))
  refine ⟨ρ, hρ, ?_, fun r => ?_⟩
  · intro z
    obtain ⟨b, rfl⟩ := residue_surjective z
    exact ⟨ev b, hρ b⟩
  · rw [← residue_eq_zero_iff, ← hl, map_eq_zero_iff l l.injective]
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
