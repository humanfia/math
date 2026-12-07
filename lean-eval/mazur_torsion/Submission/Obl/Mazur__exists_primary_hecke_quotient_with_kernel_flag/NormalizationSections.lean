import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ProjectiveCoordinates
import Submission.Obl.Mazur__prime_level_chart_compactification.ProjectiveCharts
import Mathlib.AlgebraicGeometry.Normalization
/-! Affine presentations of relative normalization at a field point.
Adapted from the same-tree o035/x0177 module FieldChart at 1154dec. -/
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
open CategoryTheory AlgebraicGeometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {Y : Scheme.{u}} {K : Type u} [CommRing K]
/-- Evaluation of affine sections at a point with values in a ring. -/
def evaluateSections (f : Spec (.of K) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Γ(Y,U) →+* K :=
  (f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
theorem evaluateSections_res (f : Spec (.of K) ⟶ Y) {U V : Y.Opens}
    (i : V ≤ U) (h : ⊤ ≤ f ⁻¹ᵁ V) (a : Γ(Y,U)) :
    evaluateSections f V h (Y.presheaf.map (homOfLE i).op a) =
      evaluateSections f U (h.trans (f.preimage_mono i)) a :=
  congrArg (fun g : Γ(Y,U) ⟶ CommRingCat.of K => g a)
    (f.map_appLE_assoc h (homOfLE i).op _)
theorem evaluateSections_spec (U : Y.Opens) (hU : IsAffineOpen U) (g : Γ(Y,U) ⟶ .of K)
    (h : ⊤ ≤ (Spec.map g ≫ hU.fromSpec) ⁻¹ᵁ U) :
    evaluateSections (Spec.map g ≫ hU.fromSpec) U h = g.hom := by
  apply congrArg CommRingCat.Hom.hom
  change (Spec.map g ≫ hU.fromSpec).appLE _ _ _ ≫ _ = g
  rw [Scheme.Hom.comp_appLE, IsAffineOpen.fromSpec_app_self]
  simp only [Category.assoc, Scheme.Hom.map_appLE_assoc]
  change (Scheme.ΓSpecIso _).inv ≫ (Spec.map g).appTop ≫ _ = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]; simp
/-- Coordinated changes of the two rings carry the integral closure through them. -/
def closureRingEquiv {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra B D] (e : A ≃+* B) (v : C ≃+* D)
    (h : v.toRingHom.comp (algebraMap A C) = (algebraMap B D).comp e.toRingHom) :
    integralClosure A C ≃+* integralClosure B D := by
  letI : Algebra A D := (v.toRingHom.comp (algebraMap A C)).toAlgebra
  let w : C ≃ₐ[A] D := AlgEquiv.ofRingEquiv (f := v) (by intro; rfl)
  have H (c : C) : _root_.IsIntegral A c ↔ _root_.IsIntegral B (v c) :=
    (isIntegral_algEquiv w).symm.trans (e.isIntegral_iff h.symm (v c))
  exact v.restrict _ _ H
/-- The source sections on an open containing the whole image are the coefficient ring. -/
def sectionsAtPoint (f : Spec (.of K) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Γ(Spec (.of K), f ⁻¹ᵁ U) ≃+* K :=
  (((Spec (.of K)).presheaf.mapIso (eqToIso (top_unique h).symm).op) ≪≫
    Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
/-- Presentation of the ring on the inverse image of an affine open in a normalization. -/
def normalizationSectionEquiv (f : Spec (.of K) ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (U : Y.Opens) (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) {B : Type u} [CommRing B]
    [Algebra B K] (e : Γ(Y,U) ≃+* B)
    (he : evaluateSections f U h = (algebraMap B K).comp e.toRingHom) :
    Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) ≃+* integralClosure B K := by
  letI := (f.app U).hom.toAlgebra
  let v := sectionsAtPoint f U h
  have H : v.toRingHom.comp (algebraMap Γ(Y,U) Γ(Spec (.of K), f ⁻¹ᵁ U)) =
      (algebraMap B K).comp e.toRingHom := he
  exact (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.trans (closureRingEquiv e v H)
theorem normalizationSectionEquiv_scalar (f : Spec (.of K) ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (U : Y.Opens) (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) {B : Type u} [CommRing B]
    [Algebra B K] (e : Γ(Y,U) ≃+* B) (he) (x : Γ(Y,U)) :
    normalizationSectionEquiv f U hU h e he (f.fromNormalization.app U x) =
      algebraMap B (integralClosure B K) (e x) := by
  let := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU]
  change closureRingEquiv e (sectionsAtPoint f U h) he ((f.normalizationObjIso hU).hom
    ((f.normalizationObjIso hU).inv (algebraMap _ _ x))) = _
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  exact Subtype.ext (DFunLike.congr_fun he x)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
