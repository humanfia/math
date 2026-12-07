import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiniteSectionAlgebra
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ReciprocalSections
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
import Mathlib.AlgebraicGeometry.Morphisms.Proper
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace FrameSections Polynomial
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.CurvePicardDiagonal
open scoped Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsProper p]
theorem iso_subscheme_affine (I : X.IdealSheafData) (U : X.affineOpens)
    (h : (I.support : Set X) ⊆ U.val) : IsIso (I.subschemeCover.f U) := by
  apply isIso_iff_isOpenImmersion_and_epi_base _ |>.mpr
  refine ⟨inferInstance, (TopCat.epi_iff_surjective _).mpr fun z => ?_⟩
  change z ∈ (I.subschemeCover.f U).opensRange
  rw [I.opensRange_subschemeCover_map]
  apply h
  rw [← I.range_subschemeι]
  exact ⟨z,rfl⟩
theorem finite_affine (I : X.IdealSheafData) (U : X.affineOpens)
    (h : (I.support : Set X) ⊆ U.val) :
    letI := openScalars p U.val
    Module.Finite R (Γ(X,U.val) ⧸ I.ideal U) := by
  let := openScalars p U.val
  let Q := Γ(X,U.val) ⧸ I.ideal U
  let v := Spec.map (CommRingCat.ofHom (algebraMap R Q))
  have hi := iso_subscheme_affine I U h
  have he : (I.subschemeCover.f U ≫ I.subschemeι) ≫ p = v := by
    rw [I.subschemeCover_map_subschemeι,I.glueDataObjι_ι,Category.assoc,fromSpec_over_base p U.prop, ← Spec.map_comp]
    rfl
  have : IsProper v := he ▸ (inferInstance : IsProper ((I.subschemeCover.f U ≫ I.subschemeι) ≫ p))
  have : IsFinite v := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)
variable (A : PencilChart p) {e : Frames X} (s : sections e⁻¹ ⊤)
    (h : ((ideal s).support : Set X) ⊆ A.U)
include h
theorem projective_zero_algebra :
    letI := openScalars p A.U
    Module.Projective R (Γ(X,A.U) ⧸ idealAt s A.U) := by
  let := openScalars p A.U
  let := sectionScalars p e A.U
  let := parameterAlgebra p A.a
  have : IsScalarTower R R[X] Γ(X,A.U) := IsScalarTower.of_algebraMap_eq
    fun r => (aeval_C (x := A.a) r).symm
  have := A.projective
  have := Module.Projective.trans R R[X] Γ(X,A.U)
  have : IsScalarTower R Γ(X,A.U) (sections e A.U) := IsScalarTower.of_compHom ..
  let f := pairing s A.U
  have : Module.Finite R (Γ(X,A.U) ⧸ f.range) := finite_affine p (ideal s) ⟨_,A.affine⟩ h
  obtain ⟨g,hg⟩ := FiniteSectionAlgebra.split_evaluation (R := R) A.a f (fun u v => by
    apply Subtype.ext
    funext z
    change germs _ (f u) z * v.val z = germs _ (f v) z * u.val z
    rw [show f = pairing s A.U from rfl,germ_pairing,germ_pairing]
    ring) (polynomial_finite_projective p e A).2
  exact FiniteSectionAlgebra.projective_quotient f g hg
theorem regular_zero_section : ∀ x : X, IsLeftRegular (s.val ⟨x,trivial⟩) := by
  let := openScalars p A.U
  let := parameterAlgebra p A.a
  have := A.projective
  have : Module.Finite R (Γ(X,A.U) ⧸ idealAt s A.U) := finite_affine p (ideal s) ⟨_,A.affine⟩ h
  obtain ⟨F,hF,t,ht⟩ := FiniteSectionAlgebra.monic_mem (R := R) A.a (idealAt s A.U)
  have hr : IsRegular (aeval A.a F) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y he
    apply Module.Flat.isSMulRegular_of_isRegular (M := Γ(X,A.U)) hF.isRegular
    exact he
  intro x
  by_cases hx : x ∈ A.U
  · let z : A.U := ⟨x,hx⟩
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
    have := A.affine.isLocalization_stalk z
    have := IsLocalization.flat (X.presheaf.stalk z.val) (A.affine.primeIdealOf z).asIdeal.primeCompl
    have hg : IsLeftRegular (germs A.U (aeval A.a F) z) := by
      intro v w hvw
      apply Module.Flat.isSMulRegular_of_isRegular (M := X.presheaf.stalk z.val) hr
      exact hvw
    rw [← ht,germ_pairing] at hg
    exact hg.of_mul
  · have hs : IsUnit (s.val ⟨x,trivial⟩) := by
      rw [← Ideal.span_singleton_eq_top, ← stalk_span]
      exact stalkIdeal_eq_top (fun z => hx (h z))
    exact hs.isRegular.left
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
