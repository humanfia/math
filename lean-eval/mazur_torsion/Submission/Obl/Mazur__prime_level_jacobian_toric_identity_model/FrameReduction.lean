import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FramePowers
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionSquare
import Mathlib.RingTheory.TensorProduct.Quotient
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameReduction
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Submission.Lib.FiniteProjectiveLineFiber
open TensorProduct
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {R : Type u} [CommRing R]
/-- Under scalar extension to a principal quotient, every section lifts and vanishing
after extension means divisibility by the generator in the original module. -/
theorem quotient_criterion {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (I : Ideal R) (π : R) (hi : I = Ideal.span {π}) [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]
    (f : M →ₗ[R] N) (hf : IsBaseChange (R ⧸ I) f) :
    Function.Surjective f ∧ ∀ s : M, f s = 0 ↔ ∃ z : M, s = π • z := by
  let E := quotTensorEquivQuotSMul M I
  have he (s : M) : E (1 ⊗ₜ[R] s) = (I • (⊤ : Submodule R M)).mkQ s := quotTensorEquivQuotSMul_mk_one_tmul ..
  have hnat (s : M) : hf.equiv (1 ⊗ₜ[R] s) = f s := by simp [hf.equiv_tmul]
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := hf.equiv.surjective y
    obtain ⟨s,hs⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective (E z)
    have h : (1 ⊗ₜ[R] s) = z := E.injective ((he s).trans hs)
    exact ⟨s,(hnat s).symm.trans (congrArg hf.equiv h)⟩
  · intro s
    rw [← hnat, hf.equiv.map_eq_zero_iff, ← E.map_eq_zero_iff, he, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      hi, Submodule.ideal_span_singleton_smul]
    exact ⟨fun ⟨v,_,hv⟩ ↦ ⟨v,hv.symm⟩,fun ⟨v,hv⟩ ↦ ⟨v,Submodule.mem_top,hv.symm⟩⟩
variable [IsLocalRing R] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of R))
    (v : Y ⟶ Spec (.of (ResidueField R))) (f : Y ⟶ X)
    (H : IsPullback f v p (baseMap R (ResidueField R)))
include H
/-- Reduction on an affine open of the curve. -/
theorem affine_criterion (e : Frames X) {U : X.Opens} (hU : IsAffineOpen U)
    (π : R) (hi : maximalIdeal R = Ideal.span {π}) :
    letI := sectionScalars p e U
    Function.Surjective (pullSections f e U) ∧ ∀ s : sections e U,
      pullSections f e U s = 0 ↔ ∃ z : sections e U, s = π • z := by
  let := sectionScalars p e U
  let : Module (R ⧸ maximalIdeal R) (sections (pullFrames f e) (f ⁻¹ᵁ U)) :=
    sectionScalars v (pullFrames f e) (f ⁻¹ᵁ U)
  let := pullSectionScalars (R := R) v f e U
  let : IsScalarTower R (R ⧸ maximalIdeal R) (sections (pullFrames f e) (f ⁻¹ᵁ U)) := IsScalarTower.of_compHom ..
  exact quotient_criterion (maximalIdeal R) π hi (sectionMapOver p v f H.w e U)
    (isBaseChange_sectionMapOver p v f H e hU)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameReduction
