import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenSections
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory Opposite
open Submission.Lib.CurvePicard
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {X Y : Scheme.{u}} (p : Y ⟶ X) (e : Frames X) {U : X.Opens}
/-- A map from an invertible module gives the scalar extension to an affine
line bundle when its images generate each fiber. -/
theorem baseChange_of_generators {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] [Algebra R Γ(X,U)] [Module R (sections e U)]
    [IsScalarTower R Γ(X,U) (sections e U)]
    (hU : IsAffineOpen U) (g : M →ₗ[R] sections e U)
    (gen : ∀ x : U, ∃ s : M, IsUnit ((g s).val x)) :
    IsBaseChange Γ(X,U) g := by
  let L := sections e U
  let h := g.liftBaseChange Γ(X,U)
  have eval (s : M) : h (1 ⊗ₜ s) = g s := by simp [h]
  have he : LinearMap.range (L.subtype.comp h) = L := by
    apply eq_sections_on_affine _ hU
    · rintro v ⟨w,rfl⟩
      exact (h w).prop
    · intro x
      obtain ⟨s,hs⟩ := gen x
      refine ⟨⟨(g s).val, ⟨1 ⊗ₜ s, congrArg Subtype.val (eval s)⟩⟩, ?_⟩
      exact hs
  have surj : Function.Surjective h := by
    intro s
    obtain ⟨w,hw⟩ : s.val ∈ LinearMap.range (L.subtype.comp h) := by rw [he]; exact s.prop
    exact ⟨w, Subtype.ext hw⟩
  have := invertible_sections_affine e hU
  apply IsBaseChange.of_equiv (LinearEquiv.ofBijective h (Module.Invertible.bijective_of_surjective surj)) eval
/-- Extension of scalars of a line bundle on an affine scheme, using its actual
pullback in the Picard functor. -/
theorem isBaseChange_affine_open (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    letI := (p.app U).hom.toAlgebra
    letI := Module.compHom (sections (pullFrames p e) (p ⁻¹ᵁ U)) (p.app U).hom
    letI : IsScalarTower Γ(X,U) Γ(Y,p ⁻¹ᵁ U) (sections (pullFrames p e) (p ⁻¹ᵁ U)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange Γ(Y,p ⁻¹ᵁ U) (show sections e U →ₗ[Γ(X,U)] sections (pullFrames p e) (p ⁻¹ᵁ U) from
      { toAddHom := (pullSections p e U).toAddHom
        map_smul' := (pullSections p e U).map_smulₛₗ }) := by
  let := (p.app U).hom.toAlgebra
  let := Module.compHom (sections (pullFrames p e) (p ⁻¹ᵁ U)) (p.app U).hom
  let : IsScalarTower Γ(X,U) Γ(Y,p ⁻¹ᵁ U) (sections (pullFrames p e) (p ⁻¹ᵁ U)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := invertible_sections_affine e hU
  apply baseChange_of_generators _ hV
  intro x
  obtain ⟨s,hs⟩ := exists_section_unit_affine e hU ⟨p x.val,x.prop⟩
  exact ⟨s,hs.map (p.stalkMap x.val).hom⟩
section Affine
variable {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (a : Frames (Spec R))
end Affine
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
