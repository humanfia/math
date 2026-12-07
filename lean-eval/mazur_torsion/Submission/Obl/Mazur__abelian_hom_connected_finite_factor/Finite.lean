import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Noetherian.Basic
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option backward.isDefEq.respectTransparency false
theorem finite_fromNormalization_of_affine_domain
    (H : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra ℚ A] [Algebra A C]
      [Algebra.FiniteType ℚ A] [Algebra.FiniteType A C] [IsDomain C],
      Module.Finite A (integralClosure A C))
    {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) [IsProper f]
    (g : Y ⟶ Spec (.of ℚ)) [LocallyOfFiniteType g] : IsFinite f.fromNormalization := by
  constructor
  intro U hU
  let φ := Spec.preimage (hU.fromSpec ≫ g)
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType ℚ Γ(Y, U) := by
    change φ.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [Spec.map_preimage]
    infer_instance
  have := Algebra.FiniteType.isNoetherianRing ℚ Γ(Y, U)
  let := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU]
  apply (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr
  apply RingHom.finite_algebraMap.mpr
  by_cases hne : Nonempty (f ⁻¹ᵁ U)
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have := AlgebraicGeometry.IsIntegral.component_integral (X := X) V
    let := (f.appLE U V hVU).hom.toAlgebra
    have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV hVU
    let r : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Γ(X, V) :=
      { (X.presheaf.map (homOfLE hVU).op).hom with commutes' := fun _ => rfl }
    have hr : Function.Injective r := map_injective_of_isIntegral X (homOfLE hVU)
    have := H Γ(Y, U) Γ(X, V)
    exact Module.Finite.of_injective r.mapIntegralClosure.toLinearMap
      fun a b hab => Subtype.ext (hr (congrArg Subtype.val hab))
  · have he : f ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun x hx => (hne ⟨⟨x, hx⟩⟩).elim
    have : Subsingleton Γ(X, f ⁻¹ᵁ U) := by rw [he]; infer_instance
    infer_instance
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
