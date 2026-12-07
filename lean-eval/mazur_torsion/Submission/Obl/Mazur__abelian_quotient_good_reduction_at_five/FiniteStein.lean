import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.DvrNormalization
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
/-! Adapted from o035/x0177, commit da70c85, FiniteStein.lean.
 Finiteness of the integral part of the Stein factorization over a DVR. -/
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory
universe u
set_option backward.isDefEq.respectTransparency false
/-- For a finite type map from an integral scheme flat over a characteristic-zero DVR
to a finite type scheme over the DVR, the relative normalization is finite. -/
theorem finite_fromNormalization_over_dvr (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [LocallyOfFiniteType f]
    (g : Y ⟶ Spec (.of R)) [LocallyOfFiniteType g] [Flat (f ≫ g)] : IsFinite f.fromNormalization := by
  constructor
  intro U hU
  let A := Γ(Y, U)
  let φ := Spec.preimage (hU.fromSpec ≫ g)
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType R A := by
    change φ.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [Spec.map_preimage]
    infer_instance
  have := Algebra.FiniteType.isNoetherianRing R A
  let := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU]
  apply (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr
  apply RingHom.finite_algebraMap.mpr
  by_cases hne : Nonempty (f ⁻¹ᵁ U)
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    let B := Γ(X, V)
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have : IsDomain B := AlgebraicGeometry.IsIntegral.component_integral V
    let ψ := f.appLE U V hVU
    let := ψ.hom.toAlgebra
    have : Algebra.FiniteType A B := f.finiteType_appLE hU hV hVU
    have hflat : Flat (Spec.map (φ ≫ ψ)) := by
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec]
      change Flat ((hV.fromSpec ≫ f) ≫ g)
      rw [Category.assoc]
      infer_instance
    have hφψ : (ψ.hom.comp φ.hom).Flat :=
      (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat
    let := (ψ.hom.comp φ.hom).toAlgebra
    have : Module.Flat R B := hφψ
    have hi : Function.Injective (algebraMap R B) := FaithfulSMul.algebraMap_injective R B
    have := finite_integralClosure_of_finiteType_dvr R A B hi
    let ρ : Γ(X, f ⁻¹ᵁ U) →ₐ[A] B :=
      { (X.presheaf.map (homOfLE hVU).op).hom with commutes' := fun _ => rfl }
    have hρ := map_injective_of_isIntegral X (homOfLE hVU)
    exact Module.Finite.of_injective ρ.mapIntegralClosure.toLinearMap
      fun a b e => Subtype.ext (hρ (congrArg Subtype.val e))
  · have he : f ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun x hx => (hne ⟨⟨x, hx⟩⟩).elim
    have : Subsingleton Γ(X, f ⁻¹ᵁ U) := by rw [he]; infer_instance
    infer_instance
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
