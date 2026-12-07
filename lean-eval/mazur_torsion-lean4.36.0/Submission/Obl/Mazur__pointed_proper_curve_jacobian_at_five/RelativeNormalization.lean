import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.FiniteNormalization
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory
universe u
set_option backward.isDefEq.respectTransparency false
/-- Finiteness of relative normalization also when the source only lives over
the generic point of the DVR. -/
theorem finite_fromNormalization {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f]
    (g : Y ⟶ Spec (.of R)) [LocallyOfFiniteType g] [Flat (f ≫ g)] :
    IsFinite f.fromNormalization := by
  constructor
  intro U hU
  let t := Spec.preimage (hU.fromSpec ≫ g)
  let := t.hom.toAlgebra
  have : Algebra.FiniteType R Γ(Y,U) := by
    change t.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [Spec.map_preimage]
    infer_instance
  have := Algebra.FiniteType.isNoetherianRing R Γ(Y,U)
  let := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU]
  apply (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr
  apply RingHom.finite_algebraMap.mpr
  by_cases he : f ⁻¹ᵁ U = ⊥
  · have : Subsingleton Γ(X,f ⁻¹ᵁ U) := he ▸ inferInstanceAs (Subsingleton Γ(X,⊥))
    infer_instance
  obtain ⟨x,hx⟩ : ((f ⁻¹ᵁ U : X.Opens) : Set X).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun e ↦ he (SetLike.coe_injective e))
  obtain ⟨V,hV,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have := AlgebraicGeometry.IsIntegral.component_integral (X := X) V
  let s := f.appLE U V hVU
  let := s.hom.toAlgebra
  have : Algebra.FiniteType Γ(Y,U) Γ(X,V) := f.finiteType_appLE hU hV hVU
  have hflat : (t ≫ s).hom.Flat := by
    apply Flat.SpecMap_iff.mp
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
      hU.SpecMap_appLE_fromSpec f hV hVU, Category.assoc]
    infer_instance
  let h := (t ≫ s).hom
  let := h.toAlgebra
  have : Module.Flat R Γ(X,V) := hflat
  have hi : Function.Injective h := FaithfulSMul.algebraMap_injective R Γ(X,V)
  have := FiniteNormalization.finite_integralClosure R Γ(Y,U) Γ(X,V) hi
  let restrict : Γ(X,f ⁻¹ᵁ U) →ₐ[Γ(Y,U)] Γ(X,V) :=
    { (X.presheaf.map (homOfLE hVU).op).hom with commutes' _ := rfl }
  have hir : Function.Injective restrict := map_injective_of_isIntegral X (homOfLE hVU)
  exact Module.Finite.of_injective restrict.mapIntegralClosure.toLinearMap fun a b e ↦
    Subtype.ext (hir (congrArg Subtype.val e))
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
