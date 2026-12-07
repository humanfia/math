import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.FiniteClosure
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
universe u
set_option backward.isDefEq.respectTransparency false
private theorem domain_tensor_chart {k L B : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing B] [IsDomain B] [Algebra k B] {X : Scheme.{u}} (g : X ⟶ Spec (.of k))
    [GeometricallyIntegral g] (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k B))) : IsDomain (L ⊗[k] B) := by
  let h := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let f := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let i := pullback.map h f h g (𝟙 _) j (𝟙 _) (by simp) (by simpa [f] using hj.symm)
  have : IsOpenImmersion i := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion (𝟙 _)) (inferInstance : IsOpenImmersion j) (by simp) (by simpa [f] using hj.symm)
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst h g)
  apply (affine_isIntegral_iff (.of (L ⊗[k] B))).mp
  exact isIntegral_of_isOpenImmersion ((pullbackSpecIso k L B).inv ≫ i)
/-- For a dominant proper map from a geometrically integral variety, the direct
image of its functions is a finite module on each affine open of the target. -/
theorem finite_app_of_proper {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsReduced Y] (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [GeometricallyIntegral (f ≫ g)] {U : Y.Opens} (hU : IsAffineOpen U) :
    (f.app U).hom.Finite := by
  let φ := Spec.preimage (hU.fromSpec ≫ g)
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(Y, U) := by
    change φ.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [Spec.map_preimage]
    infer_instance
  have := Algebra.FiniteType.isNoetherianRing k Γ(Y, U)
  let := (f.app U).hom.toAlgebra
  apply RingHom.finite_algebraMap.mpr
  by_cases h : Nonempty (f ⁻¹ᵁ U)
  · obtain ⟨x, hx⟩ := h
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have := GeometricallyIntegral.isIntegral_of_subsingleton (f ≫ g)
    have := IsIntegral.component_integral (X := X) V
    let := (f.appLE U V hVU).hom.toAlgebra
    let := ((f.appLE U V hVU).hom.comp φ.hom).toAlgebra
    have : IsScalarTower k Γ(Y, U) Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV hVU
    have := IsSchemeTheoreticallyDominant.of_isDominant f
    have hi := (map_injective_of_isIntegral X (homOfLE hVU)).comp (f.app_injective U)
    have : IsDomain (AlgebraicClosure k ⊗[k] Γ(X, V)) := by
      apply domain_tensor_chart (f ≫ g) hV.fromSpec
      change _ = Spec.map (φ ≫ f.appLE U V hVU)
      rw [Spec.map_comp, Spec.map_preimage, IsAffineOpen.SpecMap_appLE_fromSpec_assoc f hU hV]
    have := finite_integralClosure_of_geometric_domain k (AlgebraicClosure k) Γ(Y, U) Γ(X, V) hi
    let r : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Γ(X, V) :=
      { (X.presheaf.map (homOfLE hVU).op).hom with commutes' := fun _ => rfl }
    let s := r.codRestrict (integralClosure Γ(Y, U) Γ(X, V)) fun a =>
      (show _root_.IsIntegral Γ(Y, U) a from integral_app_of_universallyClosed f hU a).map r
    exact Module.Finite.of_injective s.toLinearMap fun a b hab =>
      map_injective_of_isIntegral X (homOfLE hVU) (congrArg Subtype.val hab)
  · have he : f ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun x hx => (h ⟨⟨x, hx⟩⟩).elim
    have : Subsingleton Γ(X, f ⁻¹ᵁ U) := by rw [he]; infer_instance
    infer_instance
/-- The Stein factor of a proper dominant map from a geometrically integral
variety is finite over its target. -/
theorem finite_fromNormalization {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsReduced Y] (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [GeometricallyIntegral (f ≫ g)] : IsFinite f.fromNormalization := by
  constructor
  intro U hU
  have := isoOnSections_toNormalization f (f.fromNormalization ⁻¹ᵁ U)
  apply (RingHom.finite_respectsIso.cancel_right_isIso (f.fromNormalization.app U)
    (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ U))).mp
  change ((f.toNormalization ≫ f.fromNormalization).app U).hom.Finite
  exact (congrArg (fun h : X ⟶ Y => (h.app U).hom.Finite) f.toNormalization_fromNormalization).mpr
    (finite_app_of_proper f g hU)
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
