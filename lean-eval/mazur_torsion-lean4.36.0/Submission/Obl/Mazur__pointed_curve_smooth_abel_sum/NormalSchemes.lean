import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.RationalFunctions
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.SmoothNormal
import Submission.Lib.CuspidalDivisorCriterion.DivisorConstant
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{u}} {k : Type u} [Field k]
private theorem smooth_stalk_normal [IsIntegral X] (g : X ⟶ Spec (.of k)) [Smooth g] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have := IsIntegral.component_integral (X := X) U
  let φ := Spec.preimage (hU.fromSpec ≫ g)
  let := φ.hom.toAlgebra
  have : Algebra.Smooth k Γ(X, U) := by
    change φ.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [Spec.map_preimage]
    infer_instance
  have := integrallyClosed_of_smooth k Γ(X, U)
  let z : U := ⟨x, hx⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  have := hU.isLocalization_stalk z
  exact isIntegrallyClosed_of_isLocalization (X.presheaf.stalk z) _
    (hU.primeIdealOf z).asIdeal.primeCompl_le_nonZeroDivisors
private theorem smooth_global_normal [IsIntegral X] (g : X ⟶ Spec (.of k)) [Smooth g] :
    IsIntegrallyClosedIn Γ(X, ⊤) X.functionField := by
  have := LocallyOfFiniteType.jacobsonSpace g
  refine isIntegrallyClosedIn_iff.mpr ⟨X.germToFunctionField_injective ⊤, fun {w} hw => ?_⟩
  apply Submission.Lib.CuspidalDivisorCriterion.global_of_regular_closed w
  intro x _
  have := smooth_stalk_normal g x
  let z : (⊤ : X.Opens) := ⟨x, trivial⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  have := functionField_isScalarTower X ⊤ z
  exact (isIntegrallyClosed_iff X.functionField).mp (smooth_stalk_normal g z)
    (hw.tower_top (A := X.presheaf.stalk z))
private theorem normal_on_image [IsIntegral X] [IsIntegral Y] (i : X ⟶ Y)
    [IsOpenImmersion i] [IsDominant i] [Nonempty (i ''ᵁ ⊤)]
    (h : IsIntegrallyClosedIn Γ(X, ⊤) X.functionField) :
    IsIntegrallyClosedIn Γ(Y, i ''ᵁ ⊤) Y.functionField := by
  let U := i ''ᵁ ⊤
  let e := i.appIso ⊤
  let := e.hom.hom.toAlgebra
  let := ((X.germToFunctionField ⊤).hom.comp e.hom.hom).toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, ⊤) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have he : e.hom ≫ X.germToFunctionField ⊤ = Y.germToFunctionField U ≫ pullFunction i := by
    rw [Scheme.Hom.appIso_hom']
    apply appLE_germ
  let a : Y.functionField →ₐ[Γ(Y, U)] X.functionField :=
    { (pullFunction i).hom with commutes' := fun r => (congrArg (fun m : Γ(Y, U) ⟶ _ => m r) he).symm }
  refine isIntegrallyClosedIn_iff.mpr ⟨Y.germToFunctionField_injective U, fun {w} hw => ?_⟩
  obtain ⟨b, hb⟩ := (isIntegrallyClosedIn_iff.mp h).2 ((hw.map a).tower_top (A := Γ(X, ⊤)))
  refine ⟨e.inv b, a.injective ?_⟩
  change a (algebraMap Γ(Y, U) Y.functionField (e.inv b)) = a w
  rw [a.commutes, ← hb]
  change X.germToFunctionField ⊤ (e.hom (e.inv b)) = _
  simp
  rfl
/-- On a smooth integral variety, every rational function integral over
the functions on a nonempty open is regular there. -/
theorem smooth_sections_normal_in [IsIntegral X] (g : X ⟶ Spec (.of k)) [Smooth g]
    (U : X.Opens) [hU : Nonempty U] : IsIntegrallyClosedIn Γ(X, U) X.functionField := by
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨hU.some.1, hU.some.2⟩)
  have : Nonempty (U.ι ''ᵁ ⊤) := by rw [Scheme.Opens.ι_image_top]; exact hU
  have H := normal_on_image U.ι (smooth_global_normal (U.ι ≫ g))
  exact (congrArg (fun W : X.Opens => ∀ [Nonempty W], IsIntegrallyClosedIn Γ(X, W) X.functionField)
    U.ι_image_top).mp (fun [_] => H)
theorem smooth_sections_normal [IsIntegral X] (g : X ⟶ Spec (.of k)) [Smooth g]
    (U : X.Opens) [Nonempty U] : IsIntegrallyClosed Γ(X, U) := by
  have := smooth_sections_normal_in g U
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn _ X.functionField
/-- A finite dominant map of degree one to a normal integral scheme is an isomorphism. -/
theorem isIso_of_genericDegree_one [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsFinite f] [IsDominant f] (hd : genericDegree f = 1)
    (h : ∀ (U : Y.Opens) [Nonempty U], IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    IsIso f := by
  let := (pullFunction f).hom.toAlgebra
  have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (show Module.finrank Y.functionField X.functionField = 1 from hd)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro y
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  have := preimage_nonempty f U
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  refine ⟨U, hy, (isIso_morphismRestrict_iff_isIso_app f hU).mpr ?_⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨f.app_injective U, fun b => ?_⟩
  let := (f.app U).hom.toAlgebra
  let := ((X.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (germ_pullFunction f U).symm)
  obtain ⟨w, hw⟩ := hbij.surjective (algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField b)
  have hb : _root_.IsIntegral Γ(Y, U) b := (f.finite_app U hU).to_isIntegral b
  have hw' : _root_.IsIntegral Γ(Y, U) w := by
    apply _root_.IsIntegral.tower_bot (algebraMap Y.functionField X.functionField).injective
    rw [hw]
    exact hb.map (IsScalarTower.toAlgHom Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField)
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff Y.functionField).mp (h U hU) hw'
  refine ⟨r, X.germToFunctionField_injective _ ?_⟩
  change algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField (algebraMap Γ(Y, U) _ r) = _
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply Γ(Y, U) Y.functionField,
    hr, hw]
  rfl
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
