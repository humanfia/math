import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CommonOpen
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PolarMap
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.OpenMaps
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.AbelDegreeSpecialization
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- A local homomorphism from a valuation ring into an overring in its
fraction field is an isomorphism onto the overring. -/
theorem bijective_of_local_overring {O B K : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing B]
    (f : O →+* B) [IsLocalHom f] (j : B →+* K) (hj : Function.Injective j)
    (w : j.comp f = algebraMap O K) : Function.Bijective f := by
  have eq (a : O) : j (f a) = algebraMap O K a := DFunLike.congr_fun w a
  refine ⟨Function.Injective.of_comp (f := j) (by
    change Function.Injective (j.comp f); rw [w]; exact IsFractionRing.injective O K), ?_⟩
  intro b
  by_cases hb : j b = 0
  · exact ⟨0, by apply hj; simpa using hb.symm⟩
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger O (j b)
  · exact ⟨a, hj ((eq a).trans ha)⟩
  · have hab : f a * b = 1 := hj (by rw [map_mul, eq, ha, inv_mul_cancel₀ hb, map_one])
    have hu := isUnit_of_map_unit f a (isUnit_iff_exists_inv.mpr ⟨b, hab⟩)
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨c, (hu.map f).mul_right_inj.mp (by rw [← map_mul, hc, map_one, hab])⟩
/-- Stalks above valuative points are unchanged by a birational morphism
of integral schemes. -/
theorem isIso_stalkMap_of_birational {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (p : Z ⟶ X) [IsDominant p] [IsIso (genericPullback p)] (z : Z)
    [ValuationRing (X.presheaf.stalk (p z))] : IsIso (p.stalkMap z) := by
  let e := asIso (genericPullback p)
  let l := algebraMap (Z.presheaf.stalk z) Z.functionField
  let j := e.inv.hom.comp l
  have w : j.comp (p.stalkMap z).hom = algebraMap _ X.functionField := by
    ext x
    change e.inv (l (p.stalkMap z x)) = _
    rw [← show genericPullback p (algebraMap _ X.functionField x) = l (p.stalkMap z x) from
      RingHom.congr_fun (genericPullback_stalk p z) x]
    exact congr($(e.hom_inv_id) (algebraMap _ X.functionField x))
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_of_local_overring (p.stalkMap z).hom j
      (e.inv.hom.injective.comp (IsFractionRing.injective _ _)) w)
/-- The generic value of a partial map presented on a dense open. -/
private theorem generic_openPart {S : Scheme.{u}} {U X Y : Over S}
    [IsIntegral U.left] [IsIntegral X.left]
    (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left] (r : U ⟶ Y) :
    Spec.map (genericPullback j.left) ≫ (openPart j r).fromFunctionField =
      U.left.fromSpecStalk (genericPoint U.left) ≫ r.left := by
  let η := genericPoint X.left
  have hη : η ∈ j.left.opensRange :=
    (genericPoint_specializes (j.left (genericPoint U.left))).mem_open j.left.opensRange.isOpen (Set.mem_range_self _)
  let a := (j.left.opensRange.fromSpecStalkOfMem η hη) ≫ j.left.isoOpensRange.inv
  have ha : a ≫ j.left = X.left.fromSpecStalk η := by simp [a]
  have eq : Spec.map (genericPullback j.left) ≫ a = U.left.fromSpecStalk (genericPoint U.left) := by
    apply (cancel_mono j.left).mp
    rw [Category.assoc, ha, genericPullback_fromSpecStalk]
  change Spec.map _ ≫ _ ≫ j.left.isoOpensRange.inv ≫ r.left = _
  simpa only [a, Category.assoc] using congrArg (· ≫ r.left) eq
/-- If the graph of a map on a dense open has a point over a valuation stalk,
the generic map extends near that point of the source. -/
theorem mem_domain_of_graph_center {S : Scheme.{u}} {U X Y : Over S}
    [IsIntegral U.left] [IsIntegral X.left] [LocallyOfFiniteType Y.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left] (r : U ⟶ Y)
    {Z : Scheme.{u}} [IsIntegral Z] (k : U.left ⟶ Z) [IsOpenImmersion k] [IsDominant k]
    (p : Z ⟶ X.left) (g : Z ⟶ Y.left) (hp : k ≫ p = j.left) (hg : k ≫ g = r.left)
    (hw : g ≫ Y.hom = p ≫ X.hom) (z : Z) [ValuationRing (X.left.presheaf.stalk (p z))] :
    p z ∈ (openPart j r).toRationalMap.domain := by
  have : IsDominant (k ≫ p) := hp ▸ ‹IsDominant j.left›
  have := IsDominant.of_comp k p
  have := CommonOpen.iso_field_of_open k
  have := CommonOpen.iso_field_of_open j.left
  have hkp : genericPullback j.left = genericPullback p ≫ genericPullback k := by
    simpa only [hp] using genericPullback_comp k p
  have : IsIso (genericPullback p ≫ genericPullback k) := hkp ▸ ‹IsIso (genericPullback j.left)›
  have := IsIso.of_isIso_comp_right (genericPullback p) (genericPullback k)
  let x := p z
  have := isIso_stalkMap_of_birational p z
  let d := Spec.map (inv (p.stalkMap z)) ≫ Z.fromSpecStalk z
  have hd : d ≫ p = X.left.fromSpecStalk x := by
    simp [d, x, ← Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hdg : (d ≫ g) ≫ Y.hom = X.left.fromSpecStalk x ≫ X.hom := by
    rw [Category.assoc, hw, ← Category.assoc, hd]
  let m := Scheme.PartialMap.ofFromSpecStalk X.hom Y.hom (d ≫ g) hdg
  have hx : x ∈ m.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  refine Scheme.RationalMap.mem_domain.mpr ⟨m, hx, ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  change m.fromFunctionField = (openPart j r).fromFunctionField
  rw [← PolarMap.fraction_partial m hx, Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
  apply (cancel_epi (Spec.map (genericPullback j.left))).mp
  rw [generic_openPart, hkp, Spec.map_comp]
  have hsq : Spec.map (genericPullback p) ≫ PolarMap.fractionMap x ≫ d =
      Z.fromSpecStalk (genericPoint Z) := by
    let l := CommRingCat.ofHom (algebraMap (X.left.presheaf.stalk x) X.left.functionField)
    let l' := CommRingCat.ofHom (algebraMap (Z.presheaf.stalk z) Z.functionField)
    have he : l ≫ genericPullback p = p.stalkMap z ≫ l' := CommRingCat.hom_ext (genericPullback_stalk p z)
    change Spec.map _ ≫ Spec.map l ≫ Spec.map (inv _) ≫ Z.fromSpecStalk z = _
    rw [← Spec.map_comp_assoc, he, Spec.map_comp_assoc, Spec.map_inv, IsIso.hom_inv_id_assoc]
    exact PolarMap.fractionMap_comp z
  simp only [Category.assoc, reassoc_of% hsq, reassoc_of% genericPullback_fromSpecStalk k, hg]
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
