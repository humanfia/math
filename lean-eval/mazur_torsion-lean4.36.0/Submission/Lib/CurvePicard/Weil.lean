import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Topology.KrullDimension
import Submission.Lib.CurvePicard.Cartier
namespace Submission.Lib.CurvePicard
open AlgebraicGeometry CategoryTheory Filter Topology TopologicalSpace Order
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X]
namespace CurveDivisors
abbrev Point (X : Scheme.{u}) [IsIntegral X] := {x : X // x ≠ genericPoint X}
variable (hd : ∀ p : Point X, IsDiscreteValuationRing (X.presheaf.stalk p.val))
include hd
theorem closed_point (p : Point X) : IsClosed ({p.val} : Set X) := by
  let := specializationOrder X
  have := hd p
  apply isClosed_of_closure_subset
  intro x hx
  have hl : x ≤ p.val := specializes_iff_mem_closure.mpr hx
  by_contra hn
  have hxne : x ≠ genericPoint X := by
    rintro rfl
    exact p.property (le_antisymm ((genericPoint_spec X).specializes (Set.mem_univ _)) hl)
  have := hd ⟨x, hxne⟩
  have hc₁ := Scheme.coheight_eq_one_of_isDiscreteValuationRing (X := X) (x := x)
  have hc₂ := Scheme.coheight_eq_one_of_isDiscreteValuationRing (X := X) (x := p.val)
  have he := coheight_strictAnti (lt_of_le_of_ne hl hn) (by simp [hc₂])
  simp [hc₁, hc₂] at he
theorem finite_closed [NoetherianSpace X] (Z : Set X) (hz : IsClosed Z)
    (hne : genericPoint X ∉ Z) : Z.Finite := by
  have : QuasiSober Z := hz.isClosedEmbedding_subtypeVal.quasiSober
  apply (NoetherianSpace.finite_coheight_one_of_closure_ne_univ (p := Z) (by
    rw [hz.closure_eq]
    exact fun h => hne (h ▸ Set.mem_univ _))).subset
  intro z h
  have := hd ⟨z, fun e => hne (e ▸ h)⟩
  exact ⟨h, Scheme.coheight_eq_one_of_isDiscreteValuationRing⟩
omit hd in
/-- Every nonzero rational function is a unit in the generic stalk. -/
theorem unit_at_generic (f : X.functionFieldˣ) :
    f ∈ (rationalUnit (genericPoint X)).range := by
  obtain ⟨U, _, s, hU, he, hu⟩ := exists_isUnit_germ_eq X f.val f.ne_zero
  have hxU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  refine ⟨Picard.unitGerm U _ hxU hu.unit, ?_⟩
  rw [rationalUnit_germ]
  exact Units.ext ((congrArg (X.germToFunctionField U) hu.unit_spec).trans he)
theorem finite_nonunit [NoetherianSpace X] (f : X.functionFieldˣ) :
    {x : X | f ∉ (rationalUnit x).range}.Finite :=
  finite_closed hd _ (isOpen_iff_mem_nhds.mpr (fun _ hx => eventually_unit hx)).isClosed_compl
    (by simpa using unit_at_generic f)
theorem eventually_avoid {S : Set X} (hS : S.Finite) (hη : genericPoint X ∉ S) (x : X) :
    ∀ᶠ y in 𝓝 x, y = x ∨ y ∉ S := by
  have hc : IsClosed (S \ {x}) := by
    have hf : (S \ {x}).Finite := hS.sdiff
    rw [← Set.biUnion_of_singleton (S \ {x})]
    exact hf.isClosed_biUnion fun z hz => closed_point hd ⟨z, fun e => hη (e ▸ hz.1)⟩
  filter_upwards [hc.isOpen_compl.mem_nhds (x := x) (by simp)] with y hy
  simpa [Set.mem_sdiff, or_comm, imp_iff_not_or] using hy
variable [IsLocallyNoetherian X]
theorem unit_iff_ord_zero (p : Point X) (f : X.functionFieldˣ) :
    f ∈ (rationalUnit p.val).range ↔ X.ord f.val p.val = 0 := by
  have := hd p
  constructor
  · rintro ⟨a, rfl⟩
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit a.isUnit
  · intro h
    obtain ⟨a, ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg f.val).mpr h.ge
    obtain ⟨b, hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg f.val⁻¹).mpr (by
      rw [Scheme.ord_inv, h, neg_zero])
    have hab : a * b = 1 := IsFractionRing.injective _ X.functionField (by
      rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ f.ne_zero])
    exact ⟨⟨a, b, hab, (mul_comm ..).trans hab⟩, Units.ext ha⟩
theorem exists_order_one (p : Point X) : ∃ f : X.functionFieldˣ, X.ord f.val p.val = 1 := by
  have := hd p
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk p.val)
  exact ⟨Units.mk0 _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero),
    Scheme.ord_algebraMap_irreducible ht⟩
abbrev Equations (X : Scheme.{u}) [IsIntegral X] :=
  LocalEquations.equations (fun x : X => (rationalUnit x).range)
/-- A tuple of Cartier equations has a well-defined order at each closed point.
Only finitely many orders can be nonzero. -/
theorem finite_order_support [NoetherianSpace X] (e : Equations X) :
    (Function.support fun p : Point X => X.ord (e.val p.val).val p.val).Finite := by
  let η := genericPoint X
  have hu : ∀ᶠ x in 𝓝 η, e.val x ∈ (rationalUnit x).range := by
    filter_upwards [e.property η, eventually_unit (unit_at_generic (e.val η))] with x h₁ h₂
    simpa only [div_mul_cancel] using (rationalUnit x).range.mul_mem h₁ h₂
  obtain ⟨U, hU, hoU, hη⟩ := mem_nhds_iff.mp hu
  have hfin := finite_closed hd Uᶜ hoU.isClosed_compl (Set.notMem_compl_iff.mpr hη)
  apply (hfin.preimage (f := fun p : Point X => p.val) Subtype.val_injective.injOn).subset
  exact fun p hp h => hp ((unit_iff_ord_zero hd p _).mp (hU h))
noncomputable def orders [NoetherianSpace X] (e : Equations X) : Point X →₀ ℤ :=
  Finsupp.ofSupportFinite _ (finite_order_support hd e)
theorem orders_apply [NoetherianSpace X] (e : Equations X) (p : Point X) :
    orders hd e p = X.ord (e.val p.val).val p.val := by
  exact congrFun Finsupp.ofSupportFinite_coe p
omit hd in
private theorem ord_div_units (x : X) (f g : X.functionFieldˣ) :
    X.ord (f / g).val x = X.ord f.val x - X.ord g.val x := by
  rw [Units.val_div_eq_div_val, Scheme.ord_div _ f.ne_zero g.ne_zero]
/-- The order coefficients characterize equality of two Cartier classes up to
the orders of one rational function. -/
theorem mk_eq_iff {e d : Equations X} :
    (QuotientGroup.mk e : Cartier.ClassGroup X) = QuotientGroup.mk d ↔
      ∃ f : X.functionFieldˣ, ∀ p : Point X,
        X.ord (e.val p.val).val p.val - X.ord (d.val p.val).val p.val = X.ord f.val p.val := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun p => ?_⟩
    have h := (unit_iff_ord_zero hd p _).mp (hf p.val)
    change X.ord (((e.val p.val / d.val p.val) / f).val) p.val = 0 at h
    simpa only [ord_div_units, sub_eq_zero] using h
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x => ?_⟩
    by_cases hx : x = genericPoint X
    · subst x
      exact unit_at_generic _
    · apply (unit_iff_ord_zero hd ⟨x, hx⟩ _).mpr
      change X.ord (((e.val x / d.val x) / f).val) x = 0
      simpa only [ord_div_units, sub_eq_zero] using hf ⟨x, hx⟩
private def equationAt (D : Point X →₀ ℤ) (x : X) : X.functionFieldˣ :=
  open Classical in if hx : x ≠ genericPoint X then
    (exists_order_one hd ⟨x, hx⟩).choose ^ D ⟨x, hx⟩ else 1
private theorem equationAt_off_support (D : Point X →₀ ℤ) {x : X}
    (hx : x ∉ Subtype.val '' (D.support : Set (Point X))) : equationAt hd D x = 1 := by
  classical
  by_cases hxη : x ≠ genericPoint X
  · rw [equationAt, dite_eq_left hxη, Finsupp.notMem_support_iff.mp
      (show (⟨x, hxη⟩ : Point X) ∉ D.support from fun h => hx ⟨_, h, rfl⟩), zpow_zero]
  · simp [equationAt, hxη]
/-- Choose a local uniformizer to lift any Weil divisor to Cartier equations. -/
def equationsOfDivisor [NoetherianSpace X] (D : Point X →₀ ℤ) : Equations X := by
  classical
  refine ⟨equationAt hd D, fun x => ?_⟩
  let S := Subtype.val '' (D.support : Set (Point X))
  have H : genericPoint X ∉ S := fun ⟨p, _, h⟩ => p.property h
  let f := equationAt hd D x
  filter_upwards [eventually_avoid hd (D.support.finite_toSet.image Subtype.val) H x,
    eventually_avoid hd (finite_nonunit hd f) (by simpa using unit_at_generic f) x] with y hD hf
  rcases eq_or_ne y x with rfl | hne
  · simp
  · change equationAt hd D y / f ∈ _
    rw [equationAt_off_support hd D (hD.resolve_left hne), one_div]
    exact (rationalUnit y).range.inv_mem (not_not.mp (hf.resolve_left hne))
theorem ord_equationsOfDivisor [NoetherianSpace X] (D : Point X →₀ ℤ) (p : Point X) :
    X.ord (((equationsOfDivisor hd D).val p.val).val) p.val = D p := by
  change X.ord (equationAt hd D p.val).val p.val = _
  rw [equationAt, dite_eq_left p.property, Units.val_zpow_eq_zpow_val, Scheme.ord_zpow,
    (exists_order_one hd p).choose_spec, mul_one]
variable [NoetherianSpace X]
/-- The line bundle class of a Weil divisor. -/
def lineClass : Multiplicative (Point X →₀ ℤ) →* Picard.Group X where
  toFun D := (Cartier.picardEquiv X).symm
    (QuotientGroup.mk (equationsOfDivisor hd D.toAdd))
  map_one' := by
    apply (Cartier.picardEquiv X).injective
    rw [(Cartier.picardEquiv X).map_one, MulEquiv.apply_symm_apply]
    apply (mk_eq_iff hd (d := 1)).mpr
    refine ⟨1, fun p => ?_⟩
    simp only [ord_equationsOfDivisor]
    change 0 - X.ord 1 p.val = X.ord 1 p.val
    simp
  map_mul' D E := by
    apply (Cartier.picardEquiv X).injective
    rw [(Cartier.picardEquiv X).map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply (mk_eq_iff hd (d := equationsOfDivisor hd D.toAdd * equationsOfDivisor hd E.toAdd)).mpr
    refine ⟨1, fun p => ?_⟩
    change X.ord ((equationsOfDivisor hd (D.toAdd + E.toAdd)).val p.val).val p.val -
      X.ord (((equationsOfDivisor hd D.toAdd).val p.val).val *
        ((equationsOfDivisor hd E.toAdd).val p.val).val) p.val = X.ord 1 p.val
    rw [Scheme.ord_mul ((equationsOfDivisor hd D.toAdd).val p.val).ne_zero
      ((equationsOfDivisor hd E.toAdd).val p.val).ne_zero]
    simp [ord_equationsOfDivisor]
theorem lineClass_eq_iff (D E : Point X →₀ ℤ) :
    lineClass hd (Multiplicative.ofAdd D) = lineClass hd (Multiplicative.ofAdd E) ↔
      ∃ f : X.functionFieldˣ, ∀ p : Point X, D p - E p = X.ord f.val p.val := by
  rw [← (Cartier.picardEquiv X).injective.eq_iff]
  change (Cartier.picardEquiv X) ((Cartier.picardEquiv X).symm _) =
    (Cartier.picardEquiv X) ((Cartier.picardEquiv X).symm _) ↔ _
  simp only [MulEquiv.apply_symm_apply, mk_eq_iff hd, ord_equationsOfDivisor]
  rfl
theorem lineClass_surjective : Function.Surjective (lineClass hd) := by
  intro L
  obtain ⟨e, he⟩ := QuotientGroup.mk'_surjective (LocalEquations.principal
    (fun x : X => (rationalUnit x).range)) ((Cartier.picardEquiv X) L)
  refine ⟨Multiplicative.ofAdd (orders hd e), (Cartier.picardEquiv X).injective ?_⟩
  change (Cartier.picardEquiv X) ((Cartier.picardEquiv X).symm _) = _
  rw [MulEquiv.apply_symm_apply, ← he]
  apply (mk_eq_iff hd).mpr
  exact ⟨1, fun p => by simp [ord_equationsOfDivisor, orders_apply]⟩
end CurveDivisors
end
end Submission.Lib.CurvePicard
