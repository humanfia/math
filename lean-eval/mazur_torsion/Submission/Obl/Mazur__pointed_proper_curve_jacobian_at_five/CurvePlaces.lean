import Submission.Lib.CurvePicard.CurvePoints
import LeanPool.RiemannRochFunctionFields.Place
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.CurvePlaces
open AlgebraicGeometry CategoryTheory IsLocalRing WithZero
open Submission.Lib.CurvePicard
open FunctionField
universe u
noncomputable section
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
def scalar (s : X ⟶ Spec (.of k)) (p : X) : k →+* X.presheaf.stalk p :=
  (Spec.preimage (X.fromSpecStalk p ≫ s)).hom
omit [IsIntegral X] in
theorem spec_scalar (s : X ⟶ Spec (.of k)) (p : X) :
    Spec.map (CommRingCat.ofHom (scalar s p)) = X.fromSpecStalk p ≫ s :=
  Spec.map_preimage _
theorem scalar_to_functionField (s : X ⟶ Spec (.of k)) (p : X) :
    (algebraMap (X.presheaf.stalk p) X.functionField).comp (scalar s p) =
      scalar s (genericPoint X) := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_inj.mp
  change Spec.map (CommRingCat.ofHom (scalar s p) ≫ _) = _
  rw [Spec.map_comp, spec_scalar, ← Category.assoc, Spec.map_preimage]
  exact congrArg (· ≫ s) (X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes p))
variable (s : X ⟶ Spec (.of k)) [Algebra k X.functionField]
variable (hs : algebraMap k X.functionField = scalar s (genericPoint X))
/-- The discrete valuation attached to a non-generic point. -/
def localVal (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)] :=
  (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation X.functionField
/-- The coordinate-free function-field place associated to a curve point. The normalization
construction is adapted from LeanPool.RiemannRochFunctionFields, PlaceEquiv.lean. -/
def place (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)] :
    Place k X.functionField := by
  let q := localVal p
  have : q.IsRankOneDiscrete := inferInstanceAs
    (((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation X.functionField).IsRankOneDiscrete)
  have : q.IsNontrivial := inferInstanceAs
    (((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation X.functionField).IsNontrivial)
  refine ⟨q.valuationSubring, fun h => (Valuation.valuationSubring_eq_top_iff q).mp h ‹_›, ?_, ?_⟩
  · intro c
    rw [hs, ← scalar_to_functionField s p.val]
    exact (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation_le_one _
  · let e := Valuation.isEquiv_valuation_valuationSubring q
    exact ⟨e.orderMonoidIso₀.symm.trans (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q)⟩
/-- The ring of the place is exactly the image of the stalk in the function field. -/
theorem mem_place_iff (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)]
    (z : X.functionField) : z ∈ place s hs p ↔
      ∃ a, algebraMap (X.presheaf.stalk p.val) X.functionField a = z := by
  change localVal p z ≤ 1 ↔ _
  exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one, fun ⟨a, e⟩ =>
    e ▸ (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation_le_one a⟩
/-- Normalization of the value group gives the local DVR valuation. The uniqueness
of the order isomorphism is from LeanPool.RiemannRochFunctionFields, Place.lean.
The comparison proof adapts PlaceEquiv.lean in that project. -/
theorem place_valuation (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)]
    (z : X.functionField) : (place s hs p).valuation z = localVal p z := by
  let q := localVal p
  let V := q.valuationSubring
  have : q.IsRankOneDiscrete := inferInstanceAs
    (((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation X.functionField).IsRankOneDiscrete)
  let e := Valuation.isEquiv_valuation_valuationSubring q
  change (place s hs p).normalization (V.valuation.restrict z) = q z
  rw [orderMonoidIso_withZeroMulInt_unique (place s hs p).normalization
    (e.orderMonoidIso₀.symm.trans (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q))]
  change (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q) (e.orderMonoidIso₀.symm (V.valuation.restrict z)) = q z
  rw [show e.orderMonoidIso₀.symm (V.valuation.restrict z) = q.restrict z from
    e.orderMonoidIso₀.symm_apply_eq.mpr (e.orderMonoidIso₀_spec z).symm]
  apply Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
  exact (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk p.val)).valuation_surjective X.functionField
theorem valuation_eq_exp_neg_ord [IsLocallyNoetherian X] (p : CurveDivisors.Point X)
    [IsDiscreteValuationRing (X.presheaf.stalk p.val)] (z : X.functionFieldˣ) :
    (place s hs p).valuation z.val = exp (-X.ord z.val p.val) := by
  rw [place_valuation, exp_neg]
  apply inv_injective (G := ℤᵐ⁰)
  rw [inv_inv]
  rw [localVal, ← Ring.ordFrac_eq_valuation_inv (R := X.presheaf.stalk p.val)]
  exact (Scheme.ord_eq_iff Scheme.coheight_eq_one_of_isDiscreteValuationRing z.ne_zero).mp rfl
include hs in
/-- Extending the generic point along a place produces its center on a proper curve. -/
private theorem exists_center [IsProper s] (v : Place k X.functionField) :
    ∃ g : Spec (.of v.toValuationSubring) ⟶ X,
      Spec.map (CommRingCat.ofHom v.toValuationSubring.subtype) ≫ g =
        X.fromSpecStalk (genericPoint X) ∧
      g ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k v.toValuationSubring)) := by
  have h : UniversallyClosed s := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  let sq : ValuativeCommSq s := {
    R := v.toValuationSubring
    K := X.functionField
    i₁ := X.fromSpecStalk (genericPoint X)
    i₂ := Spec.map (CommRingCat.ofHom (algebraMap k v.toValuationSubring))
    commSq := ⟨by rw [← Spec.map_comp, ← spec_scalar, ← hs]; rfl⟩ }
  obtain ⟨g, h₁, h₂⟩ := (h.1 sq).exists_lift
  exact ⟨g, h₁, h₂⟩
/-- A valuation ring admits no proper local overring with the same fraction field. -/
private theorem surjective_of_dominates {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (V : ValuationSubring F) (j : O →+* V) [IsLocalHom j]
    (hj : V.subtype.comp j = algebraMap O F) : Function.Surjective j := by
  intro x
  have hj' (a : O) : (j a : F) = algebraMap O F a := RingHom.congr_fun hj a
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger O (x : F)
  · exact ⟨a, Subtype.ext ((hj' a).trans ha)⟩
  · by_cases h : (x : F) = 0
    · exact ⟨0, Subtype.ext (by simp [h])⟩
    have hax : j a * x = 1 := Subtype.ext (by
      change (j a : F) * x.val = 1
      rw [hj', ha, inv_mul_cancel₀ h])
    have hu := isUnit_of_map_unit j a (isUnit_iff_exists_inv.mpr ⟨x, hax⟩)
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨b, (hu.map j).mul_right_inj.mp (by rw [← map_mul, hb, map_one, hax])⟩
private theorem center_range {V : ValuationSubring X.functionField} (g : Spec (.of V) ⟶ X)
    (hg : Spec.map (CommRingCat.ofHom V.subtype) ≫ g = X.fromSpecStalk (genericPoint X))
    (x : X := g (closedPoint V)) (hx : g (closedPoint V) = x := by rfl)
    [ValuationRing (X.presheaf.stalk x)] (z : X.functionField) :
    z ∈ V ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = z := by
  subst x
  let j := (Scheme.stalkClosedPointTo g).hom
  have hj : V.subtype.comp j = algebraMap _ X.functionField := by
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_inj.mp
    apply (cancel_mono (X.fromSpecStalk _)).mp
    change (Spec.map (Scheme.stalkClosedPointTo g ≫ CommRingCat.ofHom V.subtype)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hg]
    exact (X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes _)).symm
  have hsurj := surjective_of_dominates V j hj
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := hsurj ⟨z, hz⟩
    exact ⟨a, (RingHom.congr_fun hj a).symm.trans (congrArg Subtype.val ha)⟩
  · rintro ⟨a, rfl⟩
    exact RingHom.congr_fun hj a ▸ (j a).property
variable [IsProper s]
private def centerMap (v : Place k X.functionField) := (exists_center s hs v).choose
private theorem centerMap_generic (v : Place k X.functionField) :
    Spec.map (CommRingCat.ofHom v.toValuationSubring.subtype) ≫ centerMap s hs v =
      X.fromSpecStalk (genericPoint X) := (exists_center s hs v).choose_spec.1
private theorem centerMap_over (v : Place k X.functionField) :
    centerMap s hs v ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k v.toValuationSubring)) :=
  (exists_center s hs v).choose_spec.2
private abbrev center (v : Place k X.functionField) : X := centerMap s hs v (closedPoint _)
private theorem center_ne_generic (v : Place k X.functionField) :
    center s hs v ≠ genericPoint X := by
  intro H
  apply v.ne_top
  apply top_unique
  intro z _
  have : ValuationRing (X.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (ValuationRing X.functionField)
  refine (center_range _ (centerMap_generic s hs v) (genericPoint X) H z).mpr ⟨z, ?_⟩
  change X.presheaf.stalkSpecializes (specializes_refl _) z = z
  rw [X.presheaf.stalkSpecializes_refl]
  rfl
/-- The isomorphism from the stalk to the underlying ring of its place. -/
def stalkEquiv (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)] :
    X.presheaf.stalk p.val ≃+* (place s hs p).toValuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring (A := X.presheaf.stalk p.val) (K := X.functionField)
omit [IsProper s] in
theorem stalkEquiv_scalar (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)] :
    (stalkEquiv s hs p).toRingHom.comp (scalar s p.val) = algebraMap k (place s hs p).toValuationSubring := by
  apply RingHom.ext
  intro c
  apply Subtype.ext
  exact (RingHom.congr_fun (scalar_to_functionField s p.val) c).trans (RingHom.congr_fun hs.symm c)
set_option backward.isDefEq.respectTransparency false in
private theorem center_place (p : CurveDivisors.Point X) [IsDiscreteValuationRing (X.presheaf.stalk p.val)] :
    center s hs (place s hs p) = p.val := by
  let v := place s hs p
  let e := stalkEquiv s hs p
  have : IsLocalHom e.toRingHom := ⟨fun a ha => isUnit_of_map_unit e a ha⟩
  let l := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk p.val
  let i := Spec.map (CommRingCat.ofHom v.toValuationSubring.subtype)
  have : IsSchemeTheoreticallyDominant i :=
    Lib.GroupHomExtension.generic_point_schematically_dense v.toValuationSubring X.functionField
  have h₁ : i ≫ l = X.fromSpecStalk (genericPoint X) := by
    dsimp only [i, l]
    rw [← Category.assoc, ← Spec.map_comp]
    exact X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes p.val)
  have h₂ : l ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k v.toValuationSubring)) := by
    rw [show l ≫ s = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk p.val ≫ s from Category.assoc ..,
      ← spec_scalar, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (stalkEquiv_scalar s hs p)
  have eq := ext_of_isDominant_of_isSeparated s ((centerMap_over s hs v).trans h₂.symm) i
    ((centerMap_generic s hs v).trans h₁.symm)
  change centerMap s hs v (closedPoint _) = p.val
  rw [eq]
  dsimp only [l]
  change X.fromSpecStalk p.val ((Spec.map (CommRingCat.ofHom e.toRingHom)) (closedPoint _)) = _
  rw [Spec_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint
/-- On a proper integral curve with DVR stalks away from its generic point,
the points of codimension one are precisely the places of its function field over the base field. -/
def placesEquiv (dvr : ∀ p : CurveDivisors.Point X, IsDiscreteValuationRing (X.presheaf.stalk p.val)) :
    CurveDivisors.Point X ≃ Place k X.functionField where
  toFun p := letI := dvr p; place s hs p
  invFun v := ⟨center s hs v, center_ne_generic s hs v⟩
  left_inv p := by let := dvr p; exact Subtype.ext (center_place s hs p)
  right_inv v := by
    let p : CurveDivisors.Point X := ⟨_, center_ne_generic s hs v⟩
    let := dvr p
    apply Place.ext
    ext z
    exact (mem_place_iff s hs p z).trans
      (center_range _ (centerMap_generic s hs v) p.val rfl z).symm
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.CurvePlaces
