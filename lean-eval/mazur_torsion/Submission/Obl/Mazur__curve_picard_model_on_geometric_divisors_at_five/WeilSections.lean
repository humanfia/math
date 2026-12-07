import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RationalSections
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
  (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
  (D : Point X →₀ ℤ)
def weilFrames : Frames X := (QuotientGroup.mk'_surjective _ (lineClass hd (.ofAdd D))).choose
theorem weilFrames_class : (QuotientGroup.mk (weilFrames hd D) : Picard.Group X) =
    lineClass hd (.ofAdd D) := (QuotientGroup.mk'_surjective _ (lineClass hd (.ofAdd D))).choose_spec
private theorem exists_scale : ∃ c : X.functionFieldˣ, ∀ x : Point X,
    X.ord (gauge x.val ((weilFrames hd D).val x.val)).val x.val = D x + X.ord c.val x.val := by
  let e := weilFrames hd D
  let d : Equations X := LocalEquations.pullEquations (H := fun x : X => (rationalUnit x).range) id continuous_id (Cartier.genericValue X)
    (fun x a (h : a ∈ Picard.regularAt X x) => ⟨_,(Cartier.genericValue_eq h).symm⟩) e
  have h := congrArg (Cartier.picardEquiv X) (weilFrames_class hd D)
  change QuotientGroup.mk d = (Cartier.picardEquiv X) ((Cartier.picardEquiv X).symm _) at h
  rw [MulEquiv.apply_symm_apply, mk_eq_iff hd] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x => ?_⟩
  have hv := hc x
  rw [ord_equationsOfDivisor] at hv
  change X.ord (Cartier.genericValue X (e.val x.val)).val x.val - D x = _ at hv
  change X.ord ((Cartier.genericValue X (e.val x.val)) / rationalUnit x.val (e.val x.val x.val)).val x.val = _
  rw [Units.val_div_eq_div_val,Scheme.ord_div _ (Units.ne_zero _) (Units.ne_zero _),
    show X.ord (rationalUnit x.val (e.val x.val x.val)).val x.val = 0 from
      Scheme.ord_algebraMap_eq_zero_of_isUnit (e.val x.val x.val).isUnit,sub_zero]
  omega
def weilScale : X.functionFieldˣ := (exists_scale hd D).choose
theorem gauge_order (x : Point X) :
    X.ord (gauge x.val ((weilFrames hd D).val x.val)).val x.val = D x + X.ord (weilScale hd D).val x.val :=
  (exists_scale hd D).choose_spec x
variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
def functionModule : ModuleCat k :=
  letI := functionScalars p
  ModuleCat.of k X.functionField
def weilMap (U : X.Opens) [Nonempty U] : overSections p (weilFrames hd D) U →ₗ[k] functionModule p :=
  letI := functionScalars p
  (weilScale hd D)⁻¹.val • rationalMap (weilFrames hd D) p U
def weilSpace (U : X.Opens) [Nonempty U] : Submodule k (functionModule p) := (weilMap hd D p U).range
def weilEquiv (U : X.Opens) [Nonempty U] :
    overSections p (weilFrames hd D) U ≃ₗ[k] weilSpace hd D p U :=
  LinearEquiv.ofInjective _ (fun _ _ h => rationalMap_injective _ p U <|
    (weilScale hd D)⁻¹.isUnit.mul_right_inj.mp h)
omit [NoetherianSpace X] in
private theorem exists_stalk_iff {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (z : X.functionField) (hz : z ≠ 0) (g : X.functionFieldˣ) :
    (∃ t, stalkRat x t * g.val = z) ↔ X.ord g.val x ≤ X.ord z x := by
  simp_rw [← eq_div_iff g.ne_zero]
  rw [Scheme.exists_algebraMap_eq_iff_ord_nonneg,Scheme.ord_div _ hz g.ne_zero]
  omega
theorem mem_weilSpace (U : X.Opens) [Nonempty U] (z : X.functionField) :
    z ∈ weilSpace hd D p U ↔ z = 0 ∨ ∀ x : Point X, x.val ∈ U → D x ≤ X.ord z x.val := by
  classical
  let := functionScalars p
  let e := weilFrames hd D
  let c := weilScale hd D
  by_cases hz : z = 0
  · subst z
    exact ⟨fun _ => Or.inl rfl,fun _ => (weilSpace hd D p U).zero_mem⟩
  have he : z ∈ weilSpace hd D p U ↔ c.val * z ∈ (rationalMap e p U).range := by
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨s,?_⟩
      change c⁻¹.val * rationalMap e p U s = z at hs
      rw [← hs,← mul_assoc,Units.mul_inv,one_mul]
    · rintro ⟨s,hs⟩
      refine ⟨s,?_⟩
      change c⁻¹.val * rationalMap e p U s = z
      rw [hs,← mul_assoc,Units.inv_mul,one_mul]
  rw [he,mem_range_rationalMap,or_iff_right hz]
  have hz' := mul_ne_zero c.ne_zero hz
  constructor
  · intro h x hx
    have := hd x
    have v := (exists_stalk_iff _ hz' _).mp (h ⟨x.val,hx⟩)
    rw [gauge_order,Scheme.ord_mul c.ne_zero hz] at v
    change D x + X.ord c.val x.val ≤ X.ord c.val x.val + X.ord z x.val at v
    omega
  · intro h x
    by_cases hx : x.val = genericPoint X
    · generalize hg : gauge x.val (e.val x.val) = g
      have hs : Function.Surjective (stalkRat x.val) := by
        rw [hx]
        intro t
        obtain rfl | ht := eq_or_ne t 0
        · exact ⟨0,map_zero _⟩
        obtain ⟨u,hu⟩ := unit_at_generic (X := X) (Units.mk0 t ht)
        exact ⟨u.val,congrArg Units.val hu⟩
      obtain ⟨a,ha⟩ := hs (c.val * z / g.val)
      exact ⟨a,(eq_div_iff g.ne_zero).mp ha⟩
    · let y : Point X := ⟨x.val,hx⟩
      have := hd y
      apply (exists_stalk_iff _ hz' _).mpr
      rw [show X.ord (gauge x.val (e.val x.val)).val x.val = _ from gauge_order hd D y,
        Scheme.ord_mul c.ne_zero hz]
      have := h y x.prop
      change D y ≤ X.ord z x.val at this
      change D y + X.ord c.val x.val ≤ X.ord c.val x.val + X.ord z x.val
      omega
theorem le_weilSpace {E : Point X →₀ ℤ} {U V : X.Opens} [Nonempty U] [Nonempty V]
    (i : V ≤ U) (h : ∀ x : Point X, x.val ∈ V → E x ≤ D x) :
    weilSpace hd D p U ≤ weilSpace hd E p V := by
  intro z hz
  rw [mem_weilSpace] at hz ⊢
  exact hz.imp_right fun hz x hx => (h x hx).trans (hz x (i hx))
theorem exists_exact_order (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (x : Point X) (hx : x.val ∈ U) :
    ∃ z : weilSpace hd D p U, z.val ≠ 0 ∧ X.ord z.val x.val = D x := by
  let e := weilFrames hd D
  let c := weilScale hd D
  obtain ⟨s,hs⟩ := exists_section_unit_affine e hU ⟨x.val,hx⟩
  let z := weilEquiv hd D p U s
  let v : X.functionField := z.val
  have hz : c.val * v = stalkRat x.val (s.val ⟨x.val,hx⟩) * (gauge x.val (e.val x.val)).val := by
    rw [rational_value e s ⟨x.val,hx⟩]
    change c.val * (c⁻¹.val * _) = _
    rw [← mul_assoc,Units.mul_inv,one_mul]
    rfl
  have hn := (hs.map (stalkRat x.val)).ne_zero
  have hz' : v ≠ 0 := fun h => mul_ne_zero hn (gauge x.val (e.val x.val)).ne_zero (by simpa [h] using hz.symm)
  refine ⟨z,hz',?_⟩
  have h := congrArg (fun q : X.functionField => X.ord q x.val) hz
  rw [Scheme.ord_mul c.ne_zero hz',Scheme.ord_mul hn (Units.ne_zero _),
    Scheme.ord_algebraMap_eq_zero_of_isUnit hs,zero_add,gauge_order] at h
  change X.ord c.val x.val + X.ord v x.val = D x + X.ord c.val x.val at h
  change X.ord v x.val = D x
  omega
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
