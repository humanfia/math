import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CoordinateComparison
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameChange
import Submission.Lib.CurvePicard.Cartier
import Mathlib.AlgebraicGeometry.ValuativeCriterion
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.LinearSystems
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open CoordinateComparison
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}
abbrev Global (e : Frames X) := sections e ⊤
abbrev atStalk {e : Frames X} (s : Global e) (x : X) := s.val ⟨x, trivial⟩
abbrev inFrame {e : Frames X} (s : Global e) (x : X) :=
  atStalk s x * ↑(e.val x x)⁻¹
abbrev evalPoint {k : Type u} [Field k] {e : Frames X} (s : Global e) (P : Spec (.of k) ⟶ X) : k :=
  (Scheme.stalkClosedPointTo P).hom (atStalk s (P (closedPoint k)))
/-- The selected sections have no simultaneous zero. -/
def GeneratesAtStalks {e : Frames X} {ι : Type*} (s : ι → Global e) : Prop :=
  ∀ x : X, ∃ i, IsUnit (atStalk (s i) x)
variable [IsIntegral X]
private abbrev embed (x : X) := algebraMap (X.presheaf.stalk x) X.functionField
abbrev genericValue {e : Frames X} (s : Global e) : X.functionField :=
  embed (genericPoint X) (atStalk s (genericPoint X))
private theorem generic_from_frame {e : Frames X} (s : Global e) (x : X) :
    genericValue s = algebraMap (X.presheaf.stalk x) X.functionField (inFrame s x) *
      (Cartier.genericValue X (e.val x)).val := by
  obtain ⟨V, hx, hV, a, ha⟩ := s.prop ⟨x,trivial⟩
  have hη := (genericPoint_specializes x).mem_open V.isOpen hx
  have := show Nonempty V from ⟨⟨x,hx⟩⟩
  have eq (y : X) (hy : y ∈ V) :
      atStalk s y * ↑(e.val x y)⁻¹ = X.presheaf.germ V y hy a := ha ⟨y,hy⟩
  have h₁ := congrArg (embed (genericPoint X))
    (eq (genericPoint X) hη)
  have h₂ := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) (eq x hx)
  rw [X.algebraMap_germ_eq_germToFunctionField hη a] at h₁
  rw [X.algebraMap_germ_eq_germToFunctionField hx a] at h₂
  change _ = algebraMap (X.presheaf.stalk x) X.functionField
    (atStalk s x * ↑(e.val x x)⁻¹) * _
  rw [h₂, ← h₁, map_mul, mul_assoc]
  simp [Cartier.genericValue, rationalUnit, genericValue]
variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [UniversallyClosed p]
variable [Algebra k X.functionField]
/-- The structure on the function field is the one induced by the structural morphism. -/
def ScalarCompatible : Prop :=
  Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) =
    X.fromSpecStalk (genericPoint X) ≫ p
private theorem center (hp : ScalarCompatible p) (V : ValuationSubring X.functionField)
    (hV : ∀ a : k, algebraMap k X.functionField a ∈ V) :
    ∃ x : X, ∀ a : X.presheaf.stalk x, algebraMap _ X.functionField a ∈ V := by
  let f := (algebraMap k X.functionField).codRestrict V.toSubring hV
  let sq : ValuativeCommSq p := {
    R := V
    K := X.functionField
    i₁ := X.fromSpecStalk (genericPoint X)
    i₂ := Spec.map (CommRingCat.ofHom f)
    commSq := ⟨by rw [← Spec.map_comp]; exact hp.symm⟩ }
  have h : UniversallyClosed p := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨g, hg, -⟩ := (h.1 sq).exists_lift
  change Spec.map (CommRingCat.ofHom V.subtype) ≫ g = X.fromSpecStalk (genericPoint X) at hg
  let x := g (closedPoint V)
  let j := (Scheme.stalkClosedPointTo g).hom
  have hj : V.subtype.comp j = algebraMap (X.presheaf.stalk x) X.functionField := by
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_inj.mp
    apply (cancel_mono (X.fromSpecStalk x)).mp
    change (Spec.map (Scheme.stalkClosedPointTo g ≫ CommRingCat.ofHom V.subtype)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hg]
    exact (X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)).symm
  exact ⟨x, fun a ↦ RingHom.congr_fun hj a ▸ (j a).property⟩
theorem generates_of_stalks (hp : ScalarCompatible p) {e : Frames X} {ι τ : Type*}
    (s : ι → Global e) (f : τ → ι) (h : GeneratesAtStalks (s ∘ f)) :
    Generates (k := k) (fun i ↦ genericValue (s i)) f := by
  intro V hV
  obtain ⟨x, hx⟩ := center p hp V hV
  obtain ⟨i, hi⟩ := h x
  have hu : IsUnit (inFrame (s (f i)) x) := hi.mul (e.val x x)⁻¹.isUnit
  let u := hu.unit
  have he : (u : X.presheaf.stalk x) = inFrame (s (f i)) x := hu.unit_spec
  have hn := (hu.map (algebraMap _ X.functionField)).ne_zero
  refine ⟨i, ?_, ?_⟩
  · change genericValue (s (f i)) ≠ 0
    rw [generic_from_frame (s (f i)) x]
    exact mul_ne_zero hn (Units.ne_zero _)
  · intro j
    change genericValue (s j) / genericValue (s (f i)) ∈ V
    rw [generic_from_frame (s j) x, generic_from_frame (s (f i)) x, mul_div_mul_right _ _ (Units.ne_zero _)]
    convert hx (inFrame (s j) x * ↑u⁻¹) using 1
    rw [map_mul, div_eq_mul_inv, ← he]
    simp
private theorem homogeneous_eval_scale {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {a : MvPolynomial ι F} {d : ℕ} (ha : a.IsHomogeneous d) (t : E) (v : ι → E) :
    aeval (t • v) a = t^d * aeval v a := by
  simpa only [aeval_def, eval₂_eq_eval_map] using ((ha.map (algebraMap F E)).eval_smul t v)
private theorem specialization_relations {ι R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra k R] [Algebra k K] [Algebra k L] (emb : R →ₐ[k] K) (pt : R →ₐ[k] L)
    (hi : Function.Injective emb) (v : ι → R) (a : K) (b : L) (ha : a ≠ 0) :
    b • (pt ∘ v) ∈ zeroLocus L (relations (k := k) (a • (emb ∘ v))).toIdeal := by
  change (relations (k := k) (a • (emb ∘ v))).toIdeal ≤
    RingHom.ker (aeval (b • (pt ∘ v)) (R := k)).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨F, d, hd⟩, hF, rfl⟩
  change aeval (a • (emb ∘ v)) F = 0 at hF
  change aeval (b • (pt ∘ v)) F = 0
  change F.IsHomogeneous d at hd
  rw [homogeneous_eval_scale hd] at hF ⊢
  have h := (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ ha)
  have hv : aeval v F = 0 := hi (by
    simpa only [map_zero, comp_aeval_apply, Function.comp_def] using h)
  rw [Function.comp_def, ← comp_aeval_apply v pt, hv, map_zero, mul_zero]
variable {X₀ : Scheme.{0}} [IsIntegral X₀] {ι τ : Type*}
/-- The height of a globally generating subsystem differs uniformly from that
of the whole family on rational points of a proper integral scheme. -/
theorem projection_bound_of_sections (p : X₀ ⟶ Spec (.of ℚ)) [UniversallyClosed p]
    {e : Frames X₀} (s : ι → Global e) (f : τ → ι) [Fintype ι] [Fintype τ]
    (h : GeneratesAtStalks (s ∘ f)) :
    ∃ B : ℝ, ∀ P : Spec (.of ℚ) ⟶ X₀,
      |Height.logHeight (fun t ↦ evalPoint (s (f t)) P) -
        Height.logHeight (fun i ↦ evalPoint (s i) P)| ≤ B := by
  let η := genericPoint X₀
  let := (Spec.preimage (X₀.fromSpecStalk η ≫ p)).hom.toAlgebra
  have hp : ScalarCompatible p := Spec.map_preimage _
  obtain ⟨B, hB⟩ := projection_bound (generates_of_stalks p hp s f h)
  refine ⟨B, fun P ↦ hB _ ?_⟩
  let x := P (closedPoint ℚ)
  let := (Spec.preimage (X₀.fromSpecStalk x ≫ p)).hom.toAlgebra
  let emb : X₀.presheaf.stalk x →ₐ[ℚ] X₀.functionField :=
    (embed x).toRatAlgHom
  let pt : X₀.presheaf.stalk x →ₐ[ℚ] ℚ := (Scheme.stalkClosedPointTo P).hom.toRatAlgHom
  let a := Cartier.genericValue X₀ (e.val x)
  let b := Units.map pt.toMonoidHom (e.val x x)
  let v (i : ι) := inFrame (s i) x
  have H := specialization_relations (k := ℚ) emb pt (IsFractionRing.injective ..)
    v (a : X₀.functionField) (b : ℚ) a.ne_zero
  have hgen : (a : X₀.functionField) • (emb ∘ v) = fun i ↦ genericValue (s i) := by
    ext i
    exact (mul_comm ..).trans (generic_from_frame (s i) x).symm
  have hs : (b : ℚ) • (pt ∘ v) = fun i ↦ evalPoint (s i) P := by
    ext i
    change pt (e.val x x).val * pt (atStalk (s i) x * _) = _
    rw [← map_mul, mul_left_comm]
    simp [evalPoint, pt, x]
  rwa [hgen, hs] at H
abbrev sectionHeight {ι : Type*} [Fintype ι] {e : Frames X₀} (s : ι → Global e)
    (P : Spec (.of ℚ) ⟶ X₀) : ℝ := Height.logHeight (fun i ↦ evalPoint (s i) P)
/-- Globally generated presentations of linearly equivalent divisors define
heights differing by a bounded function on the rational points. -/
theorem comparison (p : X₀ ⟶ Spec (.of ℚ)) [UniversallyClosed p]
    {e e' : Frames X₀} (he : (QuotientGroup.mk e : Picard.Group X₀) = QuotientGroup.mk e')
    (s : ι → Global e) (t : τ → Global e') [Fintype ι] [Fintype τ]
    (hs : GeneratesAtStalks s) (ht : GeneratesAtStalks t) :
    ∃ B : ℝ, ∀ P : Spec (.of ℚ) ⟶ X₀, |sectionHeight s P - sectionHeight t P| ≤ B := by
  classical
  obtain ⟨c,hc⟩ := QuotientGroup.eq_iff_div_mem.mp he
  have hchange : ChangeOn e e' c⁻¹ ⊤ := by
    intro x
    convert hc x.val using 1
    change e.val x.val * c⁻¹ / e'.val x.val = (e.val x.val / e'.val x.val) / c
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  let s' (i : ι) : Global e' := ⟨_, hchange.mem (s i)⟩
  let w : ι ⊕ τ → Global e' := Sum.elim s' t
  have h₁ : GeneratesAtStalks (w ∘ Sum.inl) := by
    intro x
    obtain ⟨i, hi⟩ := hs x
    exact ⟨i, hi.mul (c x)⁻¹.isUnit⟩
  obtain ⟨B₁, H₁⟩ := projection_bound_of_sections p w Sum.inl h₁
  obtain ⟨B₂, H₂⟩ := projection_bound_of_sections p w Sum.inr (show GeneratesAtStalks _ from ht)
  refine ⟨B₁+B₂, fun P ↦ ?_⟩
  have hheight : sectionHeight s' P = sectionHeight s P := by
    let b := Units.map (Scheme.stalkClosedPointTo P).hom.toMonoidHom (c (P (closedPoint ℚ)))⁻¹
    have eq : (fun i ↦ evalPoint (s' i) P) = (b : ℚ) • (fun i ↦ evalPoint (s i) P) := by
      funext i
      exact (map_mul (Scheme.stalkClosedPointTo P).hom _ _).trans (mul_comm ..)
    exact (congrArg Height.logHeight eq).trans (Height.logHeight_smul_eq_logHeight _ b.ne_zero)
  have h := H₁ P
  change |sectionHeight s' P - sectionHeight w P| ≤ B₁ at h
  rw [hheight] at h
  have h' := H₂ P
  change |sectionHeight t P - sectionHeight w P| ≤ B₂ at h'
  exact (abs_sub_le _ (sectionHeight w P) _).trans
    (add_le_add h ((abs_sub_comm ..).trans_le h'))
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.LinearSystems
