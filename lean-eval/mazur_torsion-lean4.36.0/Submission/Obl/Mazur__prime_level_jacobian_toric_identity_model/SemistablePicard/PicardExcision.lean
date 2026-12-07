import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameRestriction
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Filter Topology TopologicalSpace
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections
noncomputable section
universe u
variable {X B : Scheme.{u}}
/-- A global stalkwise gauge trivializing the class over the open. -/
theorem gauge_on (U : X.Opens) (e : Frames X) (h : pull U.ι (QuotientGroup.mk e) = 1) :
    ∃ a : Families X, ∀ x ∈ U, e.val x / a ∈ regularAt X x := by
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨a,ha⟩ := OpenPicard.extend_family U.ι b
  refine ⟨a,fun x hx ↦ ?_⟩
  apply OpenPicard.regular_of_pull U.ι (y := ⟨x,hx⟩)
  rw [map_div,ha]
  exact hb ⟨x,hx⟩
/-- Choose a trivialization on a branch which agrees pointwise with the
prescribed trivialization on the chart. -/
theorem adjusted_branch (U : X.Opens) (b : B ⟶ X) (e : Frames X)
    (a : Families X) (ha : ∀ x ∈ U, e.val x / a ∈ regularAt X x)
    (hB : pull b (QuotientGroup.mk e) = 1)
    (units : Function.Surjective (unitRes (le_top : b ⁻¹ᵁ U ≤ ⊤))) :
    ∃ d : Families B, (∀ z, pullFamilies b (e.val (b z)) / d ∈ regularAt B z) ∧
      ∀ z, b z ∈ U → d z = pullFamilies b a z := by
  obtain ⟨d,hd⟩ := (QuotientGroup.eq_one_iff _).mp hB
  change ∀ z, pullFamilies b (e.val (b z)) / d ∈ regularAt B z at hd
  let r := pullFamilies b a / d
  have reg (z : B) (hz : z ∈ b ⁻¹ᵁ U) : r ∈ regularAt B z := by
    have hit := regular_pull b z _ (ha (b z) hz)
    rw [map_div] at hit
    simpa only [div_div_div_cancel_left] using (regularAt B z).div_mem (hd z) hit
  obtain ⟨v,hv⟩ := RegularFamilies.exists_section r reg
  obtain ⟨w,hw⟩ := units v
  let c := RegularFamilies.extendUnit (⊤ : B.Opens) w
  refine ⟨d*c,fun z ↦ ?_,fun z hz ↦ ?_⟩
  · rw [div_mul_eq_div_div]
    exact (regularAt B z).div_mem (hd z) (RegularFamilies.extendUnit_mem w trivial)
  · have eq : c z = r z := by
      change RegularFamilies.extendUnit ⊤ w z = _
      rw [show RegularFamilies.extendUnit ⊤ w z = unitGerm ⊤ z trivial w from dite_eq_left trivial,
        ← unitGerm_res (le_top : b ⁻¹ᵁ U ≤ ⊤) z hz w, hw]
      exact hv z hz
    change d z * c z = _
    rw [eq]
    exact mul_div_cancel .. 
variable {ι : Type*} {B : ι → Scheme.{u}} {b : ∀ i, B i ⟶ X} {U : X.Opens}
/-- The boundary has disjoint open neighborhoods on which the branch map
has an inverse. The section alone suffices for injectivity. -/
structure Neighborhoods (U : X.Opens) (b : ∀ i, B i ⟶ X) where
  V : ι → X.Opens
  lift : ∀ i, (V i).toScheme ⟶ B i
  fac : ∀ i, lift i ≫ b i = (V i).ι
  cover : ∀ x : X, x ∉ U → ∃ i, x ∈ V i
  unique : ∀ i j ⦃x : X⦄, x ∉ U → x ∈ V i → x ∈ V j → i = j
/-- Chart restriction detects a class which is trivial on all branches,
when units on their affine parts extend globally. -/
theorem eq_one (N : Neighborhoods U b)
    (units : ∀ i, Function.Surjective (unitRes (le_top : b i ⁻¹ᵁ U ≤ ⊤)))
    (L : Picard.Group X) (hU : pull U.ι L = 1) (hB : ∀ i, pull (b i) L = 1) : L = 1 := by
  classical
  induction L using QuotientGroup.induction_on with
  | H e =>
    obtain ⟨a,ha⟩ := gauge_on U e hU
    choose d hd he using fun i ↦ adjusted_branch U (b i) e a ha (hB i) (units i)
    choose c hc using fun i ↦ OpenPicard.extend_family (N.V i).ι (pullFamilies (N.lift i) (d i))
    have base (i) (z : (N.V i).toScheme) : b i (N.lift i z) = z.val :=
      congrArg (fun f : (N.V i).toScheme ⟶ X ↦ f z) (N.fac i)
    have overlap (i) (x : X) (hx : x ∈ N.V i) (hu : x ∈ U) : a x = c i x := by
      let z : (N.V i).toScheme := ⟨x,hx⟩
      apply Units.map_injective (ConcreteCategory.bijective_of_isIso ((N.V i).ι.stalkMap z)).injective
      change (pullFamilies (N.V i).ι a) z = (pullFamilies (N.V i).ι (c i)) z
      rw [hc,← N.fac i,← RegularFamilies.pull_comp]
      change Units.map _ (pullFamilies (b i) a (N.lift i z)) = Units.map _ _
      rw [he _ _ (by rw [base]; exact hu)]
    let idx (x : X) (h : x ∉ U) := (N.cover x h).choose
    let g : Families X := fun x ↦ if h : x ∈ U then a x else c (idx x h) x
    have gu (x : X) (hx : x ∈ U) : g x = a x := dite_eq_left hx
    have gv (i) (x : X) (hx : x ∈ N.V i) : g x = c i x := by
      by_cases h : x ∈ U
      · exact (gu x h).trans (overlap i x hx h)
      · change (if h' : x ∈ U then _ else _) = _
        rw [dite_eq_right h,N.unique (idx x h) i h (N.cover x h).choose_spec hx]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨g,fun x ↦ ?_⟩
    by_cases hx : x ∈ U
    · apply RegularFamilies.regular_of_eventuallyEq _ (ha x hx)
      filter_upwards [U.isOpen.mem_nhds hx] with z hz
      exact congrArg (e.val x z / ·) (gu z hz)
    · obtain ⟨i,hi⟩ := N.cover x hx
      let z : (N.V i).toScheme := ⟨x,hi⟩
      have reg := regular_pull (N.lift i) z _ (hd i (N.lift i z))
      rw [map_div, RegularFamilies.pull_comp, N.fac, base, ← hc] at reg
      have hc' : e.val x / c i ∈ regularAt X x :=
        OpenPicard.regular_of_pull (N.V i).ι (y := z) (by rw [map_div]; exact reg)
      apply RegularFamilies.regular_of_eventuallyEq _ hc'
      filter_upwards [(N.V i).isOpen.mem_nhds hi] with y hy
      exact congrArg (e.val x y / ·) (gv i y hy)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
