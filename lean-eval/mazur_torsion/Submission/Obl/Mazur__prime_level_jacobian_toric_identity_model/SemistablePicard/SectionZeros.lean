import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialDivisors
-- Adapted from this tree, o097/x0223, SemistablePicard/SectionZeros.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] [NoetherianSpace X] [IsLocallyNoetherian X]
  {k : Type u} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
  (P : PencilCover p) (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
private theorem section_orders (D : Point X →₀ ℤ) (s : overSections p (weilFrames hd D) ⊤)
    (hs : s ≠ 0) : ∃ z : X.functionFieldˣ, ∀ x : Point X,
      D x ≤ X.ord z.val x.val ∧
      (¬IsUnit (s.val ⟨x.val,trivial⟩) → D x + 1 ≤ X.ord z.val x.val) := by
  let w := weilEquiv hd D p ⊤ s
  have hn : w.val ≠ 0 := fun h => hs ((weilEquiv hd D p ⊤).injective
    ((show w = 0 from Subtype.ext h).trans (map_zero _).symm))
  refine ⟨Units.mk0 w.val hn, fun x => ?_⟩
  have := hd x
  have hz := rational_value (weilFrames hd D) s (⟨x.val,trivial⟩ : (⊤ : X.Opens))
  let c := weilScale hd D
  let a : X.presheaf.stalk x.val := s.val (⟨x.val,trivial⟩ : (⊤ : X.Opens))
  let b := gauge x.val ((weilFrames hd D).val x.val)
  have hv : w.val = c⁻¹.val * (stalkRat x.val a * b.val) := congrArg (c⁻¹.val * ·) hz.symm
  have ha : a ≠ 0 := fun h => hn (by rw [hv,h,map_zero,zero_mul,mul_zero]; rfl)
  have hi := Scheme.algebraMap_functionField_ne_zero (X := X) ha
  have hO : X.ord w.val x.val = X.ord (stalkRat x.val a) x.val + D x := by
    rw [hv,Scheme.ord_mul c⁻¹.ne_zero (mul_ne_zero hi b.ne_zero),Scheme.ord_mul hi b.ne_zero,
      Units.val_inv_eq_inv_val,Scheme.ord_inv]
    have hg : X.ord b.val x.val = D x + X.ord c.val x.val := gauge_order hd D x
    rw [hg]; abel
  change D x ≤ X.ord w.val x.val ∧ (¬IsUnit a → D x + 1 ≤ X.ord w.val x.val)
  rw [hO]
  have h0 : 0 ≤ X.ord (stalkRat x.val a) x.val := Scheme.ord_algebraMap_nonneg (X := X) ha
  refine ⟨by omega,fun h => ?_⟩
  have h₁ : 1 ≤ X.ord (stalkRat x.val a) x.val :=
    (Scheme.mem_maximalIdeal_iff_one_le_ord (X := X) ha).mp h
  omega
include P in
/-- Degrees here use ideal lines, so the line attached to D has section
degree minus the degree of D. -/
theorem eq_zero_of_too_many_zeros {e : Frames X} (D : Point X →₀ ℤ)
    (he : (QuotientGroup.mk e : Picard.Group X) = lineClass hd (.ofAdd D))
    (s : overSections p e ⊤) (S : Finset (Point X)) (hcard : - OrderedDivisor.degree D < (S.card : ℤ))
    (hzero : ∀ x ∈ S, ¬IsUnit (s.val ⟨x.val,trivial⟩)) : s = 0 := by
  classical
  let d := weilFrames hd D
  obtain ⟨a,ha⟩ := QuotientGroup.eq_iff_div_mem.mp (he.trans (weilFrames_class hd D).symm)
  have h : ChangeOn e d a⁻¹ ⊤ := by
    intro x
    convert ha x.val using 1
    change e.val x.val * a⁻¹ / d.val x.val = (e.val x.val / d.val x.val) / a
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  let v := changeEquiv p h
  by_contra hn
  have hs : v s ≠ 0 := fun h₀ => hn (v.injective (h₀.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := section_orders p hd D (v s) hs
  let F := principalOrders hd z
  let E : Point X →₀ ℤ := ∑ y ∈ S, Finsupp.single y 1
  have hsum (x : Point X) : E x = if x ∈ S then 1 else 0 := by
    simp [E, Finset.sum_apply', Finsupp.single_apply]
  have hpos (x : Point X) : 0 ≤ (F-D-E) x := by
    change 0 ≤ F x - D x - E x
    rw [hsum,show F x = X.ord z.val x.val from principalOrders_apply hd z x]
    split_ifs with hx
    · have hnon : ¬IsUnit ((v s).val ⟨x.val,trivial⟩) := fun hu =>
        hzero x hx (isUnit_of_mul_isUnit_left hu)
      have := (hz x).2 hnon
      omega
    · have := (hz x).1
      omega
  have hdeg : 0 ≤ OrderedDivisor.degree (F-D-E) :=
    Finset.sum_nonneg (fun x _ => hpos x)
  have hf : lineClass hd (.ofAdd F) = lineClass hd (.ofAdd 0) := by
    apply (lineClass_eq_iff hd ..).mpr
    exact ⟨z,fun x => (sub_zero _).trans (principalOrders_apply hd z x)⟩
  have heq := degree_eq_of_lineClass_eq hd P hf
  have hE : OrderedDivisor.degree E = S.card := by simp [E,OrderedDivisor.degree]
  rw [map_sub,map_sub,heq,map_zero,hE] at hdeg
  omega
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
