import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertOrder
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
/-- The integral divisor obtained by giving each member of a multiset its
multiplicity. -/
def divisorOf {M : Type*} (l : Multiset M) : M →₀ ℤ :=
  (l.map fun x => Finsupp.single x (1 : ℤ)).sum
theorem divisorOf_apply {M : Type*} [DecidableEq M] (l : Multiset M) (x : M) : divisorOf l x = l.count x := by
  classical
  induction l using Multiset.induction_on with
  | empty => simp [divisorOf]
  | cons y l ih =>
    rw [show divisorOf (y ::ₘ l) = Finsupp.single y 1 + divisorOf l by simp [divisorOf],
      Finsupp.add_apply, ih]
    by_cases he : x = y
    · subst y; simp [add_comm]
    · simp [he]
theorem degree_divisorOf {M : Type*} (l : Multiset M) :
    (Finsupp.liftAddHom fun _ : M => AddMonoidHom.id ℤ) (divisorOf l) = l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [divisorOf]
  | cons x l ih =>
    rw [show divisorOf (x ::ₘ l) = Finsupp.single x 1 + divisorOf l by simp [divisorOf], map_add, ih]
    simp [add_comm]
private theorem ord_eq_of_span_eq {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (y : Y) {b c : Y.presheaf.stalk y} (hb : b ≠ 0) (h : Ideal.span {b} = Ideal.span {c}) :
    Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField b) y =
      Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField c) y := by
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  rw [← hv, map_mul, Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hb)
    (Scheme.algebraMap_functionField_ne_zero v.ne_zero), Scheme.ord_algebraMap_eq_zero_of_isUnit v.isUnit, add_zero]
variable {R A k : Type u} [CommRing R] [CommRing A] [Field k] [IsAlgClosed k]
variable [Algebra R A] [Algebra R k] {a : A} {n : ℕ}
variable (p : Point R (powers a n) k) {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
variable (j : Spec (.of (k ⊗[R] A)) ⟶ Y) [IsOpenImmersion j]
variable (w : j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] A))))
variable [IsIntegral Y] [SmoothOfRelativeDimension 1 s]
def Point.cycle : CurveDivisors.Point Y →₀ ℤ :=
  divisorOf (p.equation.roots.attach.map (p.curvePoint s j w))
omit [IsOpenImmersion j] in
theorem Point.degree_cycle :
    (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ) (p.cycle s j w) = n := by
  rw [Point.cycle,degree_divisorOf,Multiset.card_map,Multiset.card_attach,p.card_roots]
open Classical in
theorem Point.cycle_at (z : p.Root) : p.cycle s j w (p.curvePoint s j w z) = p.equation.roots.count z.val := by
  classical
  rw [Point.cycle,divisorOf_apply,Multiset.count_map_eq_count' _ p.equation.roots.attach (p.curvePoint_injective s j w) z,
    Multiset.count_attach]
omit [IsOpenImmersion j] in
theorem Point.cycle_off {q : CurveDivisors.Point Y} (hq : q ∉ Set.range (p.curvePoint s j w)) :
    p.cycle s j w q = 0 := by
  classical
  rw [Point.cycle, divisorOf_apply, Multiset.count_eq_zero.mpr, Nat.cast_zero]
  rintro h
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp h
  exact hq ⟨z,hz⟩
variable [IsLocallyNoetherian Y] [NoetherianSpace Y] [Algebra.FiniteType R A]
variable [IsClosedImmersion (p.immersion j)]
theorem Point.lineClass_cycle (hu : (aeval (R := R) a).toRingHom.FormallyUnramified)
    (hi : CartierIdeal.IsCartier (p.immersion j).ker) :
    CartierIdeal.lineClass (p.immersion j).ker hi =
      CurveDivisors.lineClass (dvr_curve_point s) (.ofAdd (p.cycle s j w)) := by
  classical
  let I := (p.immersion j).ker
  let E := CartierIdeal.presentation I hi
  let ord (x : Y) := Y.ord (algebraMap (Y.presheaf.stalk x) Y.functionField (E.generator x)) x
  apply E.eq_divisorClass
  intro q
  change ord q.val = p.cycle s j w q
  by_cases hq : q ∈ Set.range (p.curvePoint s j w)
  · obtain ⟨z,rfl⟩ := hq
    rw [p.cycle_at, p.curvePoint_val]
    let y := j (p.rootPrime z)
    have hI : p.ideal ≤ (p.rootPrime z).asIdeal := by
      intro x hx
      change (p.rootEquiv.symm z) (Ideal.Quotient.mk p.ideal x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have : IsNoetherianRing (k ⊗[R] A) := Algebra.FiniteType.isNoetherianRing k (k ⊗[R] A)
    have hfg : p.ideal.FG := IsNoetherian.noetherian _
    obtain ⟨hg,r,hr,hle⟩ := p.local_equation hfg (unramified_coordinate (T := k) hu)
    have hspan : Ideal.span {E.generator y} = Ideal.span {p.germPolynomial j z p.equation} := by
      rw [← CartierIdeal.stalk_span]
      change stalkIdeal (Spec.map _ ≫ j).ker _ = _
      rw [ChartStalk.stalk_ker, Ideal.mk_ker]
      exact ChartStalk.span_of_local_equation j hg hr hle _ hI
    exact (ord_eq_of_span_eq y (E.regular y).ne_zero hspan).trans (p.order_at_root s j w hu z)
  · rw [p.cycle_off s j w hq]
    have h : q.val ∉ I.support := by
      change q.val ∉ ((p.immersion j).ker.support : Set Y)
      rw [Scheme.Hom.support_ker,(p.immersion j).isClosedEmbedding.isClosed_range.closure_eq]
      rintro ⟨v,hv⟩
      obtain ⟨z,hz⟩ := (p.range_quotient ▸ (Set.mem_range_self v) :
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.ideal))) v ∈ Set.range p.rootPrime)
      exact hq ⟨z,Subtype.ext ((p.curvePoint_val s j w z).trans ((congrArg j hz).trans hv))⟩
    have htop := (CartierIdeal.stalk_span I hi q.val).symm.trans (stalkIdeal_eq_top h)
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (Ideal.span_singleton_eq_top.mp htop)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
