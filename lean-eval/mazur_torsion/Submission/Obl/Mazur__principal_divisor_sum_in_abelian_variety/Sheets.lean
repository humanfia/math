import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.PencilOrders
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.Trace
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.Line
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Limits Polynomial MonObj
open scoped Polynomial CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {Y : Scheme.{u}}
abbrev CurveSection (s : Y ⟶ Spec (.of k)) := {p : Spec (.of k) ⟶ Y // p ≫ s = 𝟙 _}
def sectionOver {S : Scheme.{u}} {s : Y ⟶ Spec (.of k)} (d : Spec (.of k) ⟶ S)
    (p : CurveSection s) : Over.mk d ⟶ Over.mk (s ≫ d) :=
  Over.homMk p.val (by change p.val ≫ s ≫ d = d; rw [← Category.assoc, p.property, Category.id_comp])
private lemma specMap_id (A : Type u) [CommRing A] : specMap (RingHom.id A) = 𝟙 _ :=
  Spec.map_id _
private lemma eval_comp_C (c : k) : (evalRingHom c).comp C = RingHom.id k :=
  RingHom.ext fun _ => eval_C
private lemma eval_spec_C (c : k) : specMap (evalRingHom c) ≫ specMap C = 𝟙 _ := by
  rw [specMap_comp, eval_comp_C, specMap_id]
variable [IsIntegral Y] {s : Y ⟶ Spec (.of k)} {φ : k[X] →+* Y.functionField} (P : AffinePencil s φ)
def AffinePencil.charSection (z : P.A →+* k)
    (hC : (z.comp (algebraMap k[X] P.A)).comp C = RingHom.id k) : CurveSection s :=
  ⟨specMap z ≫ P.j, by rw [Category.assoc, P.base_eq, specMap_comp_assoc, specMap_comp, hC, specMap_id]⟩
theorem AffinePencil.charSection_inj {z z' : P.A →+* k} {hC hC'} :
    P.charSection z hC = P.charSection z' hC' ↔ z = z' :=
  ⟨fun h => specMap_injective ((cancel_mono P.j).mp (congrArg Subtype.val h)), fun h => by subst z'; rfl⟩
theorem AffinePencil.section_lift (p : CurveSection s)
    (hy : p.val (IsLocalRing.closedPoint k) ∈ Set.range P.j) :
    ∃ (z : P.A →+* k) (hC : (z.comp (algebraMap k[X] P.A)).comp C = RingHom.id k), P.charSection z hC = p := by
  have hr : Set.range p.val ⊆ Set.range P.j := by
    rintro _ ⟨x, rfl⟩
    exact (Subsingleton.elim (IsLocalRing.closedPoint k) x) ▸ hy
  let q := IsOpenImmersion.lift P.j p.val hr
  let z := (Spec.preimage q).hom
  have hz : specMap z = q := Spec.map_preimage _
  have hp : specMap z ≫ P.j = p.val := hz ▸ IsOpenImmersion.lift_fac ..
  refine ⟨z, ?_, Subtype.ext hp⟩
  apply specMap_injective
  rw [← specMap_comp, ← specMap_comp, Category.assoc, ← P.base_eq, ← Category.assoc, hp,
    p.property, specMap_id]
/-- Specializations of the generic sheets at a point of the polynomial line. -/
structure FiberSheets (I : Type u) (c : k) where
  char : I → P.A →+* k
  lies : ∀ i, (char i).comp (algebraMap k[X] P.A) = evalRingHom c
  count : ∀ z : P.A →+* k, z.comp (algebraMap k[X] P.A) = evalRingHom c →
    Nat.card {i // char i = z} = (RingHom.ker z).ramificationIdx k[X]
variable {P} {I : Type u}
def FiberSheets.sectionAt {c : k} (a : FiberSheets P I c) (i : I) : CurveSection s :=
  P.charSection (a.char i) (by rw [a.lies, eval_comp_C])
private lemma FiberSheets.ord_count_at_char [Fintype I] [IsLocallyNoetherian Y]
    {c : k} (a : FiberSheets P I c) (hφ : Function.Injective φ) (z : P.A →+* k) (hC) :
    Y.ord (φ (X - C c)) ((P.charSection z hC).1 (IsLocalRing.closedPoint k)) =
      (Nat.card {i // a.sectionAt i = P.charSection z hC} : ℤ) := by
  have hn : φ (X - C c) ≠ 0 := (map_ne_zero_iff φ hφ).mpr (X_sub_C_ne_zero c)
  rw [show (P.charSection z hC).val (IsLocalRing.closedPoint k) = _ from Scheme.Hom.comp_apply ..,
    P.ord_eq_card c hn a.char a.lies a.count z hC]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => P.charSection_inj.symm)
private lemma FiberSheets.no_sections_outside {c : k} (a : FiberSheets P I c) (p : CurveSection s)
    (hy : p.val (IsLocalRing.closedPoint k) ∉ Set.range P.j) :
    IsEmpty {i // a.sectionAt i = p} := by
  constructor
  intro i
  apply hy
  rw [← i.2]
  exact ⟨specMap (a.char i.1) (IsLocalRing.closedPoint k), rfl⟩
theorem order_difference [Fintype I] [PerfectField k] [SmoothOfRelativeDimension 1 s]
    [IsLocallyNoetherian Y] (a : FiberSheets P I 0) (b : FiberSheets P I 1)
    (hφ : Function.Injective φ) (hc : φ.comp C = stalkScalars s (genericPoint Y)) (p : CurveSection s) :
    Y.ord (φ X) (p.val (IsLocalRing.closedPoint k)) -
      Y.ord (φ (X - 1)) (p.val (IsLocalRing.closedPoint k)) =
      (Nat.card {i // a.sectionAt i = p} : ℤ) - (Nat.card {i // b.sectionAt i = p} : ℤ) := by
  by_cases hy : p.val (IsLocalRing.closedPoint k) ∈ Set.range P.j
  · obtain ⟨z, hC, rfl⟩ := P.section_lift p hy
    simpa only [map_zero, sub_zero, map_one] using
      congrArg₂ (· - ·) (a.ord_count_at_char hφ z hC) (b.ord_count_at_char hφ z hC)
  · have := a.no_sections_outside p hy
    have := b.no_sections_outside p hy
    have ht := (map_ne_zero_iff φ hφ).mpr (X_ne_zero : (X : k[X]) ≠ 0)
    have ht' := (map_ne_zero_iff φ hφ).mpr (X_sub_C_ne_zero (1 : k))
    have he : φ (X - 1) = φ X - 1 := (φ.map_sub X 1).trans (congrArg (φ X - ·) φ.map_one)
    rw [map_one, he] at ht'
    simp [he, P.ord_eq_outside hc _ hy ht ht']
/-- Apply the finite-cover trace and constancy on the affine line to compare
the two sums in a proper commutative group. -/
theorem exists_equal_sheet_products [CharZero k] [IsAlgClosed k] (P : AffinePencil s φ)
    {S : Scheme.{u}} [S.IsSeparated] (d : Spec (.of k) ⟶ S)
    (G : Over S) [GrpObj G] [IsProper G.hom] [IsCommMonObj G]
    (f : Over.mk (s ≫ d) ⟶ G) :
    ∃ (I : Type u) (_ : Fintype I) (a : FiberSheets P I 0) (b : FiberSheets P I 1),
      ∏ i, sectionOver d (a.sectionAt i) ≫ f = ∏ i, sectionOver d (b.sectionAt i) ≫ f := by
  classical
  let base := specMap (C : k →+* k[X]) ≫ d
  let j : Over.mk (specMap (algebraMap k[X] P.A) ≫ base) ⟶ Over.mk (s ≫ d) := Over.homMk P.j (by
    change P.j ≫ s ≫ d = _
    rw [← Category.assoc, P.base_eq, Category.assoc]; rfl)
  have : IsDedekindDomain k[X] := by
    set_option backward.isDefEq.respectTransparency true in infer_instance
  obtain ⟨Q, I, instI, hQ⟩ := trace_of_finite_cover k[X] P.A base G (j ≫ f)
  let v (c : k) : Over.mk d ⟶ Over.mk base :=
    Over.homMk (specMap (evalRingHom c)) (by change _ ≫ specMap C ≫ d = d; rw [← Category.assoc, eval_spec_C, Category.id_comp])
  have take (c : k) : ∃ a : FiberSheets P I c,
      v c ≫ Q = ∏ i, sectionOver d (a.sectionAt i) ≫ f := by
    have hs : Function.Surjective (evalRingHom c) := fun t => ⟨C t, eval_C⟩
    have hn : RingHom.ker (evalRingHom c) ≠ ⊥ := by
      rw [ker_evalRingHom]
      intro h
      exact X_sub_C_ne_zero c (Ideal.span_singleton_eq_bot.mp h)
    obtain ⟨σ, hσ, hcard, he⟩ := hQ k d _ hs hn (v c) rfl
    refine ⟨⟨σ, hσ, hcard⟩, he.trans (Finset.prod_congr rfl fun i _ => ?_)⟩
    rw [← Category.assoc]
    rfl
  obtain ⟨a, ha⟩ := take 0
  obtain ⟨b, hb⟩ := take 1
  exact ⟨I, instI, a, b, ha.symm.trans ((line_evaluations_equal d G Q (v 0) (v 1)
    (eval_spec_C 0) (eval_spec_C 1)).trans hb)⟩
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
