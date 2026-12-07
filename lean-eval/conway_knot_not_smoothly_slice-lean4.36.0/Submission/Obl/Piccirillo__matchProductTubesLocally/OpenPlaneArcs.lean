-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/OpenPlaneArcs.lean.
import Mathlib

/-! Simple arcs in an open connected part of the plane. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Function Set Metric Topology
open scoped unitInterval

private def ArcJoin {X : Type*} [TopologicalSpace X] (U : Set X) (x y : X) :=
  x = y ∨ ∃ p : Path x y, Injective p ∧ range p ⊆ U

private def part {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (s t : I) :
    Path (p s) (p t) where
  toFun u := p (Icc.convexComb s t u)
  continuous_toFun := p.continuous.comp (Icc.continuous_convexComb s t)
  source' := congrArg p (Icc.convexComb_zero ..)
  target' := congrArg p (Icc.convexComb_one ..)

private theorem comb_strict {s t : I} (st : s < t) : StrictMono (Icc.convexComb s t) := by
  intro a b ab
  have h : 0 < (t:ℝ)-(s:ℝ) := sub_pos.mpr st
  have k : 0 < (b:ℝ)-(a:ℝ) := sub_pos.mpr ab
  change (1-(a:ℝ))*s+a*t < (1-(b:ℝ))*s+b*t
  nlinarith [mul_pos h k]

private theorem join_injective {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (pi : Injective p) (qi : Injective q)
    (meet : ∀ a b : I, p a = q b → b = 0) : Injective (p.trans q) := by
  intro s t eq
  rw [Path.trans_apply,Path.trans_apply] at eq
  split_ifs at eq with hs ht ht
  · have h := congrArg Subtype.val (pi eq)
    exact Subtype.ext (by dsimp at h; linarith)
  · have h := congrArg Subtype.val (meet _ _ eq)
    dsimp at h
    linarith
  · have h := congrArg Subtype.val (meet _ _ eq.symm)
    dsimp at h
    linarith
  · have h := congrArg Subtype.val (qi eq)
    exact Subtype.ext (by dsimp at h; linarith)

private theorem arcJoin_trans {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X} {x y z : X}
    (h : ArcJoin U x y) (k : ArcJoin U y z) : ArcJoin U x z := by
  rcases h with rfl | ⟨p,pi,pU⟩
  · exact k
  rcases k with rfl | ⟨q,qi,qU⟩
  · exact Or.inr ⟨p,pi,pU⟩
  let T := q ⁻¹' range p
  have tc : IsCompact T := ((isCompact_range p.continuous).isClosed.preimage q.continuous).isCompact
  have t0 : (0:I) ∈ T := ⟨1,p.target.trans q.source.symm⟩
  obtain ⟨t,⟨s,eq⟩,last⟩ := tc.exists_isMaxOn ⟨_,t0⟩ (continuous_id (X:=I)).continuousOn
  have finish {a b : I} (hb : t ≤ b) (e : p a = q b) : b = t := le_antisymm (last ⟨a,e⟩) hb
  by_cases ht : t = 1
  · subst t
    by_cases hs : s = 0
    · subst s; exact Or.inl (p.source.symm.trans (eq.trans q.target))
    let P := (part p 0 s).cast p.source.symm (eq.trans q.target).symm
    refine Or.inr ⟨P,pi.comp (comb_strict (bot_lt_iff_ne_bot.mpr hs)).injective,?_⟩
    rintro _ ⟨a,rfl⟩; exact pU (mem_range_self (Icc.convexComb 0 s a))
  have ht' : t < 1 := lt_top_iff_ne_top.mpr ht
  by_cases hs : s = 0
  · subst s
    let Q := (part q t 1).cast (p.source.symm.trans eq) q.target.symm
    refine Or.inr ⟨Q,qi.comp (comb_strict ht').injective,?_⟩
    rintro _ ⟨a,rfl⟩; exact qU (mem_range_self (Icc.convexComb t 1 a))
  let P := (part p 0 s).cast p.source.symm eq.symm
  let Q := (part q t 1).cast rfl q.target.symm
  have hi : Injective (P.trans Q) := join_injective P Q
    (pi.comp (comb_strict (bot_lt_iff_ne_bot.mpr hs)).injective) (qi.comp (comb_strict ht').injective)
    (fun a b h => (comb_strict ht').injective ((finish (Icc.le_convexComb ht'.le b) h).trans (Icc.convexComb_zero t 1).symm))
  refine Or.inr ⟨P.trans Q,hi,?_⟩
  rw [Path.trans_range]
  apply union_subset
  · rintro _ ⟨a,rfl⟩; exact pU (mem_range_self (Icc.convexComb 0 s a))
  · rintro _ ⟨a,rfl⟩; exact qU (mem_range_self (Icc.convexComb t 1 a))

private theorem arcJoin_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c x y : E} {r : ℝ} {U : Set E} (sub : ball c r ⊆ U) (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    ArcJoin U x y := by
  rcases eq_or_ne x y with h|h
  · exact Or.inl h
  let p : Path x y := {
    toFun := fun t => AffineMap.lineMap x y (t:ℝ)
    continuous_toFun := by fun_prop
    source' := AffineMap.lineMap_apply_zero x y
    target' := AffineMap.lineMap_apply_one x y }
  refine Or.inr ⟨p,(AffineMap.lineMap_injective ℝ h).comp Subtype.val_injective,?_⟩
  rintro _ ⟨t,rfl⟩
  exact sub ((convex_ball c r).lineMap_mem hx hy t.property)

/-- Join any two different points in an open connected plane region by an
embedded interval lying entirely in the region. The same proof applies in
any real normed space. -/
theorem exists_simple_arc_in_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (op : IsOpen U) (conn : IsPreconnected U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    ∃ p : Path x y, Injective p ∧ range p ⊆ U := by
  let A := {z ∈ U | ArcJoin U x z}
  let B := {z ∈ U | ¬ ArcJoin U x z}
  have oa : IsOpen A := Metric.isOpen_iff.mpr fun z hz => by
    obtain ⟨r,hr,inc⟩ := Metric.isOpen_iff.mp op z hz.1
    exact ⟨r,hr,fun w hw => ⟨inc hw,arcJoin_trans hz.2 (arcJoin_ball inc (mem_ball_self hr) hw)⟩⟩
  have ob : IsOpen B := Metric.isOpen_iff.mpr fun z hz => by
    obtain ⟨r,hr,inc⟩ := Metric.isOpen_iff.mp op z hz.1
    exact ⟨r,hr,fun w hw => ⟨inc hw,fun h => hz.2 (arcJoin_trans h (arcJoin_ball inc hw (mem_ball_self hr)))⟩⟩
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b => b.2 a.2
  have cover : U ⊆ A ∪ B := fun z hz =>
    (em (ArcJoin U x z)).elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)
  have sub := conn.subset_left_of_subset_union oa ob dis cover ⟨x,hx,hx,Or.inl rfl⟩
  exact (sub hy).2.resolve_left ne

end Submission.Obl.Piccirillo__matchProductTubesLocally
