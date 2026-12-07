-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolygonalChains.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import ChallengeDeps

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set LeanEval.KnotTheory AffineMap
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

def JoinedByPLArc (S : Set R3) (a b : R3) : Prop :=
  ∃ f : ℝ → R3, Continuous f ∧ Formulas f ∧ f 0 = a ∧ f 1 = b ∧
    MapsTo f (Icc 0 1) S ∧ InjOn f (Icc 0 1)

theorem plArc_of_segment {S : Set R3} {a b : R3} (neq : a ≠ b) (sub : segment ℝ a b ⊆ S) :
    JoinedByPLArc S a b := by
  let L := lineMap (k := ℝ) a b
  exact ⟨L,L.continuous_of_finiteDimensional,Formulas.affine L,lineMap_apply_zero _ _,
    lineMap_apply_one _ _,fun t ht => sub (lineMap_mem_segment ℝ _ _ ht),(lineMap_injective ℝ neq).injOn⟩

private theorem glue_injective_arcs {S : Set R3} {a b d : R3} (neq : a ≠ d)
    {f : ℝ → R3} (cf : Continuous f) (pf : Formulas f) (fd : f 0 = d) (fb : f 1 = b)
    (inS : MapsTo f (Icc 0 1) S) (inj : InjOn f (Icc 0 1))
    (seg : segment ℝ a d ⊆ S) (avoids : ∀ t ∈ Ioc (0:ℝ) 1, f t ∉ segment ℝ a d) :
    JoinedByPLArc S a b := by
  let L := (lineMap a d).comp ((2:ℝ) • AffineMap.id ℝ ℝ)
  let T : ℝ →ᵃ[ℝ] ℝ := (2:ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1
  have lval (t : ℝ) : L t = lineMap a d (2*t) := rfl
  have tval (t : ℝ) : T t = 2*t-1 := rfl
  let g (t : ℝ) := if t ≤ 1/2 then L t else f (T t)
  have lc : Continuous L := L.continuous_of_finiteDimensional
  have rc : Continuous (f ∘ T) := cf.comp T.continuous_of_finiteDimensional
  have gc : Continuous g := lc.if_le rc continuous_id continuous_const (by
    intro x eq
    change x = (1:ℝ)/2 at eq
    subst x
    simp [lval,tval,fd])
  have lp := Formulas.affine L
  have rp := pf.comp (Formulas.affine T)
  have gp : Formulas g := lp.select rp (fun t => by dsimp [g]; split <;> simp_all)
  have onL (t : ℝ) (ht : 0 ≤ t) (half : t ≤ 1/2) : L t ∈ segment ℝ a d := by
    rw [lval]
    apply lineMap_mem_segment ℝ _ _
    constructor <;> linarith
  have onR (t : ℝ) (half : 1/2 < t) (last : t ≤ 1) : T t ∈ Ioc (0:ℝ) 1 := by
    rw [tval]; constructor <;> linarith
  refine ⟨g,gc,gp,by norm_num [g,lval],by norm_num [g,tval,fb],?_,?_⟩
  · intro t ht
    dsimp only [g]
    split_ifs with hl
    · exact seg (onL t ht.1 hl)
    · exact inS (Ioc_subset_Icc_self (onR t (lt_of_not_ge hl) ht.2))
  · have sep (x) (hx : x ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ Icc (0:ℝ) 1) (lt : x < y) : g x ≠ g y := by
      intro eq
      dsimp only [g] at eq
      split_ifs at eq with xL yL yL
      · have eq' := lineMap_injective ℝ neq eq
        change (2:ℝ)*x=2*y at eq'
        linarith
      · exact avoids _ (onR y (lt_of_not_ge yL) hy.2) (eq ▸ onL x hx.1 xL)
      · exact xL (lt.le.trans yL)
      · have eq' := inj (Ioc_subset_Icc_self (onR x (lt_of_not_ge xL) hx.2))
          (Ioc_subset_Icc_self (onR y (lt_of_not_ge yL) hy.2)) eq
        rw [tval,tval] at eq'
        linarith
    intro x hx y hy eq
    rcases lt_trichotomy x y with h | h | h
    · exact (sep x hx y hy h eq).elim
    · exact h
    · exact (sep y hy x hx h eq.symm).elim

set_option maxHeartbeats 450000 in
/-- Add a segment to an embedded polygonal arc. Trim the arc at its last
meeting with that segment before joining the remaining parts. -/
theorem plArc_prepend {S : Set R3} {a d b : R3} (dif : a ≠ b)
    (seg : segment ℝ a d ⊆ S) (tail : JoinedByPLArc S d b) : JoinedByPLArc S a b := by
  obtain ⟨g,cg,pg,gd,gb,sub,inj⟩ := tail
  let K := Icc (0:ℝ) 1 ∩ g ⁻¹' segment ℝ a d
  have compactSeg : IsCompact (segment ℝ a d) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have ck : IsCompact K := isCompact_Icc.inter_right (compactSeg.isClosed.preimage cg)
  have zK : (0:ℝ) ∈ K := ⟨by simp,by change g 0 ∈ segment ℝ a d; rw [gd]; exact right_mem_segment ..⟩
  obtain ⟨m,hm,last⟩ := ck.exists_isMaxOn ⟨0,zK⟩ continuous_id.continuousOn
  have md : g m ∈ segment ℝ a d := hm.2
  have mm : m ∈ Icc (0:ℝ) 1 := hm.1
  have shortSeg : segment ℝ a (g m) ⊆ segment ℝ a d :=
    (convex_segment a d).segment_subset (left_mem_segment ℝ a d) md
  by_cases m1 : m = 1
  · have endpt : g m = b := m1 ▸ gb
    exact plArc_of_segment dif (endpt ▸ shortSeg.trans seg)
  have mlt : m < 1 := lt_of_le_of_ne mm.2 m1
  let T : ℝ →ᵃ[ℝ] ℝ := lineMap m 1
  have val (t : ℝ) : T t = (1-t)*m+t := by simp [T,lineMap_apply_ring]
  have order : StrictMono T := by
    intro x y h
    rw [val,val]
    nlinarith [mul_pos (sub_pos.mpr mlt) (sub_pos.mpr h)]
  have first : T 0 = m := lineMap_apply_zero _ _
  have final : T 1 = 1 := lineMap_apply_one _ _
  have tsub (t) (ht : t ∈ Icc (0:ℝ) 1) : T t ∈ Icc (0:ℝ) 1 :=
    ⟨mm.1.trans (first ▸ order.monotone ht.1),final ▸ order.monotone ht.2⟩
  let f := g ∘ T
  have fs : MapsTo f (Icc 0 1) S := fun t ht => sub (tsub t ht)
  have fi : InjOn f (Icc 0 1) := fun t ht z hz e => order.injective (inj (tsub t ht) (tsub z hz) e)
  have fc := cg.comp T.continuous_of_finiteDimensional
  have fp := pg.comp (Formulas.affine T)
  have f0 : f 0 = g m := congrArg g first
  have f1 : f 1 = b := (congrArg g final).trans gb
  by_cases eq : a = g m
  · exact ⟨f,fc,fp,f0.trans eq.symm,f1,fs,fi⟩
  apply glue_injective_arcs eq fc fp f0 f1 fs fi (shortSeg.trans seg)
  intro t ht h
  have hK : T t ∈ K := ⟨tsub t (Ioc_subset_Icc_self ht),shortSeg h⟩
  have bound : T t ≤ m := last hK
  exact (not_lt_of_ge bound) (first ▸ order ht.1)

/-- Any finite chain of straight segments inside a set contains an embedded
polygonal arc between its distinct endpoints. -/
theorem plArc_of_graph_walk {V : Type*} {G : SimpleGraph V} (p : V → R3) {S : Set R3}
    (segs : ∀ ⦃u v⦄, G.Adj u v → segment ℝ (p u) (p v) ⊆ S) {a b : V}
    (walk : G.Walk a b) (ne : p a ≠ p b) : JoinedByPLArc S (p a) (p b) := by
  induction walk with
  | nil => exact (ne rfl).elim
  | @cons a x b ax w ih =>
    by_cases eq : p x = p b
    · exact plArc_of_segment ne (eq ▸ segs ax)
    · exact plArc_prepend ne (segs ax) (ih eq)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
