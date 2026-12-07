import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Walk
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

namespace Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

open LeanEval.KnotTheory Set AffineMap
noncomputable section

open Submission.Lib.PolygonalMoves

/-- The attached arc can meet the closed triangular disk only at the
endpoints of the side under replacement. -/
def Attached (C : Set R3) (a b c : R3) : Prop :=
  ∀ x ∈ C, x ∈ disk a b c → x = a ∨ x = b

theorem Attached.swap {a b c C} (h : Attached C a b c) : Attached C b a c := by
  intro x hx h'
  exact (h x hx (disk_swap .. ▸ h')).symm

theorem trace_two (a c b : R3) : trace [a,c] b = side a c ∪ side c b := by
  exact (trace_append [a] [c] b).trans (by simp [trace_single,side])

private theorem image_base {P : PLKnot} {a b : R3} {l : List R3} (hp : P.vertices = a::b::l) :
    P.image = side a b ∪ trace (b::l) a := by
  rw [image_eq_trace, hp, List.headD_cons]
  exact (trace_append [a] (b::l) a).trans (by simp [trace_single,side])

private theorem image_expanded {P : PLKnot} {a b c : R3} {l : List R3} (hp : P.vertices = a::c::b::l) :
    P.image = (side a c ∪ side c b) ∪ trace (b::l) a := by
  rw [image_eq_trace, hp, List.headD_cons]
  exact (trace_append [a,c] (b::l) a).trans (by simp [trace_two])

private theorem walk_eq_closed (P : PLKnot) :
    EqOn (walk P.vertices (P.vertices.headD 0)) (plCurve P.vertices) (Icc 0 (P.vertices.length:ℝ)) := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · exact walk_eq_plCurve P ⟨ht.1,h⟩
  · have hp := Submission.Lib.PolygonMotion.pl_periodic P 0
    rw [zero_add] at hp
    have h0 := walk_eq_plCurve P (x := 0) ⟨le_rfl, by
      exact_mod_cast (show 0 < P.vertices.length by have := P.three_le; omega)⟩
    rw [walk_end, hp, ← h0, walk_zero]
    cases P.vertices <;> rfl

private theorem rest_param {P : PLKnot} {a b : R3} {l : List R3} (hp : P.vertices = a::b::l)
    {t : ℝ} (ht : t ∈ Icc 0 ((b::l).length:ℝ)) :
    plCurve P.vertices (1+t) = walk (b::l) a t := by
  have hn : (P.vertices.length:ℝ) = (b::l).length + 1 := by simp [hp]
  rw [← walk_eq_closed P (show 1 + t ∈ Icc 0 _ from ⟨by linarith [ht.1], by linarith [ht.2]⟩), hp,
    List.headD_cons]
  simpa only [List.cons_append, List.nil_append, List.length_singleton, Nat.cast_one] using walk_append_right [a] (b::l) a ht.1

private theorem embedded_rest {P : PLKnot} (hs : P.IsSimple) {a b : R3} {l : List R3}
    (hp : P.vertices = a::b::l) : Embedded (b::l) a := by
  have hn : (P.vertices.length:ℝ) = (b::l).length + 1 := by simp [hp]
  have hi := Submission.Lib.PolygonMotion.injOn_shift (p := (P.vertices.length:ℝ))
    (by rw [hn]; positivity) (Submission.Lib.PolygonMotion.pl_periodic P)
    (fun s hs' t ht' => hs s t hs' ht') 1
  have mem {t : ℝ} (ht : t ∈ Icc 0 ((b::l).length:ℝ)) :
      1 + t ∈ Ico 1 (1 + (P.vertices.length:ℝ)) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  intro s hs' t ht' he
  exact add_left_cancel (hi (mem hs') (mem ht') (by rwa [rest_param hp hs', rest_param hp ht']))

theorem embedded_ne {a b : R3} {l : List R3} (h : Embedded (a::l) b) : a ≠ b := by
  intro eq
  have he : walk (a::l) b 0 = walk (a::l) b (a::l).length := by rw [walk_zero,walk_end]; exact eq
  have := h ⟨le_rfl, by positivity⟩ ⟨by positivity,le_rfl⟩ he
  have hpos : 0 < ((a::l).length:ℝ) := by simp; positivity
  exact hpos.ne' this.symm

/-- Extract the fixed arc and the nondegenerate triangular part of a move.
A collinear insertion has the same polygon image. -/
theorem move_data {S T : Set R3} (h : TriangleMove S T) :
    S = T ∨ ∃ a b c C, Independent a b c ∧ PolyArc b a C ∧ Attached C a b c ∧
      S = side a b ∪ C ∧ T = (side a c ∪ side c b) ∪ C := by
  obtain ⟨P,Q,hP,hQ,rfl,rfl,a,b,c,l,hp,hq,empty⟩ := h
  have rest := embedded_rest hP hp
  let C := trace (b::l) a
  have clear : Attached C a b c := by
    rintro _ ⟨t,ht,rfl⟩ hx
    rcases ht.1.lt_or_eq with h0 | ht0
    · rcases ht.2.lt_or_eq with h1 | rfl
      · exfalso
        apply empty (1+t) ⟨by linarith, ?_⟩ (rest_param hp ht ▸ hx)
        rw [hp, List.length_cons, Nat.cast_add_one]
        linarith
      · exact Or.inl (walk_end ..)
    · rw [← ht0, walk_zero]
      exact Or.inr rfl
  have hab := (embedded_ne rest).symm
  rcases independent_or_collinear (c := c) hab with hind | hcol
  · exact Or.inr ⟨a,b,c,C,hind,polyArc_of_embedded b l a rest,clear,image_base hp,image_expanded hq⟩
  · left
    have front : Embedded [a,c] b := by
      have hi := (simple_iff_walk Q).1 hQ
      rw [hq, List.headD_cons] at hi
      have mem {s : ℝ} (hs : s ∈ Icc 0 ([a,c].length:ℝ)) :
          s ∈ Ico 0 ((a::c::b::l).length:ℝ) := by
        refine ⟨hs.1, ?_⟩
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_add_one,
          Nat.cast_zero] at hs ⊢
        linarith [hs.2, Nat.cast_nonneg (α := ℝ) l.length]
      intro s hs t ht he
      exact hi (mem hs) (mem ht) (by
        change walk ([a,c]++b::l) a s = walk ([a,c]++b::l) a t
        rwa [walk_append_left _ _ _ hs, walk_append_left _ _ _ ht, List.headD_cons])
    obtain ⟨hf,hg,hint⟩ := (embedded_append [a] [c] b).1 front
    have hac := embedded_ne hf
    have hcb := embedded_ne hg
    simp only [List.headD_cons, trace_single] at hint
    have hc : c ∈ side a b := by
      rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
      · exact (hcb ((hint b h.mem_segment (right_mem_segment ..)).symm)).elim
      · exact h.symm.mem_segment
      · exact (hac (hint a (left_mem_segment ..) h.mem_segment)).elim
    rw [image_base hp, image_expanded hq, split_side hc]

/-- Glue a straight side and then the bent side to the same embedded arc. -/
theorem move_of_arc {a b c C} (hC : PolyArc b a C) (hclear : Attached C a b c)
    (hab : a ≠ b) (hfront : Embedded [a,c] b) :
    TriangleMove (side a b ∪ C) ((side a c ∪ side c b) ∪ C) := by
  obtain ⟨l,hr,htrace⟩ := hC.realize
  have hn : l ≠ [] := by
    rintro rfl
    rw [trace_single, segment_symm ℝ b a] at htrace
    have hm := midpoint_mem_segment (𝕜 := ℝ) a b
    have hc : midpoint ℝ a b ∈ C := htrace ▸ hm
    rcases hclear _ hc ((disk_sides a b c).1 hm) with he | he
    · exact hab ((midpoint_eq_left_iff ℝ).mp he)
    · exact hab ((midpoint_eq_right_iff ℝ).mp he)
  let P : PLKnot := ⟨a::b::l, by cases l <;> simp_all⟩
  let Q : PLKnot := ⟨a::c::b::l, by simp⟩
  refine ⟨P,Q,(simple_iff_walk P).2 ?_,(simple_iff_walk Q).2 ?_,
    (image_base (P := P) rfl).trans (by rw [htrace]),
    (image_expanded (P := Q) rfl).trans (by rw [htrace]),a,b,c,l,rfl,rfl,?_⟩
  · apply simple_join (v := [a]) (w := b::l) rfl (embedded_single hab) hr
    rw [trace_single, htrace]
    exact fun x hx hy => hclear x hy ((disk_sides a b c).1 hx)
  · apply simple_join (v := [a,c]) (w := b::l) rfl hfront hr
    rw [trace_two, htrace]
    exact fun x hx hy => hclear x hy
      (union_subset (disk_sides a b c).2.1 (disk_sides a b c).2.2 hx)
  · intro s hs hx
    let t := s-1
    have ht0 : 0 < t := sub_pos.mpr hs.1
    have ht1 : t < (b::l).length := by
      have hs' := hs.2
      change s < ((a::b::l).length:ℝ) at hs'
      simp only [List.length_cons, Nat.cast_add_one] at hs' ⊢
      dsimp [t]
      linarith
    have ht : t ∈ Icc 0 ((b::l).length:ℝ) := ⟨ht0.le, ht1.le⟩
    have he : plCurve P.vertices s = walk (b::l) a t := by
      simpa [t] using rest_param (P := P) (a := a) (b := b) (l := l) rfl ht
    rw [he] at hx
    rcases hclear _ (htrace ▸ (show walk (b::l) a t ∈ trace (b::l) a from ⟨t,ht,rfl⟩)) hx with h | h
    · exact ht1.ne (hr ht ⟨by positivity,le_rfl⟩ (h.trans (walk_end ..).symm))
    · exact ht0.ne' (hr ht ⟨le_rfl,by positivity⟩ (h.trans (walk_zero (b::l) a).symm))

end
end Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
