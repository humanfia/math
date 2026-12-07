import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PolygonStages

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set
open Submission.Lib.OrientedPolygonMoves
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

/-- The positive traversal runs from one section point to the next. -/
def NextVisit (L : Set PLKnot) (S : Set R3) (x y : R3) : Prop :=
  ∃ P ∈ L, ∃ a b : ℝ, a < b ∧ loop P a = x ∧ loop P b = y ∧
    ∀ z ∈ Ioo a b, loop P z ∉ S

namespace NextVisit

variable {L K : Set PLKnot} {S : Set R3} {x y z : R3}

theorem carries (h : CarriesLink id L K) (v : NextVisit L S x y) : NextVisit K S x y := by
  obtain ⟨P,hP,a,b,ab,src,dst,avoid⟩ := v
  obtain ⟨Q,hQ,e,_,edge⟩ := h.1 P hP
  refine ⟨Q,hQ,e a,e b,e.strictMono ab,(edge a).symm.trans src,(edge b).symm.trans dst,?_⟩
  intro w hw
  have inArc : e.symm w ∈ Ioo a b := ⟨(e.lt_symm_apply).2 hw.1,(e.symm_apply_lt).2 hw.2⟩
  have hit : loop P (e.symm w) = loop Q w := by simpa using edge (e.symm w)
  exact hit ▸ avoid (e.symm w) inArc

private theorem shift (P : PLKnot) (s : ℝ) (k : ℤ) : loop P (s+k) = loop P s := by
  simpa using (loop_periodic P).int_mul k s

private theorem same_phase {P : PLKnot} (hs : P.IsSimple) {a b : ℝ}
    (eq : loop P a = loop P b) : ∃ k : ℤ, b = a+k := by
  have phase (u : ℝ) : loop P (Int.fract u) = loop P u := by
    simpa only [Int.fract_add_floor] using (shift P (Int.fract u) ⌊u⌋).symm
  have e := (simple_loop P).mp hs (show Int.fract a ∈ Ico (0:ℝ) 1 from
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩) ⟨Int.fract_nonneg b,Int.fract_lt_one b⟩
    ((phase a).trans (eq.trans (phase b).symm))
  refine ⟨⌊b⌋-⌊a⌋,?_⟩
  push_cast
  linarith [Int.fract_add_floor a,Int.fract_add_floor b]

theorem unique (hL : IsLink L) (hy : y ∈ S) (hz : z ∈ S)
    (v : NextVisit L S x y) (w : NextVisit L S x z) : y=z := by
  obtain ⟨P,hP,a,b,ab,src,dst,avoid⟩ := v
  obtain ⟨Q,hQ,c,d,cd,src',dst',avoid'⟩ := w
  have mem (K : PLKnot) (t : ℝ) : loop K t ∈ K.image := loop_range K ▸ mem_range_self t
  obtain rfl : P=Q := by
    by_contra ne
    exact disjoint_left.mp (hL.2.2 hP hQ ne) (src ▸ mem P a) (src' ▸ mem Q c)
  obtain ⟨k,eq⟩ := same_phase (hL.2.1 _ hP) (src.trans src'.symm)
  rcases lt_trichotomy (b+k) d with lt | eq' | gt
  · exact (avoid' (b+k) ⟨by linarith,lt⟩ (by rwa [shift,dst])).elim
  · exact dst.symm.trans ((shift P b k).symm.trans (eq' ▸ dst'))
  · have lo : a < d+(-k:ℤ) := by push_cast; linarith
    have hi : d+(-k:ℤ) < b := by push_cast; linarith
    exact (avoid _ ⟨lo,hi⟩ (by rwa [shift,dst'])).elim

end NextVisit

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
