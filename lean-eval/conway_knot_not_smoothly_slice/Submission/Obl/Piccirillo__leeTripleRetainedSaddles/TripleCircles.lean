import Submission.Obl.Piccirillo__leeTripleRetainedSaddles.TripleExterior

namespace Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank Submission.Lib.RibbonPresentation
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing

noncomputable section

private theorem vertical_at {d : Diagram} {s : Resolution d} (j : Crossing d) (i : Fin d.strands)
    (hv : s j = oriented d j ∨ ¬ atCrossing j i) :
    circleOf s (j,i) = circleOf s (nextRow d j,i) := Quot.sound ⟨j, Or.inl ⟨rfl,rfl,rfl,hv⟩⟩

private theorem hit_end {d : Diagram} (hd : d.Valid) (j : Crossing d) {i : Fin d.strands}
    (hi : atCrossing j i) : i = leftStrand hd j ∨ i = rightStrand hd j := by
  rcases hi with hi | hi
  · exact Or.inl (Fin.ext (Nat.add_right_cancel (hi.trans (leftStrand_succ hd j).symm)))
  · exact Or.inr (Fin.ext hi)

/-- Two different generators have distinct pairs of endpoints. At their common
level, a horizontal pair of ends at the first generator always has an exit past
the second. -/
private theorem two_levels {d : Diagram} (hd : d.Valid) {j k : Crossing d} (hj : nextRow d j = k)
    (hgen : d.word[j].natAbs ≠ d.word[k].natAbs) (s : Resolution d) (i : Fin d.strands) :
    (∃ u, circleOf s (k,i) = circleOf s (j,u)) ∨
      (∃ u, circleOf s (k,i) = circleOf s (nextRow d k,u)) := by
  by_cases he : s j = oriented d j ∨ ¬ atCrossing j i
  · exact Or.inl ⟨i, hj ▸ (vertical_at j i he).symm⟩
  have hh : s j ≠ oriented d j := fun h => he (Or.inl h)
  have hi : atCrossing j i := not_not.mp (fun h => he (Or.inr h))
  let l := leftStrand hd j
  let r := rightStrand hd j
  have hl : l.val + 1 = d.word[j].natAbs := leftStrand_succ hd j
  have hr : r.val = d.word[j].natAbs := rfl
  have eq : circleOf s (k,l) = circleOf s (k,r) := by
    exact Quot.sound ⟨j, Or.inr ⟨hh, hl, hr, Or.inr ⟨congrArg Fin.val hj.symm, congrArg Fin.val hj.symm⟩⟩⟩
  have hx : ¬ atCrossing k l ∨ ¬ atCrossing k r := by
    by_contra! hn
    rcases hn with ⟨h₁,h₂⟩
    change _ ∨ _ at h₁ h₂
    unfold atCrossing at *
    omega
  rcases hx with h | h
  · refine Or.inr ⟨l, Eq.trans ?_ (vertical_at k l (Or.inr h))⟩
    rcases hit_end hd j hi with rfl | rfl
    · rfl
    · exact eq.symm
  · refine Or.inr ⟨r, Eq.trans ?_ (vertical_at k r (Or.inr h))⟩
    rcases hit_end hd j hi with rfl | rfl
    · exact eq
    · rfl

/-- Each circle of a retained resolution intersects a node outside the two
interior levels. The strand of the outside node may change at a horizontal smoothing. -/
private theorem circle_reaches_cut {b : Front} (h : b.Valid) (a : Enhancement b.diagram)
    (hv : a.1 (b.pos 0) = false ∨ a.1 (b.pos 2) = false) (j : Crossing b.diagram) (i : Fin b.strands) :
    ∃ k u, circleOf a.1 (j,i) = circleOf a.1 (exteriorRow b k,u) := by
  obtain ⟨last,hlast⟩ := next₂ b
  have ho : b.diagram.word[b.pos 0].natAbs = b.outer.val := rfl
  have hi : b.diagram.word[b.pos 1].natAbs = b.inner.val := rfl
  have he : b.diagram.word[b.pos 2].natAbs = b.outer.val := rfl
  have hn : b.outer.val ≠ b.inner.val := by rcases h.2.2.2 with q | q <;> omega
  have v₀ (hs : a.1 (b.pos 0) = false) (u : Fin b.strands) :
      circleOf a.1 (b.pos 1,u) = circleOf a.1 (exteriorRow b none,u) := by
    rw [← next₀ b]; exact (vertical_circle hs u).symm
  have v₂ (hs : a.1 (b.pos 2) = false) (u : Fin b.strands) :
      circleOf a.1 (b.pos 2,u) = circleOf a.1 (exteriorRow b last,u) := by
    rw [← hlast]; exact vertical_circle hs u
  rcases row_cases b j with rfl | rfl | rfl | ⟨k,rfl⟩
  · exact ⟨none,i,rfl⟩
  · obtain hv | hv := hv
    · exact ⟨none,i,v₀ hv i⟩
    · obtain ⟨u,hu⟩ | ⟨u,hu⟩ := two_levels (dia_valid h) (next₀ b) (by simpa only [ho, hi] using hn) a.1 i
      · exact ⟨none,u,hu⟩
      · rw [next₁] at hu
        exact ⟨last,u,hu.trans (v₂ hv u)⟩
  · obtain hv | hv := hv
    · obtain ⟨u,hu⟩ | ⟨u,hu⟩ := two_levels (dia_valid h) (next₁ b) (by simpa only [hi, he] using hn.symm) a.1 i
      · exact ⟨none,u,hu.trans (v₀ hv u)⟩
      · exact ⟨last,u,hlast ▸ hu⟩
    · exact ⟨last,i,v₂ hv i⟩
  · exact ⟨some k,i,rfl⟩

theorem outer_face_ext {b : Front} (h : b.Valid) {a z : Enhancement b.diagram}
    (hv : a.1 (b.pos 0) = false ∨ a.1 (b.pos 2) = false) (hb : b.bits a = b.bits z)
    (he : exteriorData b a = exteriorData b z) : a = z := by
  obtain ⟨s,x⟩ := a
  obtain ⟨t,y⟩ := z
  have hr := resolution_ext hb he
  change s = t at hr
  subst t
  congr 1
  funext c
  induction c using Quot.ind with
  | _ p =>
    obtain ⟨k,i,hk⟩ := circle_reaches_cut h ⟨s,x⟩ hv p.1 p.2
    change x (circleOf s (p.1,p.2)) = y (circleOf s (p.1,p.2))
    rw [hk]
    exact exterior_labels he k i

end
end Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple
