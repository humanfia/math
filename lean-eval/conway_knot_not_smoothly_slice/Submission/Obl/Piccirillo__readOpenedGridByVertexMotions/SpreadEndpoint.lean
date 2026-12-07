import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadMotion
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadIntervals

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading

open Set LeanEval.KnotTheory Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks
open Submission.Obl.Piccirillo__openBackwardGridRows (rowX next_ne Connector)
open scoped unitInterval

noncomputable section

variable (G : Grid)

private def side (q : G.Slot) (j : ℕ) : Set R3 :=
  segment ℝ (spreadCorner G q j) (spreadCorner G q (j+1))

private def elbow (q : G.Slot) : Set R3 := side G q 1 ∪ side G q 2 ∪ side G q 3

private def returnSides (r : ℝ) : Set R3 :=
  let n := (5:ℝ)*G.size.val
  segment ℝ (xyz r 0 n) (xyz r 100 n) ∪ segment ℝ (xyz r 100 n) (xyz r 100 0) ∪
    segment ℝ (xyz r 100 0) (xyz r 0 0)

private theorem rails_one (c : G.Slot) (p : R3) :
    (∃ k ∈ railList (backward G c), p ∈ segment ℝ (rail G c k 1 0) (rail G c k 1 1)) ↔
      (∃ s, window G.size.val c.val (G.next c).val s ∧ xyz (rowX G c) 0 s = p) ∨
      (backward G c = true ∧ p ∈ returnSides G (rowX G c)) := by
  have hn : (5:ℝ)*c.val+4 ≤ 5*G.size.val := by
    simpa [level,far] using (lt_far G c 1).le
  have hl : (0:ℝ) ≤ 5*(G.next c).val+1 := by positivity
  by_cases h : G.next c < c
  · have hh : (G.next c).val < c.val := h
    simp [backward,h,hh,railList,or_and_right,exists_or,rail,railSample,level,far,near,
      window,returnSides,mem_ground hn,mem_ground hl]
    exact (show ∀ A B C D E : Prop, (A ∨ B ∨ C ∨ D ∨ E) ↔ (A ∨ E) ∨ ((B ∨ C) ∨ D) by tauto) _ _ _ _ _
  · have hh : ¬ (G.next c).val < c.val := h
    have hab : (5:ℝ)*c.val+4 ≤ 5*(G.next c).val+1 := by
      have := row_order G c 1
      simpa [backward,h,level] using le_of_lt (show level c.val 4 1 < level (G.next c).val 1 1 by
        simpa [backward,h] using this)
    simp [backward,h,hh,railList,rail,railSample,level,far,near,window,mem_ground hab]

private theorem connectors_one (c : G.Slot) (p : R3) :
    (∃ k : Connector, p ∈ segment ℝ (connector G c k 1 0) (connector G c k 1 1)) ↔
      p ∈ elbow G (G.next c) := by
  have ho : G.oRow (G.next c) = G.xRow c := G.oRow.apply_symm_apply _
  have hd (k : Connector) : segment ℝ (connector G c k 1 0) (connector G c k 1 1) =
      side G (G.next c) (match k with | .down => 1 | .column => 2 | .up => 3) := by
    cases k <;> norm_num [side,connector,spreadCorner,level,rowX,ho]
  simp only [hd,elbow,mem_union]
  constructor
  · rintro ⟨k,hk⟩
    cases k <;> tauto
  · rintro ((h|h)|h)
    exacts [⟨.down,h⟩,⟨.column,h⟩,⟨.up,h⟩]

private theorem mem_edges_one (p : R3) : p ∈ edgeUnion (edges G) 1 ↔
    (∃ c s, window G.size.val c.val (G.next c).val s ∧ xyz (rowX G c) 0 s = p) ∨
    (∃ c, p ∈ elbow G c) ∨ (∃ i, p ∈ returnSides G (cutRow G i).val) := by
  rw [mem_carrier]
  constructor
  · rintro ⟨c,k,hk,hp⟩
    cases k with
    | inl k =>
      have hm : k ∈ railList (backward G c) := by simpa [pieces] using hk
      rcases (rails_one G c p).mp ⟨k,hm,hp⟩ with ⟨s,hs⟩|⟨hb,hp⟩
      · exact Or.inl ⟨c,s,hs⟩
      · obtain ⟨i,hi⟩ := backward_cut G hb
        exact Or.inr (Or.inr ⟨i,hi.symm ▸ hp⟩)
    | inr k => exact Or.inr (Or.inl ⟨_,(connectors_one G c p).mp ⟨k,hp⟩⟩)
  · have liftRow {c : G.Slot}
        (h : (∃ s, window G.size.val c.val (G.next c).val s ∧ xyz (rowX G c) 0 s = p) ∨
          (backward G c = true ∧ p ∈ returnSides G (rowX G c))) :
        ∃ c k, k ∈ pieces G c ∧ p ∈ segment ℝ (point G c k 1 0) (point G c k 1 1) := by
      obtain ⟨k,hk,hp⟩ := (rails_one G c p).mpr h
      exact ⟨c,.inl k,by simp [pieces,hk],hp⟩
    rintro (⟨c,s,h⟩|⟨q,h⟩|⟨i,h⟩)
    · exact liftRow (Or.inl ⟨s,h⟩)
    · let c := G.next.symm q
      have hd : G.next c = q := G.next.apply_symm_apply q
      obtain ⟨k,hk⟩ := (connectors_one G c p).mpr (hd ▸ h)
      exact ⟨c,.inr k,by cases k <;> simp [pieces],hk⟩
    · exact liftRow (Or.inr ⟨cut_backward G i,by simpa [rowX] using h⟩)

private theorem returns_one (p : R3) : p ∈ edgeUnion
    (returns (fun i _ => (cutRow G i).val) 0 (fun _ => 5*(G.size.val:ℝ))) 0 ↔
    ∃ i, p ∈ returnSides G (cutRow G i).val := by
  have section_image {n : ℕ} (x : Fin n → Clock) (h d h' d' : Clock) :
      edgeUnion (sectionEdges x h d h' d') 0 =
      ⋃ i, segment ℝ (xyz (x i 0) (h 0) (d 0)) (xyz (x i 0) (h' 0) (d' 0)) := by
    ext y
    simp [edgeUnion,sectionEdges]
  simp [returns,edgeUnion_add,section_image,returnSides,exists_or]

private def groundIn (q : G.Slot) : Set R3 :=
  (⋃ r ∈ (G.active q.val).erase (G.oRow q),
    segment ℝ (xyz r.val 0 (5*q.val)) (xyz r.val 0 (5*q.val+5))) ∪
    side G q 0 ∪ side G q 4

private theorem spread_column (q : G.Slot) : spreadColumn G q = groundIn G q ∪ elbow G q := by
  ext p
  have hj (P : ℕ → Prop) : (∃ j : Fin 5, P j.val) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 := by
    simp [Fin.exists_fin_succ]
  change (_ ∨ p ∈ ⋃ j : Fin 5, side G q j.val) ↔ _
  rw [(mem_iUnion.trans (hj fun j => p ∈ side G q j))]
  simp only [groundIn,elbow,mem_union,or_assoc,or_left_comm,or_comm]

private theorem page_ground (q : G.Slot) (p : R3) :
    p ∈ groundIn G q ↔ ∃ c s, pageWindow G c q s ∧ xyz (rowX G c) 0 s = p := by
  have h₀ : (5:ℝ)*q.val ≤ 5*q.val+1 := by linarith
  have h₄ : (5:ℝ)*q.val+4 ≤ 5*q.val+5 := by linarith
  have h₅ : (5:ℝ)*q.val ≤ 5*q.val+5 := by linarith
  have hO : side G q 0 = segment ℝ (xyz (G.oRow q).val 0 (5*q.val))
      (xyz (G.oRow q).val 0 (5*q.val+1)) := by norm_num [side,spreadCorner]
  have hX : side G q 4 = segment ℝ (xyz (G.xRow q).val 0 (5*q.val+4))
      (xyz (G.xRow q).val 0 (5*q.val+5)) := by norm_num [side,spreadCorner]
  simp only [groundIn,hO,hX,mem_union,mem_iUnion,exists_prop,mem_ground h₀,mem_ground h₄,mem_ground h₅]
  constructor
  · rintro ((⟨r,hr,s,hs,hp⟩|⟨s,hs,hp⟩)|⟨s,hs,hp⟩)
    · refine ⟨G.xRow.symm r,s,Or.inl ⟨by simpa using hr,hs⟩,by simpa [rowX] using hp⟩
    · let c := G.next.symm q
      have hq : G.next c = q := G.next.apply_symm_apply q
      have hr : G.xRow c = G.oRow q := G.oRow.symm_apply_eq.mp hq
      exact ⟨c,s,Or.inr (Or.inl ⟨hq,hs⟩),by simpa [rowX,hr] using hp⟩
    · exact ⟨q,s,Or.inr (Or.inr ⟨rfl,hs⟩),hp⟩
  · rintro ⟨c,s,(⟨hr,hs⟩|⟨hq,hs⟩|⟨rfl,hs⟩),hp⟩
    · exact Or.inl (Or.inl ⟨_,hr,s,hs,hp⟩)
    · have hr : G.xRow c = G.oRow q := G.oRow.symm_apply_eq.mp hq
      exact Or.inl (Or.inr ⟨s,hs,by simpa [rowX,hr] using hp⟩)
    · exact Or.inr ⟨s,hs,hp⟩

theorem carrier_one : edgeUnion (edges G) 1 = (spread G).carrier := by
  ext p
  rw [mem_edges_one]
  simp only [spread,mem_union,mem_iUnion,spread_column,page_ground,returns_one,window_iff_pages]
  constructor
  · rintro (⟨c,s,⟨q,hq⟩,hp⟩|⟨q,hq⟩|h)
    · exact Or.inl ⟨q,Or.inl ⟨c,s,hq,hp⟩⟩
    · exact Or.inl ⟨q,Or.inr hq⟩
    · exact Or.inr h
  · rintro (⟨q,⟨c,s,hq,hp⟩|hq⟩|h)
    · exact Or.inl ⟨c,s,⟨q,hq⟩,hp⟩
    · exact Or.inr (Or.inl ⟨q,hq⟩)
    · exact Or.inr (Or.inr h)

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks

theorem opened_to_spread (G : Grid) : Relation.EqvGen VertexMotion (opened G) (spread G) :=
  .rel _ _ (Spreading.marked_motion G (Spreading.carrier_one G))

end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
