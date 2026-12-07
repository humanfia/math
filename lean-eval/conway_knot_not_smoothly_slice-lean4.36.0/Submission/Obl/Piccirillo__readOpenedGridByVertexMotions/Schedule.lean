import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.ColumnPlot
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadIntervals
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Reading
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.WordRetiming
import Submission.Lib.GridStrandTracking

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set LeanEval.KnotTheory Submission.Lib.RectangularDiagrams
open Submission.Lib.GridStrandTracking Submission.Lib.GridPageTransport
open Submission.Lib.GridReturnMarks Submission.Lib.GridRowRotation Submission.Lib.BraidLee

noncomputable section

private def clockSum (G : Grid) (cs : List G.Slot) (s : ℝ) : ℝ :=
  (cs.map fun c => (G.columnWord c).length * clip (s-5*c.val-2)).sum

private theorem pl_clockSum (G : Grid) (cs : List G.Slot) : PL (clockSum G cs) := by
  induction cs with
  | nil => exact PL.const 0
  | cons c cs ih =>
    exact ((pl_clip.comp ((PL.id.sub (PL.const (5*c.val))).sub (PL.const 2))).scale _).add ih

private theorem clockSum_before (G : Grid) (cs : List G.Slot) (s : ℝ)
    (h : ∀ c ∈ cs, 1 ≤ s-5*c.val-2) : clockSum G cs s = (cs.flatMap G.columnWord).length := by
  induction cs with
  | nil => simp [clockSum]
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    simpa [clockSum,clip,min_eq_left hc] using
      congrArg (fun a : ℝ => (G.columnWord c).length + a)
        (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

private theorem clockSum_after (G : Grid) (cs : List G.Slot) (s : ℝ)
    (h : ∀ c ∈ cs, s-5*c.val-2 ≤ 0) : clockSum G cs s = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have hz : clip (s-5*c.val-2) = 0 := max_eq_left ((min_le_right ..).trans hc)
    change (G.columnWord c).length * clip (s-5*c.val-2) + clockSum G cs s = 0
    rw [hz,ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    ring

private def before (G : Grid) (c : G.Slot) := columnsTo G c.val c.isLt.le
private def after (G : Grid) (c : G.Slot) := (List.finRange G.size.val).drop (c.val+1)

private theorem cut_columns_at (G : Grid) (c : G.Slot) :
    List.finRange G.size.val = before G c ++ c :: after G c := by
  have take_cols (j : ℕ) (hj : j ≤ G.size.val) :
      (List.finRange G.size.val).take j = columnsTo G j hj := by
    apply List.ext_getElem
    · simp [columnsTo,Nat.min_eq_left hj]
    · intro i hi hi'
      apply Fin.ext
      simp [columnsTo]
  calc
    _ = (List.finRange G.size.val).take (c.val+1) ++ after G c := (List.take_append_drop ..).symm
    _ = _ := by rw [take_cols _ c.isLt,columnsTo_succ]; simp [before]

private theorem scheduled_column (G : Grid) (c : G.Slot) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 5) :
    clockSum G (List.finRange G.size.val) (5*c.val+u) =
      ((before G c).flatMap G.columnWord).length + (G.columnWord c).length * clip (u-2) := by
  let s : ℝ := 5*c.val+u
  have pre : clockSum G (before G c) s = ((before G c).flatMap G.columnWord).length := by
    apply clockSum_before
    intro q hq
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq
    have he : j.val = q.val := congrArg Fin.val hj
    have hgap : (q.val:ℝ)+1 ≤ c.val := by exact_mod_cast (he ▸ j.isLt : q.val < c.val)
    dsimp [s]
    linarith [hu.1]
  have post : clockSum G (after G c) s = 0 := by
    apply clockSum_after
    intro q hq
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hq
    have he' := congrArg Fin.val he
    simp [after] at he'
    have hgap : (c.val:ℝ)+1 ≤ q.val := by exact_mod_cast (by omega : c.val+1 ≤ q.val)
    dsimp [s]
    linarith [hu.2]
  have split (xs ys : List G.Slot) : clockSum G (xs++ys) s = clockSum G xs s + clockSum G ys s := by
    simp [clockSum]
  rw [cut_columns_at G c]
  change clockSum G (before G c ++ c :: after G c) s = _
  rw [split,pre]
  change _ + ((G.columnWord c).length * clip (s-5*c.val-2) + clockSum G (after G c) s) = _
  rw [post,add_zero,show s-5*c.val-2=u-2 by dsimp [s]; ring]

private theorem local_front (G : Grid) (i : Fin G.index) (c : G.Slot) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 5) :
    wordFront G.diagram i (clockSum G (List.finRange G.size.val) (5*c.val+u)) =
      newPlot G c (pageLabel G c.val c.isLt.le i) u := by
  let pre := (before G c).flatMap G.columnWord
  let post := (after G c).flatMap G.columnWord
  have words : G.diagram.word = (pre ++ G.columnWord c) ++ post := by
    change (List.finRange G.size.val).flatMap G.columnWord = _
    rw [cut_columns_at G c,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have rank : endPos pre (i.val+1) = pageRank (G.active c.val) (pageLabel G c.val c.isLt.le i) := by
    have hm : cutRow G i ∈ G.active 0 := Finset.orderEmbOfFin_mem _ _ _
    have h := (prefix_tracking G _ hm c.val c.isLt.le).2
    rw [show below (G.active 0) (cutRow G i) = i.val from below_sorted _ rfl i] at h
    exact h
  let localTime : ℝ := (G.columnWord c).length * clip (u-2)
  have ht : localTime ∈ Icc (0:ℝ) (G.columnWord c).length := by
    have hn := Nat.cast_nonneg (α := ℝ) (G.columnWord c).length
    exact ⟨mul_nonneg hn (clip_mem _).1,by simpa using mul_le_mul_of_nonneg_left (clip_mem (u-2)).2 hn⟩
  rw [scheduled_column G c hu]
  change walk G.diagram.word (i.val+1) (pre.length+localTime) = _
  rw [words,walk_segment _ _ _ _ ht,rank]
  rfl

/-- Each column runs its word in the middle fifth. The sum of these local
clocks agrees, on every page, with the traversal of the concatenated word. -/
theorem exists_schedule (G : Grid) : ∃ τ : ℝ → ℝ, PL τ ∧ τ 0 = 0 ∧
    τ (5*(G.size.val:ℝ)) = G.diagram.word.length ∧
    (⋃ c : G.Slot, graph (newPlot G c) (fun s => 5*(c.val:ℝ)+s) 0 5) =
      graph (fun i s => wordFront G.diagram i (τ s)) id 0 (5*G.size.val) := by
  let cs := List.finRange G.size.val
  refine ⟨clockSum G cs,pl_clockSum G cs,?_,?_,?_⟩
  · apply clockSum_after
    intro c _
    have := Nat.cast_nonneg (α := ℝ) c.val
    linarith
  · apply clockSum_before
    intro c _
    have h : (c.val:ℝ)+1 ≤ G.size.val := by exact_mod_cast c.isLt
    linarith
  · ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨c,r,u,hu,rfl⟩
      obtain ⟨i,hi⟩ := (bijective_pageLabel G c.val c.isLt.le).surjective r
      have hlo := Nat.cast_nonneg (α := ℝ) c.val
      have hhi : (c.val:ℝ)+1 ≤ G.size.val := by exact_mod_cast c.isLt
      refine ⟨i,5*c.val+u,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
      simp only [cs,local_front G i c hu,hi,id_eq]
    · rintro ⟨i,s,hs,rfl⟩
      obtain ⟨c,hc⟩ := Spreading.cover_columns G.size.property hs
      let u : ℝ := s-5*c.val
      have hu : u ∈ Icc (0:ℝ) 5 := ⟨by dsimp [u]; linarith [hc.1],by dsimp [u]; linarith [hc.2]⟩
      have he : 5*(c.val:ℝ)+u = s := by dsimp [u]; ring
      refine ⟨c,pageLabel G c.val c.isLt.le i,u,hu,?_⟩
      rw [← he]
      simp only [cs,local_front G i c hu,id_eq]

theorem padded_to_reading (G : Grid) : Relation.EqvGen VertexMotion
    (closedFront (slot (n := G.index)) 0 (5*G.size.val)
      (⋃ c : G.Slot, graph (newPlot G c) (fun s => 5*(c.val:ℝ)+s) 0 5))
    (reading G) := by
  obtain ⟨τ,hτ,h₀,h₁,hg⟩ := exists_schedule G
  rw [hg,reading_eq_graph]
  have hn : (0:ℝ) < G.size.val := by exact_mod_cast G.size.property
  exact retime_word_front G.diagram G.diagram_valid (by positivity) τ hτ h₀ h₁

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
