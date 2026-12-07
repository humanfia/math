-- Adapted from: here:o055
import Submission.Lib.GridPageTransport
import Submission.Lib.GridReturnMarks
import Submission.Lib.GridRowRotation

/-! Following the occupied grid rows through a positive sweep identifies every page
with the labelled cut. The final row is the traversal permutation of the literal
signed braid word, and each pass stays on its spatial grid circuit. -/

namespace Submission.Lib.GridStrandTracking

open Submission.Lib.RectangularDiagrams Submission.Lib.GridRowRotation
open Submission.Lib.BraidLee Submission.Lib.GridReturnMarks

theorem end_append (a b : List ℤ) (x : ℕ) :
    endPos (a ++ b) x = endPos b (endPos a x) := List.foldl_append

theorem below_strict {m : ℕ+} {s : Finset (Fin m.val)} {a b : Fin m.val}
    (ha : a ∈ s) (h : a < b) : below s a < below s b := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 h⟩,
    fun he => ?_⟩
  have hm : a ∈ s.filter (· < b) := Finset.mem_filter.mpr ⟨ha, h⟩
  rw [← he] at hm
  exact (lt_irrefl a) (Finset.mem_filter.mp hm).2

/-- Follow the occupied row through the downward connector at a column. -/
def advance (G : Grid) (c r : G.Slot) : G.Slot :=
  if r = G.oRow c then G.xRow c else r

theorem column_tracking (G : Grid) (c r : G.Slot) (hr : r ∈ G.active c.val) :
    advance G c r ∈ G.active (c.val+1) ∧
      endPos (G.columnWord c) (below (G.active c.val) r + 1) =
        below (G.active (c.val+1)) (advance G c r) + 1 := by
  refine ⟨?_, Submission.Lib.GridPageTransport.column_slot_transport G c r hr⟩
  rw [G.active_succ]
  unfold advance
  split
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by assumption, hr⟩)

/-- The ordered columns strictly before page j. -/
def columnsTo (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) : List G.Slot :=
  List.ofFn fun i : Fin j => ⟨i.val, i.isLt.trans_le hj⟩

theorem columnsTo_succ (G : Grid) (j : ℕ) (hj : j < G.size.val) :
    columnsTo G (j+1) hj = columnsTo G j hj.le ++ [⟨j,hj⟩] := by
  unfold columnsTo
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem columnsTo_all (G : Grid) : columnsTo G G.size.val le_rfl = List.finRange G.size.val := by
  simp [columnsTo, List.ofFn_eq_map]

def arrived (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) (r : G.Slot) : G.Slot :=
  (columnsTo G j hj).foldl (fun a c => advance G c a) r

theorem prefix_tracking (G : Grid) (r : G.Slot) (hr : r ∈ G.active 0)
    (j : ℕ) (hj : j ≤ G.size.val) :
    arrived G j hj r ∈ G.active j ∧
      endPos ((columnsTo G j hj).flatMap G.columnWord) (below (G.active 0) r+1) =
        below (G.active j) (arrived G j hj r)+1 := by
  induction j with
  | zero => exact ⟨hr, rfl⟩
  | succ j ih =>
    have h := ih (Nat.le_of_succ_le hj)
    have hc := column_tracking G ⟨j,hj⟩ _ h.1
    have ha : arrived G (j+1) hj r = advance G ⟨j,hj⟩ (arrived G j (by omega) r) := by
      simp [arrived, columnsTo_succ G j hj]
    rw [ha, columnsTo_succ G j hj, List.flatMap_append, end_append, h.2]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hc

theorem active_wrap (G : Grid) : G.active G.size.val = G.active 0 := by
  ext r
  rw [mem_active, mem_active, inCut, inCut]
  have := (G.xRow.symm r).isLt
  have := (G.oRow.symm r).isLt
  split_ifs <;> omega

theorem below_sorted {m : ℕ+} (s : Finset (Fin m.val)) {k : ℕ} (h : s.card = k)
    (i : Fin k) : below s (s.orderEmbOfFin h i) = i.val := by
  let e := s.orderEmbOfFin h
  have he : s.filter (· < e i) = (Finset.Iio i).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨a, rfl⟩ : x ∈ Set.range e := by
        rw [show Set.range e = (s : Set (Fin m.val)) from s.range_orderEmbOfFin h]
        exact hx
      exact ⟨a, e.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨s.orderEmbOfFin_mem h _, e.strictMono ha⟩
  unfold below
  rw [show s.filter (· < s.orderEmbOfFin h i) = _ from he, Finset.card_map, Fin.card_Iio]

theorem eq_of_below {m : ℕ+} {s : Finset (Fin m.val)} {a b : Fin m.val}
    (ha : a ∈ s) (hb : b ∈ s) (h : below s a = below s b) : a = b := by
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (Nat.ne_of_lt (below_strict ha hlt) h).elim
  · exact he
  · exact (Nat.ne_of_lt (below_strict hb hgt) h.symm).elim

/-- Closing the physical track sends the row paired with a cut slot to the row
paired with the traversal permutation of the literal signed word. -/
theorem arrived_cutRow (G : Grid) (i : Fin G.index) :
    arrived G G.size.val le_rfl (cutRow G i) =
      cutRow G (Submission.Lib.BraidCircuits.traversalPerm G.diagram G.diagram_valid i) := by
  have hr : cutRow G i ∈ G.active 0 := Finset.orderEmbOfFin_mem _ _ _
  have h := prefix_tracking G _ hr G.size.val le_rfl
  rw [active_wrap, columnsTo_all] at h
  have rank (k : Fin G.index) : below (G.active 0) (cutRow G k) = k.val :=
    below_sorted (G.active 0) rfl _
  have hw := Submission.Lib.BraidBands.endPos_eq_perm G.diagram_valid.1 G.diagram.word
    G.diagram_valid.2 i
  have hw' : endPos ((List.finRange G.size.val).flatMap G.columnWord) (i.val+1) =
      (Submission.Lib.BraidCircuits.traversalPerm G.diagram G.diagram_valid i).val+1 := hw
  obtain ⟨hm, he⟩ := h
  let k := Submission.Lib.BraidCircuits.traversalPerm G.diagram G.diagram_valid i
  have hk : cutRow G k ∈ G.active 0 := Finset.orderEmbOfFin_mem _ _ _
  apply eq_of_below hm hk
  rw [rank k]
  rw [rank i, hw'] at he
  exact Nat.add_right_cancel he.symm

theorem arrived_succ (G : Grid) (j : ℕ) (hj : j < G.size.val) (r : G.Slot) :
    arrived G (j+1) hj r = advance G ⟨j,hj⟩ (arrived G j hj.le r) := by
  simp [arrived, columnsTo_succ G j hj]

theorem advance_inj (G : Grid) (c : G.Slot) {a b : G.Slot}
    (ha : a ∈ G.active c.val) (hb : b ∈ G.active c.val) (h : advance G c a = advance G c b) :
    a = b := by
  have hx := G.xRow_notMem_active c
  unfold advance at h
  split_ifs at h with ea eb eb
  · exact ea.trans eb.symm
  · exact (hx (h.symm ▸ hb)).elim
  · exact (hx (h ▸ ha)).elim
  · exact h

theorem arrived_inj (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) {a b : G.Slot}
    (ha : a ∈ G.active 0) (hb : b ∈ G.active 0) (h : arrived G j hj a = arrived G j hj b) :
    a = b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [arrived_succ, arrived_succ] at h
    exact ih (Nat.le_of_succ_le hj) (advance_inj G ⟨j,hj⟩
      (prefix_tracking G a ha j (Nat.le_of_succ_le hj)).1 (prefix_tracking G b hb j (Nat.le_of_succ_le hj)).1 h)

def pageLabel (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) (i : Fin G.index) : G.active j :=
  ⟨arrived G j hj (cutRow G i),
    (prefix_tracking G _ (Finset.orderEmbOfFin_mem _ _ _) j hj).1⟩

/-- The passes from the cut account for every occupied row at each page exactly once. -/
theorem bijective_pageLabel (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) :
    Function.Bijective (pageLabel G j hj) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    apply ((G.active 0).orderEmbOfFin rfl).injective
    exact arrived_inj G j hj (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
      (congrArg Subtype.val h)
  · simp [G.active_card j hj]

theorem advance_cycle (G : Grid) (c r : G.Slot) :
    G.next.SameCycle (G.xRow.symm r) (G.xRow.symm (advance G c r)) := by
  unfold advance
  split
  · rename_i h
    subst r
    rw [Equiv.symm_apply_apply]
    have he : G.next (G.xRow.symm (G.oRow c)) = c := by
      simp [Grid.next]
    have hc := (Equiv.Perm.SameCycle.refl G.next (G.xRow.symm (G.oRow c))).apply_right
    rwa [he] at hc
  · exact Equiv.Perm.SameCycle.refl ..

/-- Following a page label only traverses arrows of the spatial grid permutation. -/
theorem arrived_cycle (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) (r : G.Slot) :
    G.next.SameCycle (G.xRow.symm r) (G.xRow.symm (arrived G j hj r)) := by
  induction j with
  | zero => exact Equiv.Perm.SameCycle.refl ..
  | succ j ih =>
    rw [arrived_succ]
    exact (ih (Nat.le_of_succ_le hj)).trans (advance_cycle _ _ _)

end Submission.Lib.GridStrandTracking
