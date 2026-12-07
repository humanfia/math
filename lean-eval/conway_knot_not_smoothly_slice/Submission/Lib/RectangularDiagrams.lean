import Submission.Lib.ArtinMarkov
import Submission.Lib.BraidCircuits

/-! Oriented grid diagrams, their spatial polygons, elementary grid moves and the
braid obtained by taking every horizontal interval in the positive cyclic direction. -/

namespace Submission.Lib.RectangularDiagrams

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.ArtinMarkov Submission.Lib.RibbonPresentation

/-- The row of each mark as a function of its column. -/
structure Grid where
  size : ℕ+
  xRow : Equiv.Perm (Fin size.val)
  oRow : Equiv.Perm (Fin size.val)
  separate : ∀ c, xRow c ≠ oRow c

namespace Grid

abbrev Slot (G : Grid) := Fin G.size.val

theorem columns_ne (G : Grid) (r : G.Slot) : G.xRow.symm r ≠ G.oRow.symm r := by
  intro h
  apply G.separate (G.xRow.symm r)
  rw [G.xRow.apply_symm_apply, h, G.oRow.apply_symm_apply]

def transpose (G : Grid) : Grid :=
  ⟨G.size, G.xRow.symm, G.oRow.symm, G.columns_ne⟩

/-- Column first, row second. The Boolean is true at an X. -/
def marks (G : Grid) (atX : Bool) : Set (ℕ × ℕ) :=
  Set.range fun c : G.Slot => (c.val, (if atX then G.xRow c else G.oRow c).val)

/-- From an X go along its row to the O, then along that column to its X. -/
def next (G : Grid) : Equiv.Perm G.Slot := G.xRow.trans G.oRow.symm

/-- The directed row, the connector down at O, the directed column, and the
connector up at X. The terminal ground vertex starts the next block. -/
noncomputable def corners (G : Grid) (c : G.Slot) : List R3 :=
  let d := G.next c
  let r : ℝ := (G.xRow c).val
  [mkR3 r 0 (-(c.val : ℝ)), mkR3 r 0 (-(d.val : ℝ)),
   mkR3 r (-1) (-(d.val : ℝ)), mkR3 (G.xRow d).val (-1) (-(d.val : ℝ))]

/-- One spatial polygon per orbit, traversed from the least column of that orbit. -/
def link (G : Grid) : Set PLKnot :=
  {P | ∃ c : G.Slot,
    let cycle := BraidCircuits.orbitStrands G.next c
    (∀ j ∈ cycle, c ≤ j) ∧ P.vertices = cycle.flatMap G.corners}

/-- The cyclic interval from the X to the O includes its final column and
excludes its first when sampling immediately before column j. -/
def active (G : Grid) (j : ℕ) : Finset G.Slot :=
  Finset.univ.filter fun r =>
    let a := (G.xRow.symm r).val
    let b := (G.oRow.symm r).val
    if a < b then a < j ∧ j ≤ b else a < j ∨ j ≤ b

theorem oRow_mem_active (G : Grid) (c : G.Slot) : G.oRow c ∈ G.active c.val := by
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  split <;> omega

theorem xRow_notMem_active (G : Grid) (c : G.Slot) : G.xRow c ∉ G.active c.val := by
  have h : (G.oRow.symm (G.xRow c)).val ≠ c.val :=
    fun e => G.separate c (G.oRow.symm_apply_eq.mp (Fin.ext e))
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  split <;> omega

theorem active_succ (G : Grid) (c : G.Slot) :
    G.active (c.val + 1) = insert (G.xRow c) ((G.active c.val).erase (G.oRow c)) := by
  ext r
  have hx : r = G.xRow c ↔ (G.xRow.symm r).val = c.val :=
    G.xRow.symm_apply_eq.symm.trans Fin.ext_iff
  have ho : r = G.oRow c ↔ (G.oRow.symm r).val = c.val :=
    G.oRow.symm_apply_eq.symm.trans Fin.ext_iff
  have hne : (G.xRow.symm r).val ≠ (G.oRow.symm r).val := fun h => G.columns_ne r (Fin.ext h)
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_erase, ne_eq, hx, ho]
  split <;> omega

def index (G : Grid) : ℕ := (G.active 0).card

theorem index_pos (G : Grid) : 0 < G.index :=
  Finset.card_pos.mpr ⟨_, G.oRow_mem_active ⟨0, G.size.property⟩⟩

theorem active_card (G : Grid) (j : ℕ) (hj : j ≤ G.size.val) : (G.active j).card = G.index := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let c : G.Slot := ⟨j, by omega⟩
    have hold := G.oRow_mem_active c
    have hnew := Finset.notMem_mono (Finset.erase_subset (G.oRow c) _) (G.xRow_notMem_active c)
    change (G.active (c.val + 1)).card = _
    rw [G.active_succ, Finset.card_insert_of_notMem hnew, Finset.card_erase_of_mem hold,
      ih (by omega)]
    have := G.index_pos
    omega

/-- Rank among the continuing rows after setting aside the moving row. -/
def rank (G : Grid) (c r : G.Slot) : ℕ :=
  (((G.active c.val).erase (G.oRow c)).filter (· < r)).card + 1

theorem rank_pos (G : Grid) (c r : G.Slot) : 0 < G.rank c r := Nat.succ_pos _

theorem rank_le (G : Grid) (c r : G.Slot) : G.rank c r ≤ G.index := by
  have h := Finset.card_filter_le ((G.active c.val).erase (G.oRow c)) (· < r)
  rw [Finset.card_erase_of_mem (G.oRow_mem_active c), G.active_card _ c.isLt.le] at h
  have := G.index_pos
  unfold rank
  omega

/-- When a moving row passes under increasing ranks the generators are negative.
Passing under decreasing ranks gives positive generators in decreasing order. -/
def underpass (p q : ℕ) : List ℤ :=
  if p ≤ q then (List.range' p (q-p)).map (fun j : ℕ => -(j : ℤ))
  else (List.range' q (p-q)).reverse.map (fun j : ℕ => (j : ℤ))

def columnWord (G : Grid) (c : G.Slot) : List ℤ :=
  underpass (G.rank c (G.oRow c)) (G.rank c (G.xRow c))

def diagram (G : Grid) : Diagram :=
  ⟨G.index, (List.finRange G.size.val).flatMap G.columnWord⟩

theorem diagram_valid (G : Grid) : G.diagram.Valid := by
  refine ⟨G.index_pos, ?_⟩
  intro g hg
  change 0 < g.natAbs ∧ g.natAbs < G.index
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp hg
  have hp := G.rank_pos c (G.oRow c)
  have hq := G.rank_pos c (G.xRow c)
  have hpn := G.rank_le c (G.oRow c)
  have hqn := G.rank_le c (G.xRow c)
  change g ∈ underpass _ _ at h
  unfold underpass at h
  split at h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp
      (show g ∈ (List.range' _ _).map (fun j : ℕ => -(j : ℤ)) from h)
    have := List.mem_range'_1.mp hj
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp
      (show g ∈ (List.range' _ _).reverse.map (fun j : ℕ => (j : ℤ)) from h)
    have := List.mem_range'_1.mp (List.mem_reverse.mp hj)
    simp only [Int.natAbs_natCast]
    omega

def value (G : Grid) : BraidAtIndex := toBraid G.diagram G.diagram_valid

end Grid

/-- The intervals are disjoint or one is strictly inside the other. The four
ends have distinct ranks. -/
def noninterleaved (a b c d : ℕ) : Prop :=
  max a b < min c d ∨ max c d < min a b ∨
  (min a b < min c d ∧ max c d < max a b) ∨ (min c d < min a b ∧ max a b < max c d)

/-- The two elementary changes in the ordering of the columns. -/
inductive ColumnMove (G H : Grid) : Prop where
  | cycle (k : ℕ) (size : H.size = G.size) (marks : ∀ b, H.marks b =
      (fun p : ℕ × ℕ => ((p.1 + k) % G.size.val, p.2)) '' G.marks b) : ColumnMove G H
  | commute (i j : G.Slot) (adjacent : i.val + 1 = j.val)
      (order : noninterleaved (G.xRow i).val (G.oRow i).val (G.xRow j).val (G.oRow j).val)
      (size : H.size = G.size) (marks : ∀ b, H.marks b =
        (fun p : ℕ × ℕ => (Equiv.swap i.val j.val p.1, p.2)) '' G.marks b) : ColumnMove G H

/-- Embed the old coordinate ranks after inserting one new rank. -/
def skip (k j : ℕ) : ℕ := if j < k then j else j+1

/-- Replace one mark by the other three corners of an adjacent 2 by 2 block.
The two corners next to the removed mark have its color. -/
def Stabilizes (G H : Grid) : Prop :=
  H.size.val = G.size.val + 1 ∧ ∃ (b : Bool) (c r u v : ℕ),
    (c,r) ∈ G.marks b ∧ (u = c ∨ u = c+1) ∧ (v = r ∨ v = r+1) ∧
    let embed := fun p : ℕ × ℕ => (skip u p.1, skip v p.2)
    H.marks b = insert (u, skip v r) (insert (skip u c, v) (embed '' (G.marks b \ {(c,r)}))) ∧
    H.marks (!b) = insert (u,v) (embed '' G.marks (!b))

inductive Move (G H : Grid) : Prop where
  | columns (h : ColumnMove G H) : Move G H
  | rows (h : ColumnMove G.transpose H.transpose) : Move G H
  | stabilize (h : Stabilizes G H) : Move G H

def outsideCrossing (n : ℕ+) : Braid (n.val + 1) :=
  crossing ⟨(n.val : ℤ), by simp⟩

/-- Braid moves in the grid-to-braid calculus, including an exchange of
two blocks about the outside strand. -/
inductive BraidMove : BraidAtIndex → BraidAtIndex → Prop where
  | markov {a b : BraidAtIndex} (h : MarkovStep a b) : BraidMove a b
  | exchange (n : ℕ+) (a b : Braid n.val) :
      BraidMove ⟨⟨n.val+1, Nat.succ_pos _⟩,
        addStrand a * outsideCrossing n * addStrand b * (outsideCrossing n)⁻¹⟩
        ⟨⟨n.val+1, Nat.succ_pos _⟩,
        addStrand a * (outsideCrossing n)⁻¹ * addStrand b * outsideCrossing n⟩

end Submission.Lib.RectangularDiagrams
