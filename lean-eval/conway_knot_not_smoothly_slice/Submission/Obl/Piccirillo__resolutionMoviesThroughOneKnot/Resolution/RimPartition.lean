-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/RimPartition.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/RimPartition.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.BandCircuits

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B)

def nextTime (q : Side B) : ℝ :=
  let t := start B (L.successor q)
  if start B q < t then t else t+1

theorem finish_lt_nextTime (q : Side B) : finish B q < L.nextTime q := by
  unfold nextTime
  dsimp only
  split_ifs with h
  · exact finish_lt_start B (L.owner_successor q).symm h
  · exact finish_lt_next_turn B (L.owner_successor q).symm (le_of_not_gt h)

theorem nextTime_value (q : Side B) :
    rimParameter (owner B q) (L.nextTime q) =
      rimParameter (owner B (L.successor q)) (start B (L.successor q)) := by
  rw [L.owner_successor]
  simp only [nextTime]
  split_ifs <;> first | rfl | apply rimParameter_periodic

def base (k : Option (Fin d)) := if h : 0 < L.size k then start B (L.label ⟨k,⟨0,h⟩⟩) else 0

theorem base_eq (k : Option (Fin d)) (h : 0 < L.size k) :
    L.base k = start B (L.label ⟨k,⟨0,h⟩⟩) := dite_eq_left h

theorem size_pos (hn : 0 < B.bands) (k : Option (Fin d)) : 0 < L.size k := by
  obtain ⟨q,hq⟩ := owner_surjective B hn k
  obtain ⟨⟨l,i⟩,rfl⟩ := L.label.surjective q
  rw [L.owner_label] at hq
  exact hq ▸ i.pos

theorem base_le_start (q : Side B) : L.base (owner B q) ≤ start B q := by
  obtain ⟨⟨k,i⟩,rfl⟩ := L.label.surjective q
  rw [L.owner_label,L.base_eq k i.pos]
  exact (L.sorted k).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))

private theorem rotate_inner {n : ℕ} (i : Fin n) (h : i.val+1 < n) :
    finRotate n i = ⟨i.val+1,h⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact finRotate_of_lt (Nat.lt_of_succ_lt_succ h)

private theorem rotate_end {n : ℕ} (i : Fin n) (h : ¬ i.val+1 < n) :
    finRotate n i = ⟨0,i.pos⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have e : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [e,finRotate_last]
    rfl

theorem nextTime_inner (k) (i : Fin (L.size k)) (h : i.val+1 < L.size k) :
    L.nextTime (L.label ⟨k,i⟩) = start B (L.label ⟨k,⟨i.val+1,h⟩⟩) := by
  simp only [nextTime,L.successor_apply,rotate_inner i h]
  exact ite_eq_left ((L.sorted k) (show i < ⟨i.val+1,h⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))

theorem nextTime_end (k) (i : Fin (L.size k)) (h : ¬ i.val+1 < L.size k) :
    L.nextTime (L.label ⟨k,i⟩) = L.base k + 1 := by
  simp only [nextTime,L.successor_apply,rotate_end i h,L.base_eq k i.pos]
  exact ite_eq_right (not_lt_of_ge ((L.sorted k).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))

theorem nextTime_le_start {q r : Side B} (ho : owner B q = owner B r)
    (hs : start B q < start B r) : L.nextTime q ≤ start B r := by
  obtain ⟨⟨k,i⟩,rfl⟩ := L.label.surjective q
  obtain ⟨⟨l,j⟩,rfl⟩ := L.label.surjective r
  simp only [L.owner_label] at ho
  subst l
  have ij : i < j := (L.sorted k).lt_iff_lt.mp hs
  have h : i.val+1 < L.size k := (Nat.succ_le_of_lt (Fin.mk_lt_mk.mp ij)).trans_lt j.isLt
  rw [L.nextTime_inner k i h]
  exact (L.sorted k).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.mk_lt_mk.mp ij)))

theorem nextTime_le_period (q : Side B) : L.nextTime q ≤ L.base (owner B q) + 1 := by
  obtain ⟨⟨k,i⟩,rfl⟩ := L.label.surjective q
  rw [L.owner_label]
  by_cases h : i.val+1 < L.size k
  · rw [L.nextTime_inner k i h,L.base_eq k i.pos]
    linarith [(start_mem B (L.label ⟨k,⟨i.val+1,h⟩⟩)).2,
      (start_mem B (L.label ⟨k,⟨0,i.pos⟩⟩)).1]
  · rw [L.nextTime_end k i h]

/-- For the cut at the first marked point, the half-open cells partition one
turn of the rim, including when the rim contains just one marked side. -/
theorem cell_cover {k : Option (Fin d)} (hn : 0 < L.size k) {t : ℝ}
    (ht : t ∈ Ico (L.base k) (L.base k+1)) :
    ∃ q : Side B, owner B q = k ∧ t ∈ Ico (start B q) (L.nextTime q) := by
  classical
  let A := Finset.univ.filter (fun i : Fin (L.size k) => start B (L.label ⟨k,i⟩) ≤ t)
  have mem (i : Fin (L.size k)) : i ∈ A ↔ start B (L.label ⟨k,i⟩) ≤ t := by simp [A]
  have ne : A.Nonempty := ⟨⟨0,hn⟩,(mem _).mpr ((L.base_eq k hn) ▸ ht.1)⟩
  let i := A.max' ne
  refine ⟨L.label ⟨k,i⟩,L.owner_label ..,(mem i).mp (A.max'_mem ne),?_⟩
  by_cases h : i.val+1 < L.size k
  · rw [L.nextTime_inner k i h]
    by_contra! bad
    have le : (⟨i.val+1,h⟩ : Fin (L.size k)) ≤ i := A.le_max' _ ((mem _).mpr bad)
    exact (Nat.not_succ_le_self i.val) (Fin.mk_le_mk.mp le)
  · rw [L.nextTime_end k i h]
    exact ht.2

theorem cell_unique {q r : Side B} {t : ℝ} (ho : owner B q = owner B r)
    (hq : t ∈ Ico (start B q) (L.nextTime q)) (hr : t ∈ Ico (start B r) (L.nextTime r)) :
    q = r := by
  rcases lt_trichotomy (start B q) (start B r) with lt|eq|gt
  · exact False.elim ((not_lt_of_ge ((L.nextTime_le_start ho lt).trans hr.1)) hq.2)
  · exact start_label_eq B ho eq
  · exact False.elim ((not_lt_of_ge ((L.nextTime_le_start ho.symm gt).trans hq.1)) hr.2)

theorem rim_cell_unique {q r : Side B} {t u : ℝ}
    (ht : t ∈ Ico (start B q) (L.nextTime q)) (hu : u ∈ Ico (start B r) (L.nextTime r))
    (he : rimParameter (owner B q) t = rimParameter (owner B r) u) : q = r ∧ t = u := by
  have ho := rimParameter_index he
  rw [←ho] at he
  obtain ⟨m,hm⟩ := (rimParameter_eq_iff _ ..).mp he
  have lq := (L.base_le_start q).trans ht.1
  have lr := (L.base_le_start r).trans hu.1
  have uq := ht.2.trans_le (L.nextTime_le_period q)
  have ur := hu.2.trans_le (L.nextTime_le_period r)
  rw [←ho] at lr ur
  have a : (-1:ℝ) < m := by linarith
  have b : (m:ℝ) < 1 := by linarith
  have az : (-1:ℤ) < m := by exact_mod_cast a
  have bz : m < (1:ℤ) := by exact_mod_cast b
  have mz : m = 0 := by omega
  have tu : t = u := by simpa [mz] using hm
  exact ⟨L.cell_unique ho ht (tu.symm ▸ hu),tu⟩

end Listing
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
