-- Adapted from this LOT tree, o154/x0452 at 513ffab, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/OrderedCuts.lean.
import Mathlib

open Set Filter Topology Classical

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- The cuts strictly inside a compact interval, in their actual real order,
with both ends adjoined. The number of gaps is one plus the number of cuts. -/
structure OrderedCuts (a b : ℝ) (C : Finset ℝ) where
  time : Fin (C.card + 2) ↪o ℝ
  image : range time = insert a (insert b (C : Set ℝ))
  first : time 0 = a
  last : time (Fin.last (C.card+1)) = b

noncomputable def order_cuts {a b : ℝ} (ab : a < b) (C : Finset ℝ)
    (between : (C : Set ℝ) ⊆ Ioo a b) : OrderedCuts a b C := by
  let S := insert a (insert b C)
  have na : a ∉ C := fun h => (between h).1.false
  have nb : b ∉ C := fun h => (between h).2.false
  have count : S.card = C.card + 2 := by simp [S,na,nb,ab.ne]
  let T := S.orderEmbOfFin count
  have mem (i : Fin (C.card + 2)) : T i ∈ S := S.orderEmbOfFin_mem count i
  have bounds : (S : Set ℝ) ⊆ Icc a b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact left_mem_Icc.mpr ab.le
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact right_mem_Icc.mpr ab.le
    exact Ioo_subset_Icc_self (between hx)
  have rangeT : range T = (S : Set ℝ) := S.range_orderEmbOfFin count
  have aT : a ∈ range T := rangeT ▸ Finset.mem_insert_self ..
  have bT : b ∈ range T := rangeT ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  refine ⟨T,by simpa only [S,Finset.coe_insert] using rangeT,?_,?_⟩
  · obtain ⟨i,hi⟩ := aT
    exact le_antisymm ((T.monotone (Fin.zero_le i)).trans_eq hi) (bounds (mem _)).1
  · obtain ⟨j,hj⟩ := bT
    exact le_antisymm (bounds (mem _)).2 (hj.ge.trans (T.monotone (Fin.le_last j)))

namespace OrderedCuts

variable {a b : ℝ} {C : Finset ℝ} (P : OrderedCuts a b C)

def gap (i : Fin (C.card+1)) : Set ℝ := Ioo (P.time i.castSucc) (P.time i.succ)
def closedGap (i : Fin (C.card+1)) : Set ℝ := Icc (P.time i.castSucc) (P.time i.succ)

theorem increasing (i : Fin (C.card+1)) : P.time i.castSucc < P.time i.succ :=
  P.time.strictMono i.castSucc_lt_succ

theorem in_interval (i : Fin (C.card+2)) : P.time i ∈ Icc a b :=
  ⟨P.first.ge.trans (P.time.monotone (Fin.zero_le i)), (P.time.monotone (Fin.le_last i)).trans P.last.le⟩

theorem closedGap_subset (i : Fin (C.card+1)) : P.closedGap i ⊆ Icc a b :=
  Icc_subset_Icc (P.in_interval _).1 (P.in_interval _).2

theorem gap_avoids (i : Fin (C.card+1)) : Disjoint (P.gap i) (range P.time) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨lt,gt⟩ ⟨j,rfl⟩
  have lo : i.val < j.val := P.time.lt_iff_lt.mp lt
  have hi : j.val < i.val+1 := P.time.lt_iff_lt.mp gt
  omega

/-- If two distinct closed gaps meet, their indices are consecutive and
their only common point is that shared endpoint. -/
theorem adjacent_of_mem {i j : Fin (C.card+1)} (lt : i < j) {u : ℝ}
    (hi : u ∈ P.closedGap i) (hj : u ∈ P.closedGap j) :
    i.succ = j.castSucc ∧ u = P.time i.succ := by
  have le : j.castSucc ≤ i.succ := P.time.le_iff_le.mp (hj.1.trans hi.2)
  have rev : i.succ ≤ j.castSucc := show i.val+1 ≤ j.val from lt
  have eq := le_antisymm rev le
  exact ⟨eq, le_antisymm hi.2 (eq ▸ hj.1)⟩

theorem shared_neighborhood {i j : Fin (C.card+1)} (join : i.succ = j.castSucc) :
    ∀ᶠ u in 𝓝 (P.time i.succ), u ∈ P.closedGap i ∪ P.closedGap j := by
  have hi := P.increasing i
  have hj := P.increasing j
  rw [← join] at hj
  filter_upwards [Ioo_mem_nhds hi hj] with u hu
  by_cases h : u ≤ P.time i.succ
  · exact Or.inl ⟨hu.1.le,h⟩
  · exact Or.inr ⟨join ▸ (le_of_not_ge h),hu.2.le⟩

theorem covers {x : ℝ} (hx : x ∈ Icc a b) : ∃ i, x ∈ P.closedGap i := by
  classical
  let S := Finset.univ.filter fun j : Fin (C.card+2) => P.time j ≤ x
  have hi : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.first.le.trans hx.1⟩⟩
  let j := S.max' hi
  have jm := (Finset.mem_filter.mp (S.max'_mem hi)).2
  by_cases last : j = Fin.last (C.card+1)
  · have ends : x = b := le_antisymm hx.2 (P.last ▸ (last ▸ jm))
    exact ⟨Fin.last C.card,⟨ends.symm ▸ (P.in_interval _).2, by simpa [closedGap,ends] using P.last.ge⟩⟩
  obtain ⟨i,eq⟩ := Fin.exists_castSucc_eq.mpr last
  refine ⟨i,⟨eq ▸ jm,le_of_not_gt ?_⟩⟩
  intro bad
  have member : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad.le⟩
  exact (not_le_of_gt i.castSucc_lt_succ) (eq ▸ S.le_max' _ member)

/-- All the cuts in the open interval are exactly the shared endpoints of
successive gaps, with one such endpoint for each cut. -/
theorem internal_iff {t : ℝ} (inside : t ∈ Ioo a b) : t ∈ C ↔
    ∃ i j : Fin (C.card+1), i.succ = j.castSucc ∧ P.time i.succ = t := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (P.image ▸ (show t ∈ insert a (insert b (C:Set ℝ)) from Or.inr (Or.inr h)) : t ∈ range P.time)
    have pos : k ≠ 0 := fun eq => inside.1.ne ((P.first.symm.trans (eq ▸ hk)))
    have neg : k ≠ Fin.last (C.card+1) := fun eq => inside.2.ne (hk.symm.trans (eq ▸ P.last))
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr pos
    obtain ⟨j,hj⟩ := Fin.exists_castSucc_eq.mpr neg
    exact ⟨i,j,hi.trans hj.symm,hi ▸ hk⟩
  · rintro ⟨i,j,_,hi⟩
    have mem := P.image.subset (mem_range_self i.succ)
    rw [hi] at mem
    rcases mem with eq | eq | h
    · exact (inside.1.ne' eq).elim
    · exact (inside.2.ne eq).elim
    · exact h

end OrderedCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
