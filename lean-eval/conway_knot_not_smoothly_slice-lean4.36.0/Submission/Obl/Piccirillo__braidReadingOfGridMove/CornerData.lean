import Submission.Obl.Piccirillo__braidReadingOfGridMove.Rows

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove.Corner

open Submission.Lib.RectangularDiagrams

def row (G : Grid) (b : Bool) : Equiv.Perm G.Slot := if b then G.xRow else G.oRow

theorem mark_iff (G : Grid) (b : Bool) (c : G.Slot) (y : ℕ) :
    (c.val,y) ∈ G.marks b ↔ (row G b c).val = y := by
  constructor
  · rintro ⟨a,e⟩
    have ea : a = c := Fin.ext (congrArg Prod.fst e)
    subst a
    cases b <;> exact congrArg Prod.snd e
  · intro e
    refine ⟨c, Prod.ext rfl ?_⟩
    cases b <;> exact e

theorem skip_mono (u : ℕ) : StrictMono (skip u) := by
  intro a b h
  unfold skip
  split_ifs <;> omega

def emb {G H : Grid} (hs : H.size.val = G.size.val+1) (u : ℕ) (c : G.Slot) : H.Slot :=
  ⟨skip u c.val,by unfold skip; split <;> omega⟩

structure Data (G H : Grid) where
  r : ℕ
  u : ℕ
  top : r+1 = G.size.val
  size : H.size.val = G.size.val+1
  bound : u < H.size.val
  high : Bool → ℕ
  pair : (high true = r ∧ high false = r+1) ∨ (high false = r ∧ high true = r+1)
  old (b : Bool) (c : G.Slot) : (row H b (emb size u c)).val =
    if (row G b c).val < r then (row G b c).val else high b
  extra (b : Bool) : r ≤ (row H b ⟨u,bound⟩).val

theorem data_of_marks {G H : Grid} (hs : H.size.val = G.size.val+1) (b : Bool) (c r u v : ℕ)
    (ht : r+1 = G.size.val) (hp : (c,r) ∈ G.marks b) (hu : u=c ∨ u=c+1) (hv : v=r ∨ v=r+1)
    (hb : H.marks b = insert (u, skip v r) (insert (skip u c, v)
      ((fun p : ℕ × ℕ => (skip u p.1,skip v p.2)) '' (G.marks b \ {(c,r)}))))
    (ho : H.marks (!b) = insert (u,v)
      ((fun p : ℕ × ℕ => (skip u p.1,skip v p.2)) '' G.marks (!b))) : Nonempty (Data G H) := by
  have hcb : c < G.size.val := by obtain ⟨z,e⟩ := hp; have := congrArg Prod.fst e; change z.val=c at this; omega
  let z : G.Slot := ⟨c,hcb⟩
  have hr : (row G b z).val = r := (mark_iff G b z r).mp hp
  let ubd : u < H.size.val := by omega
  let high (d : Bool) := if d = b then v else skip v r
  refine ⟨⟨r,u,ht,hs,ubd,high,?_,?_,?_⟩⟩
  · cases b <;> rcases hv with rfl | rfl <;> simp [high,skip]
  · intro d j
    apply (mark_iff H d _ _).mp
    let y := (row G d j).val
    have mark : (j.val,y) ∈ G.marks d := (mark_iff ..).mpr rfl
    change (skip u j.val,if y < r then y else high d) ∈ H.marks d
    have hy : y ≤ r := by have := (row G d j).isLt; omega
    by_cases db : d = b
    · subst d
      rw [hb]
      by_cases low : y < r
      · rw [ite_eq_left low]
        apply Set.mem_insert_of_mem; apply Set.mem_insert_of_mem
        exact ⟨(j.val,y),⟨mark, fun e => (by have he : y = r := congrArg Prod.snd e; omega)⟩,
          Prod.ext rfl (show skip v y = y by simp [skip, show y < v by omega])⟩
      · have hje : j = z := (row G b).injective (Fin.ext (by change y = _; omega))
        have hjc := congrArg Fin.val hje
        change j.val = c at hjc
        simp [low,high,hjc]
    · have de : d = !b := by cases d <;> cases b <;> simp_all
      rw [de,ho,← de]
      apply Set.mem_insert_of_mem
      refine ⟨(j.val,y),mark,Prod.ext rfl ?_⟩
      change skip v y = _
      split
      · rename_i h; exact ite_eq_left (by omega : y < v)
      · rename_i h; have e : y = r := by omega
        simp [high,e,db]
  · intro d
    by_cases e : d = b
    · subst d
      have h : (row H b ⟨u,ubd⟩).val = skip v r :=
        (mark_iff H b _ _).mp (hb ▸ Set.mem_insert ..)
      rw [h]
      unfold skip
      split <;> omega
    · have de : d = !b := by cases d <;> cases b <;> simp_all
      subst d
      have h : (row H (!b) ⟨u,ubd⟩).val = v :=
        (mark_iff H (!b) _ _).mp (ho ▸ Set.mem_insert ..)
      omega

variable {G H : Grid} (D : Data G H)

abbrev Data.col (c : G.Slot) : H.Slot := emb D.size D.u c

theorem Data.high_bounds (d : Bool) : D.r ≤ D.high d ∧ D.high d ≤ D.r+1 := by
  cases d <;> rcases D.pair with h | h <;> omega

theorem Data.low_ends (d : Bool) (y : ℕ) (hy : y < D.r) :
    let a : G.Slot := ⟨y,by have := D.top; omega⟩
    let b : H.Slot := ⟨y,by have := D.top; have := D.size; omega⟩
    (row H d).symm b = D.col ((row G d).symm a) := by
  dsimp only
  apply (row H d).injective
  apply Fin.ext
  rw [(row H d).apply_symm_apply,D.old,(row G d).apply_symm_apply,ite_eq_left hy]

theorem arc_skip (u a b c : ℕ) :
    inArc (skip u a) (skip u b) (skip u c) ↔ inArc a b c := by
  simp [inArc, (skip_mono u).lt_iff_lt, (skip_mono u).le_iff_le]

def levels (G : Grid) (c : G.Slot) : Finset ℕ := (rest G c).map Fin.valEmbedding

theorem mem_levels (G : Grid) (c : G.Slot) (z : G.Slot) :
    z.val ∈ levels G c ↔ z ∈ rest G c := Finset.mem_map' _

theorem levels_bound {c : G.Slot} {x : ℕ} (h : x ∈ levels G c) : x < G.size.val := by
  obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp h
  exact r.isLt

theorem levels_card (G : Grid) (c : G.Slot) : (levels G c).card+1 = G.index := by
  rw [levels,Finset.card_map,rest_card]

theorem levels_rank (G : Grid) (c z : G.Slot) : G.rank c z = place (levels G c) z.val := by
  unfold place levels
  rw [Finset.filter_map,Finset.card_map]
  rfl

theorem levels_miss (G : Grid) (c : G.Slot) (d : Bool) :
    (row G d c).val ∉ levels G c := by
  rw [mem_levels]
  cases d
  · exact Finset.notMem_erase _ _
  · exact fun h => G.xRow_notMem_active c (Finset.erase_subset _ _ h)

theorem Data.low_levels (c : G.Slot) (y : ℕ) (hy : y < D.r) :
    y ∈ levels H (D.col c) ↔ y ∈ levels G c := by
  have hg := D.top
  have hh := D.size
  let a : G.Slot := ⟨y,by omega⟩
  let b : H.Slot := ⟨y,by omega⟩
  have act : b ∈ H.active (D.col c).val ↔ a ∈ G.active c.val := by
    rw [active_iff, active_iff]
    have hx := D.low_ends true y hy
    have ho := D.low_ends false y hy
    change H.xRow.symm b = _ at hx
    change H.oRow.symm b = _ at ho
    rw [hx,ho]
    exact arc_skip .. 
  have eqo : b = H.oRow (D.col c) ↔ a = G.oRow c := by
    rw [Fin.ext_iff,Fin.ext_iff]
    erw [D.old false c]
    have bound := D.high_bounds false
    change (y = if (G.oRow c).val < D.r then (G.oRow c).val else D.high false) ↔ y = _
    split <;> omega
  change b.val ∈ _ ↔ a.val ∈ _
  rw [mem_levels,mem_levels,rest,rest,Finset.mem_erase,Finset.mem_erase]
  exact and_congr eqo.not act

end Submission.Obl.Piccirillo__braidReadingOfGridMove.Corner
