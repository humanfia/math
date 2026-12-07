-- Adapted from: here:o079
import Submission.Lib.RectangularDiagrams

namespace Submission.Lib.GridPageTransport

open Submission.Lib.RectangularDiagrams Submission.Lib.BraidLee

private def step (a x : ℕ) := if x = a then a+1 else if x = a+1 then a else x

private theorem step_skip (a k : ℕ) :
    step a (skip a k) = skip (a+1) k ∧ step a (skip (a+1) k) = skip a k := by
  unfold step skip
  split_ifs <;> omega

private theorem endPos_increasing (a n : ℕ) :
    let w := (List.range' a n).map (fun j : ℕ => -(j : ℤ))
    endPos w a = a+n ∧ ∀ k, endPos w (skip a k) = skip (a+n) k := by
  induction n generalizing a with
  | zero => simp [endPos]
  | succ n ih =>
    dsimp only
    rw [List.range'_succ]
    simp only [List.map_cons]
    have cons (w : List ℤ) (x : ℕ) : endPos (-(a:ℤ)::w) x = endPos w (step a x) := by
      simp [endPos,step]
    rw [cons,show step a a = a+1 by simp [step]]
    obtain ⟨h₀,h⟩ := ih (a+1)
    rw [show a+n.succ = a+1+n by omega]
    exact ⟨h₀,fun k => by rw [cons,(step_skip a k).1]; exact h k⟩

private theorem endPos_decreasing (a n : ℕ) :
    let w := (List.range' a n).reverse.map (fun j : ℕ => (j : ℤ))
    endPos w (a+n) = a ∧ ∀ k, endPos w (skip (a+n) k) = skip a k := by
  induction n generalizing a with
  | zero => simp [endPos]
  | succ n ih =>
    dsimp only
    rw [List.range'_succ]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    have last (w : List ℤ) (x : ℕ) : endPos (w ++ [(a:ℤ)]) x = step a (endPos w x) := by
      simp [endPos,step,List.foldl_append]
      rfl
    obtain ⟨h₀,h⟩ := ih (a+1)
    rw [show a+n.succ = a+1+n by omega,last,h₀]
    exact ⟨by simp [step],fun k => by rw [last,h,(step_skip a k).2]⟩

/-- An underpass moves slot p to q and preserves the order of every other slot. -/
theorem underpass_slot_transport (p q : ℕ) : endPos (Grid.underpass p q) p = q ∧
    ∀ k, endPos (Grid.underpass p q) (skip p k) = skip q k := by
  by_cases h : p ≤ q
  · simpa only [Grid.underpass,ite_eq_left h,Nat.add_sub_of_le h] using endPos_increasing p (q-p)
  · have h' : q ≤ p := by omega
    simpa only [Grid.underpass,ite_eq_right h,Nat.add_sub_of_le h'] using endPos_decreasing q (p-q)

def pageRank {n : ℕ} (S : Finset (Fin n)) (r : Fin n) := (S.filter (· < r)).card + 1

private theorem pageRank_new {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    pageRank (insert x S) x = pageRank S x := by simp [pageRank,Finset.filter_insert]

private theorem pageRank_skip {n : ℕ} (S : Finset (Fin n)) {r x : Fin n} (hr : r ∈ S) (hx : x ∉ S) :
    pageRank (insert x S) r = skip (pageRank S x) (pageRank S r) := by
  have hne : r ≠ x := fun e => hx (e ▸ hr)
  rcases lt_or_gt_of_ne hne with h | h
  · have sub : S.filter (· < r) ⊂ S.filter (· < x) := by
      apply Finset.ssubset_iff_of_subset (fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans h⟩) |>.mpr
      exact ⟨r,by simp [hr,h],by simp⟩
    have hlt := Finset.card_lt_card sub
    simp [pageRank,skip,Finset.filter_insert,h.not_gt,hlt]
  · have hle : (S.filter (· < x)).card ≤ (S.filter (· < r)).card :=
      Finset.card_le_card fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans h⟩
    simpa [skip,pageRank,Finset.filter_insert,h,hx] using hle

/-- The concrete column word acts on the active-page ranks exactly as the column
replaces its O-row by its X-row and leaves the other active rows in place. -/
theorem column_slot_transport (G : Grid) (c r : G.Slot) (hr : r ∈ G.active c.val) :
    endPos (G.columnWord c) (pageRank (G.active c.val) r) =
      pageRank (G.active (c.val+1)) (if r = G.oRow c then G.xRow c else r) := by
  let S := (G.active c.val).erase (G.oRow c)
  let p := pageRank S (G.oRow c)
  let q := pageRank S (G.xRow c)
  obtain ⟨hm,hk⟩ := underpass_slot_transport p q
  have hh : G.columnWord c = Grid.underpass p q := rfl
  have old : insert (G.oRow c) S = G.active c.val := Finset.insert_erase (G.oRow_mem_active c)
  have new : G.xRow c ∉ S := Finset.notMem_mono (Finset.erase_subset _ _) (G.xRow_notMem_active c)
  have after : G.active (c.val+1) = insert (G.xRow c) S := G.active_succ c
  rw [hh,after]
  nth_rw 1 [←old]
  by_cases e : r = G.oRow c
  · subst r
    simpa only [ite_true,pageRank_new] using hm
  · have hrS : r ∈ S := Finset.mem_erase.mpr ⟨e,hr⟩
    rw [ite_eq_right e,pageRank_skip S hrS (Finset.notMem_erase _ _)]
    change endPos _ (skip p (pageRank S r)) = pageRank (insert (G.xRow c) _) r
    rw [hk]
    symm
    exact pageRank_skip S hrS new

end Submission.Lib.GridPageTransport
