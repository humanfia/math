import Submission.Obl.Piccirillo__braidReadingOfGridMove.Rows
import Submission.Obl.Piccirillo__braidReadingOfGridMove.Columns

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov
open Submission.Lib.InteriorStabilization (generator)

def rowSwap (G : Grid) (i j : G.Slot) := rowPerm G (Equiv.swap i j)

theorem place_swap {m : ℕ} (T : Finset (Fin m)) (i j x : Fin m) (hij : i.val+1 = j.val)
    (hx : x ≠ j) : place (T.map (Equiv.swap i j).toEmbedding) (Equiv.swap i j x) =
      place T x + (if x = i ∧ j ∈ T then 1 else 0) := by
  unfold place
  rw [Finset.filter_map, Finset.card_map]
  have hrel (r : Fin m) :
      (Equiv.swap i j r < Equiv.swap i j x) ↔ r < x ∨ (x = i ∧ r = j) := by
    have h := (Fin.ext_iff.not).mp hx
    simp only [Fin.lt_def, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> omega
  by_cases h : x = i ∧ j ∈ T
  · rw [ite_eq_left h]
    have e : T.filter ((· < Equiv.swap i j x) ∘ (Equiv.swap i j).toEmbedding) =
        insert j (T.filter (· < x)) := by
      ext r
      simp [h.1]
      grind
    have hn : ¬ j < x := by rw [h.1]; change ¬ j.val < i.val; omega
    rw [e, Finset.card_insert_of_notMem (by simp [hn])]
  · rw [ite_eq_right h, Nat.add_zero]
    have e : T.filter ((· < Equiv.swap i j x) ∘ (Equiv.swap i j).toEmbedding) = T.filter (· < x) :=
      Finset.filter_congr (fun r hr => (hrel r).trans (by grind))
    rw [e]

theorem rank_below_mem {α : Type*} [LinearOrder α] (T : Finset α) {x y : α} (h : x ≤ y)
    (hy : y ∈ T) : place T x ≤ T.card := by
  have miss : y ∉ T.filter (· < x) := by simp [not_lt.mpr h]
  have ss : T.filter (· < x) ⊂ T :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr ⟨y,hy,miss⟩
  exact Finset.card_lt_card ss

def gauge (G : Grid) (i j : G.Slot) (k c : ℕ) : Braid (k+1) :=
  if i ∈ G.active c ∧ j ∈ G.active c then generator (k+1) k else 1

/-- If the higher of the exchanged rows has no endpoint in a column,
the swap is a change of basis at each end of its underpass. -/
theorem top_swap_column (G : Grid) (i j : G.Slot) (k : ℕ) (hk : G.index = k+1)
    (hij : i.val+1 = j.val) (ht : j.val+1 = G.size.val) (c : G.Slot)
    (ho : G.oRow c ≠ j) (hx : G.xRow c ≠ j) :
    gauge G i j k c.val * word (k+1) (G.columnWord c) =
      word (k+1) ((rowSwap G i j).columnWord c) * gauge G i j k (c.val+1) := by
  let T := rest G c
  let a := G.oRow c
  let b := G.xRow c
  let g := generator (k+1) k
  have card : T.card = k := Nat.succ.inj ((rest_card G c).trans hk)
  have prem : G.active c.val = insert a T := (Finset.insert_erase (G.oRow_mem_active c)).symm
  have postm : G.active (c.val+1) = insert b T := G.active_succ c
  have ha : a ∉ T := Finset.notMem_erase _ _
  have hb : b ∉ T := fun h => G.xRow_notMem_active c (Finset.erase_subset _ _ h)
  have := rowPerm_sweep G (Equiv.swap i j) (k+1) c
  erw [column_sweep G, this]
  change gauge G i j k c.val * pass (k+1) (place T a) (place T b) =
    sweep _ (T.map (Equiv.swap i j).toEmbedding) (Equiv.swap i j a) (Equiv.swap i j b) * _
  rw [sweep, place_swap _ i j a hij ho, place_swap _ i j b hij hx]
  simp only [gauge, prem, postm, Finset.mem_insert]
  by_cases hj : j ∈ T
  · simp only [hj, or_true, and_true]
    have maxj (x : G.Slot) : x ≤ j := by change x.val ≤ j.val; omega
    have bound (x : G.Slot) : place T x ≤ k := card ▸ rank_below_mem T (maxj x) hj
    by_cases hi : i ∈ T
    · have na : a ≠ i := fun e => ha (e ▸ hi)
      have nb : b ≠ i := fun e => hb (e ▸ hi)
      simp only [hi, na, nb, or_true, ↓reduceIte, Nat.add_zero]
      have small (x : G.Slot) (xi : x ≠ i) (xj : x ≠ j) : place T x < k := by
        have ne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
        have le : x ≤ i := by
          have := Fin.ext_iff.not.mp xj
          change x.val ≤ i.val; omega
        have e := place_insert (T.erase j) j x (Finset.notMem_erase _ _)
        rw [Finset.insert_erase hj, ite_eq_right (not_lt.mpr (maxj x)), Nat.add_zero] at e
        have h := rank_below_mem (T.erase j) le (Finset.mem_erase.mpr ⟨ne,hi⟩)
        rw [← e, Finset.card_erase_of_mem hj] at h
        have := place_pos T x
        omega
      apply pass_natural (d := 0) g
      intro l h₁ h₂
      have := small a na ho
      have := small b nb hx
      exact (gen_far (k+1) l k (by omega)).symm
    · simp only [hi, or_false]
      have rank_i : place T i = k := by
        have e : T.filter (· < i) = T.erase j := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, Fin.lt_def]
          have h₁ : r ∈ T → r.val ≠ i.val := fun hr ee => hi (Fin.ext ee ▸ hr)
          change r ∈ T ∧ r.val < i.val ↔ r ≠ j ∧ r ∈ T
          have rj : r ≠ j ↔ r.val ≠ j.val := Fin.ext_iff.not
          rw [rj]
          have := r.isLt
          constructor
          · rintro ⟨hr,hl⟩; exact ⟨by omega,hr⟩
          · rintro ⟨hrj,hr⟩; have := h₁ hr; exact ⟨hr,by omega⟩
        unfold place
        rw [e, Finset.card_erase_of_mem hj, card]
        have hp := Finset.card_pos.mpr ⟨j,hj⟩
        omega
      have change_end (z : G.Slot) :
          (if i = z then g else 1) * outside (k+1) (place T z) =
          outside (k+1) (place T z + if z = i then 1 else 0) := by
        by_cases hz : z = i
        · simp [hz, rank_i, outside, rising_succ, g, rising_zero]
        · simp [hz,Ne.symm hz]
      let p (z : G.Slot) := place T z + if z = i then 1 else 0
      have ph (z : G.Slot) : p z ≤ k+1 := by have := bound z; dsimp [p]; split <;> omega
      rw [pass_outside _ _ _ (bound a |>.trans (Nat.le_succ _)) (bound b |>.trans (Nat.le_succ _)),
        pass_outside _ _ _ (ph a) (ph b)]
      change (if i = a then g else 1) * (_ * _) = (outside _ (p a) * (outside _ (p b))⁻¹) * _
      rw [← change_end a, ← change_end b]
      dsimp only [g]
      group
  · have na : j ≠ a := Ne.symm ho
    have nb : j ≠ b := Ne.symm hx
    simp [hj,na,nb]

theorem gauge_swap (G : Grid) (i j : G.Slot) (k c : ℕ) :
    gauge (rowSwap G i j) i j k c = gauge G i j k c := by
  unfold gauge
  erw [rowPerm_active]
  have h (r : G.Slot) : r ∈ (G.active c).map (Equiv.swap i j).toEmbedding ↔
      Equiv.swap i j r ∈ G.active c := by
    constructor
    · rintro hr; obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hr
      simpa using ha
    · intro hr; exact Finset.mem_map.mpr ⟨_,hr,Equiv.swap_apply_self ..⟩
  change (if i ∈ (G.active c).map (Equiv.swap i j).toEmbedding ∧
    j ∈ (G.active c).map (Equiv.swap i j).toEmbedding then _ else _) = _
  simp only [h, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]

theorem rowSwap_twice (G : Grid) (i j : G.Slot) : rowSwap (rowSwap G i j) i j = G := by
  have e : (Equiv.swap i j).trans (Equiv.swap i j) = Equiv.refl _ := by ext x; simp
  change rowPerm G ((Equiv.swap i j).trans (Equiv.swap i j)) = G
  rw [e]
  rfl

theorem lift_pass (k p q : ℕ) (hp : p ≤ k) (hq : q ≤ k) :
    addStrand (pass k p q) = pass (k+1) p q := by
  have gen (i : ℕ) (hi : i < k) : addStrand (generator k i) = generator (k+1) i := by
    by_cases hp : 0 < i
    · simp only [generator, dite_eq_left (show 0 < i ∧ i < k from ⟨hp,hi⟩),
        dite_eq_left (show 0 < i ∧ i < k+1 from ⟨hp,by omega⟩)]
      exact addStrand_crossing (⟨i,hp,hi⟩ : Letter k)
    · simp [generator,hp]
  have rise (a b : ℕ) (h : a+b ≤ k) : addStrand (rising k a b) = rising (k+1) a b := by
    induction b generalizing a with
    | zero => simp [rising_zero]
    | succ b ih => rw [rising_succ, rising_succ, map_mul, map_inv, gen _ (by omega), ih _ (by omega)]
  unfold pass
  split
  · exact rise _ _ (by omega)
  · rw [map_inv, rise _ _ (by omega)]

theorem lift_column (G : Grid) (j : G.Slot) (ht : j.val+1 = G.size.val)
    (k : ℕ) (hk : G.index = k+1) (c : G.Slot) (hact : j ∈ rest G c) :
    word (k+1) (G.columnWord c) = addStrand (word k (G.columnWord c)) := by
  rw [column_sweep, column_sweep]
  symm
  apply lift_pass <;>
    apply Nat.le_trans (rank_below_mem _ (show _ ≤ j by change _ ≤ j.val; omega) hact) <;>
    have := rest_card G c <;> omega

end Submission.Obl.Piccirillo__braidReadingOfGridMove
