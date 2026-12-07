import Submission.Obl.Piccirillo__braidReadingOfGridMove.Pass

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

variable {α : Type*} [LinearOrder α]

def place (T : Finset α) (a : α) := (T.filter (· < a)).card + 1

theorem place_pos (T : Finset α) (a : α) : 0 < place T a := Nat.zero_lt_succ _

theorem place_le (T : Finset α) (a : α) : place T a ≤ T.card+1 :=
  Nat.succ_le_succ (Finset.card_filter_le ..)

theorem place_mono (T : Finset α) {a b : α} (h : a ≤ b) : place T a ≤ place T b :=
  Nat.succ_le_succ (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hx => hx.trans_le h))

theorem place_insert (T : Finset α) (a b : α) (ha : a ∉ T) :
    place (insert a T) b = place T b + (if a < b then 1 else 0) := by
  simp only [place, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
  · rfl

def sweep (n : ℕ) (T : Finset α) (a b : α) := pass n (place T a) (place T b)

theorem column_sweep (G : Grid) (n : ℕ) (c : G.Slot) :
    word n (G.columnWord c) = sweep n ((G.active c.val).erase (G.oRow c)) (G.oRow c) (G.xRow c) :=
  word_underpass .. 

def apart (a b c : α) := (a < b ∧ a < c) ∨ (b < a ∧ c < a)

private def pull (n : ℕ) (T : Finset α) (a b : α) := outside n (place (insert b T) a)

private theorem sweep_pull {n : ℕ} {T : Finset α} (hn : T.card+2 ≤ n) (a a' b : α) :
    sweep n (insert b T) a a' = pull n T a b * (pull n T a' b)⁻¹ := by
  apply pass_outside <;>
    have := Finset.card_insert_le b T <;> exact (place_le _ _).trans (by omega)

private theorem sweep_past {n : ℕ} {T : Finset α} (hn : T.card+2 ≤ n) {a b c : α}
    (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T) (h : apart a b c) :
    sweep n (insert a T) b c = pull n T a b * sweep n T b c * (pull n T a c)⁻¹ := by
  unfold pull sweep
  rw [place_insert _ _ _ ha, place_insert _ _ _ ha, place_insert _ _ _ hb, place_insert _ _ _ hc]
  rcases h with ⟨ab,ac⟩ | ⟨ba,ca⟩
  · simp only [ite_eq_left ab, ite_eq_left ac, ite_eq_right ab.not_gt, ite_eq_right ac.not_gt, Nat.add_zero]
    have e := outside_pass_above (n := n) (place_pos T a)
      (le_min (place_mono T ab.le) (place_mono T ac.le))
      (max_lt (by have := place_le T b; omega) (by have := place_le T c; omega))
    exact (eq_mul_inv_iff_mul_eq.mpr e.symm)
  · simp only [ite_eq_right ba.not_gt, ite_eq_right ca.not_gt, ite_eq_left ba, ite_eq_left ca, Nat.add_zero]
    have e := outside_pass_below (n := n) (place_pos T b) (place_pos T c)
      (p := place T a + 1) (by have := place_mono T ba.le; have := place_mono T ca.le; omega)
    exact (eq_mul_inv_iff_mul_eq.mpr e.symm)

theorem sweep_square {n : ℕ} {T : Finset α} (hn : T.card+2 ≤ n) {a a' b b' : α}
    (ha : a ∉ T) (ha' : a' ∉ T) (hb : b ∉ T) (hb' : b' ∉ T)
    (h : (apart a b b' ∧ apart a' b b') ∨ (apart b a a' ∧ apart b' a a')) :
    sweep n (insert b T) a a' * sweep n (insert a' T) b b' =
      sweep n (insert a T) b b' * sweep n (insert b' T) a a' := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [sweep_past hn ha' hb hb' h', sweep_past hn ha hb hb' h,
        sweep_pull hn a a' b, sweep_pull hn a a' b']
    group
  · rw [sweep_past hn hb ha ha' h, sweep_past hn hb' ha ha' h',
        sweep_pull hn b b' a, sweep_pull hn b b' a']
    group

theorem prod_adjacent {A : Type*} [Monoid A] {m : ℕ} (f g : Fin m → A) (i j : Fin m)
    (hij : i.val+1 = j.val) (h : f i*f j = g i*g j)
    (other : ∀ k, k ≠ i → k ≠ j → f k = g k) : (List.ofFn f).prod = (List.ofFn g).prod := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        have ej : j = (0 : Fin (m+1)).succ := Fin.ext (by simpa using hij.symm)
        subst j
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, h]
        congr 3
        funext k
        exact other k.succ.succ (Fin.succ_ne_zero _) (fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e))
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
          other 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
        congr 1
        exact ih _ _ i j (by simp_all) h (fun k h₁ h₂ =>
          other k.succ (fun e => h₁ (Fin.succ_injective _ e)) (fun e => h₂ (Fin.succ_injective _ e)))

end Submission.Obl.Piccirillo__braidReadingOfGridMove
