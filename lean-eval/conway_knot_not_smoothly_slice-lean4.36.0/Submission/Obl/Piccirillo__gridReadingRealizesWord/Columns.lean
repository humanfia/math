import Submission.Obl.Piccirillo__gridReadingRealizesWord.Pages

namespace Submission.Obl.Piccirillo__gridReadingRealizesWord.Pages

open Submission.Lib.RectangularDiagrams

set_option backward.isDefEq.respectTransparency false

variable {n k : ℕ} (P : Pages n k) (t : Time k)

theorem rank_at (j : Fin n) (y : Cell n k) :
    P.grid.rank (col (t,j)) y =
      ((Finset.univ.erase j).filter (fun r => P.live t j r < y)).card + 1 := by
  have h : P.live t j j = P.row (t,j) := by simp [live]
  rw [Grid.rank, P.live_active, P.o_col, ← h, ← Finset.image_erase (P.live_injective t j),
    Finset.filter_image, Finset.card_image_of_injective _ (P.live_injective t j)]

/-- A strand going to the same rank passes no continuing row. -/
theorem column_fixed (j : Fin n) (hj : P.strands t j = j) :
    P.grid.columnWord (col (t,j)) = [] := by
  have test (r : Fin n) (hr : r ≠ j) :
      P.live t j r < P.row (t,j) ↔ P.live t j r < P.row (next t,j) := by
    have h : P.strands t r ≠ j := by
      rw [← hj]
      exact (P.strands t).injective.ne hr
    unfold live
    split <;> simp only [P.row_lt, h, hr, false_and, or_false]
  have e : ((Finset.univ.erase j).filter (fun r => P.live t j r < P.row (t,j))) =
      ((Finset.univ.erase j).filter (fun r => P.live t j r < P.row (next t,j))) :=
    Finset.filter_congr fun r hr => test r (Finset.ne_of_mem_erase hr)
  rw [Grid.columnWord, P.x_col, P.o_col, hj, P.rank_at, P.rank_at, e]
  simp [Grid.underpass]

private theorem lt_row_fixed (j r a : Fin n) (u : Time k)
    (h : P.strands t r = r) (hne : r ≠ a) :
    P.live t j r < P.row (u,a) ↔ r < a := by
  unfold live
  split <;> simp only [h, P.row_lt, hne, false_and, or_false]

/-- At either column of an adjacent transposition, all strands strictly below
the pair count toward the rank. The only additional possible strand is the
other member of the pair. -/
theorem rank_swap (lo hi j other a : Fin n) (u : Time k)
    (adj : hi.val = lo.val + 1) (hs : P.strands t = Equiv.swap lo hi)
    (hj : (j = lo ∧ other = hi) ∨ (j = hi ∧ other = lo)) (ha : a = lo ∨ a = hi) :
    P.grid.rank (col (t,j)) (P.row (u,a)) =
      (if P.live t j other < P.row (u,a) then lo.val + 1 else lo.val) + 1 := by
  classical
  have lth : lo < hi := by change lo.val < hi.val; omega
  have jo : j ≠ other := by rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> order
  have oj : lo ≤ other := by rcases hj with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> order
  have jl : lo ≤ j := by rcases hj with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> order
  have test (r : Fin n) (hne : r ≠ j) (hne' : r ≠ other) :
      P.live t j r < P.row (u,a) ↔ r < lo := by
    have hl : r ≠ lo := by rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hh : r ≠ hi := by rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have hfix : P.strands t r = r := by rw [hs, Equiv.swap_apply_of_ne_of_ne hl hh]
    rw [P.lt_row_fixed t j r a u hfix (by rcases ha with rfl | rfl <;> assumption)]
    rcases ha with rfl | rfl
    · rfl
    · simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at *
      omega
  rw [P.rank_at]
  split
  next yes =>
    have eq : (Finset.univ.erase j).filter (fun r => P.live t j r < P.row (u,a)) =
        insert other (Finset.Iio lo) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_Iio]
      by_cases h₁ : r = j
      · subst r; simp [jo, jl.not_gt]
      by_cases h₂ : r = other
      · subst r; simp [jo.symm,yes]
      simp [h₁,h₂,test r h₁ h₂]
    rw [eq, Finset.card_insert_of_notMem (by simpa using oj.not_gt), Fin.card_Iio]
  next no =>
    have eq : (Finset.univ.erase j).filter (fun r => P.live t j r < P.row (u,a)) =
        Finset.Iio lo := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
      by_cases h₁ : r = j
      · subst r; simp [jl.not_gt]
      by_cases h₂ : r = other
      · subst r; simp [no,oj.not_gt]
      simp [h₁,test r h₁ h₂]
    rw [eq, Fin.card_Iio]

theorem column_low (lo hi : Fin n) (adj : hi.val = lo.val + 1)
    (hs : P.strands t = Equiv.swap lo hi) :
    P.grid.columnWord (col (t,lo)) =
      if P.offset t < P.offset (next t) then [-((lo.val + 1 : ℕ) : ℤ)] else [] := by
  have lt : lo < hi := by change lo.val < hi.val; omega
  have other : P.live t lo hi = P.row (t,hi) := by simp [live,lt.not_gt]
  rw [Grid.columnWord, P.x_col, P.o_col, hs, Equiv.swap_apply_left,
    P.rank_swap t lo hi lo hi lo t adj hs (Or.inl ⟨rfl,rfl⟩) (Or.inl rfl),
    P.rank_swap t lo hi lo hi hi (next t) adj hs (Or.inl ⟨rfl,rfl⟩) (Or.inr rfl),
    other]
  simp only [P.row_lt, lt.ne', lt.not_gt, false_and, or_false, lt_self_iff_false,
    true_and, false_or, ite_false]
  split <;> simp [Grid.underpass]

theorem column_high (lo hi : Fin n) (adj : hi.val = lo.val + 1)
    (hs : P.strands t = Equiv.swap lo hi) :
    P.grid.columnWord (col (t,hi)) =
      if P.offset (next t) < P.offset t then [((lo.val + 1 : ℕ) : ℤ)] else [] := by
  have lt : lo < hi := by change lo.val < hi.val; omega
  have other : P.live t hi lo = P.row (next t,hi) := by simp [live,lt,hs]
  rw [Grid.columnWord, P.x_col, P.o_col, hs, Equiv.swap_apply_right,
    P.rank_swap t lo hi hi lo hi t adj hs (Or.inr ⟨rfl,rfl⟩) (Or.inr rfl),
    P.rank_swap t lo hi hi lo lo (next t) adj hs (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl),
    other]
  simp only [P.row_lt, lt.ne', lt.not_gt, false_and, or_false, lt_self_iff_false,
    true_and, false_or, ite_false]
  split <;> simp [Grid.underpass]

def block : List ℤ := (List.finRange n).flatMap fun j => P.grid.columnWord (col (t,j))

private theorem read_product {α : Type*} (m n : ℕ) (f : Fin (m*n) → List α) :
    (List.finRange (m*n)).flatMap f = (List.ofFn fun i : Fin m =>
      (List.finRange n).flatMap fun j => f (finProdFinEquiv (i,j))).flatten := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, List.ofFn_mul, List.flatten_flatten,
    List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext u
  rw [List.flatMap_def, ← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply Fin.ext
  change u.val * n + j.val = j.val + n * u.val
  ac_rfl

theorem word_blocks : P.grid.diagram.word = (List.ofFn P.block).flatten :=
  read_product (k+2) n P.grid.columnWord

private theorem flatMap_only {α β : Type*} {f : α → List β} (a : α) {l : List α}
    (ha : a ∈ l) (hn : l.Nodup) (h : ∀ b ∈ l, b ≠ a → f b = []) :
    l.flatMap f = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons]
    by_cases hb : b = a
    · subst b
      rw [List.flatMap_eq_nil_iff.mpr (fun b hb => h b (List.mem_cons_of_mem _ hb)
        (fun he => hn.1 (he ▸ hb))), List.append_nil]
    · rw [h b (by simp) hb, List.nil_append]
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hb)) hn.2
        (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem block_fixed (h : P.strands t = Equiv.refl _) : P.block t = [] :=
  List.flatMap_eq_nil_iff.mpr fun j _ => P.column_fixed t j (by rw [h]; rfl)

theorem block_swap (lo hi : Fin n) (adj : hi.val = lo.val + 1)
    (hs : P.strands t = Equiv.swap lo hi)
    (ne : P.offset t ≠ P.offset (next t)) :
    P.block t = if P.offset t < P.offset (next t)
      then [-((lo.val + 1 : ℕ) : ℤ)] else [((lo.val + 1 : ℕ) : ℤ)] := by
  have fixed (j : Fin n) (hl : j ≠ lo) (hh : j ≠ hi) :
      P.grid.columnWord (col (t,j)) = [] :=
    P.column_fixed t j (by rw [hs, Equiv.swap_apply_of_ne_of_ne hl hh])
  unfold block
  rcases lt_or_gt_of_ne ne with up | down
  · rw [flatMap_only lo (List.mem_finRange _) (List.nodup_finRange n), P.column_low t lo hi adj hs]
    · simp only [up,ite_true]
    · intro j _ hj
      by_cases hh : j = hi
      · subst j; simp only [P.column_high t lo hi adj hs, up.not_gt, ite_false]
      · exact fixed j hj hh
  · rw [flatMap_only hi (List.mem_finRange _) (List.nodup_finRange n), P.column_high t lo hi adj hs]
    · simp only [down,down.not_gt,ite_true,ite_false]
    · intro j _ hj
      by_cases hl : j = lo
      · subst j; simp only [P.column_low t lo hi adj hs, down.not_gt, ite_false]
      · exact fixed j hl hj

end Submission.Obl.Piccirillo__gridReadingRealizesWord.Pages
