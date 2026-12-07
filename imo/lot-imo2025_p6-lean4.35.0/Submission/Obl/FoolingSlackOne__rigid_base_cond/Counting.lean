import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Counting lemmas for `Submission.FoolingSlackOne.rigid_base_cond`

The two chains `row, col` (increasing) and `row2, col2` (increasing rows, decreasing
columns) are disjoint across chains (`row i ≠ row2 j`, `col i ≠ col2 j`).  Since `Fin 8`
has exactly `8 = 4 + 4` rows and columns, the row sets and column sets of the two chains
partition `Fin 8`.  Consequently, for a cell `x_k` of the increasing chain,

* `row k = k + #{j | row2 j < row k}`  (the `k` increasing rows above it plus the
  decreasing rows above it exhaust the rows below it),
* `col k = k + #{j | col2 j < col k}`,

and for a cell `y_l` of the decreasing chain,

* `row2 l = l + #{i | row i < row2 l}`,
* `col2 l = (3 - l) + #{i | col i < col2 l}`.

The file also records the resulting "initial segment"/"final segment" descriptions:
`row2 j < row k ↔ j < #{j | row2 j < row k}`, `col2 j < col k ↔ 4 - #{j | col2 j < col k} ≤ j`,
and the analogous facts for the other chain.

Finally `exists_split_index` is the arithmetic fact behind the insertion criterion: if
`a, b ≤ 4` and `|a - b| ≤ 1`, there is an index `l : Fin 4` with
`l ≤ a`, `l ≤ b`, `a ≤ l + 1`, `b ≤ l + 1`.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_base_cond

open Finset

/-! ## Two complementary four-element subsets of `Fin 8` -/

/-- Two injective maps `Fin 4 → Fin 8` with disjoint ranges cover `Fin 8`. -/
lemma image_union_univ {f g : Fin 4 → Fin 8}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ i j : Fin 4, f i ≠ g j) :
    (univ.image f) ∪ (univ.image g) = (univ : Finset (Fin 8)) := by
  have hcf : (univ.image f).card = 4 := by
    rw [card_image_of_injective _ hf]; simp
  have hcg : (univ.image g).card = 4 := by
    rw [card_image_of_injective _ hg]; simp
  have hdisj' : Disjoint (univ.image f) (univ.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
    exact hdisj i j (hi.trans hj.symm)
  apply Finset.eq_univ_of_card
  rw [card_union_of_disjoint hdisj', hcf, hcg]
  simp

/-! ## Initial and final segments of `Fin N` -/

/-- A downward closed finset of `Fin N` is the initial segment of its cardinality. -/
lemma mem_iff_lt_card {N : ℕ} {s : Finset (Fin N)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin N, k' < k → k' ∈ s) (k : Fin N) :
    k ∈ s ↔ k.val < s.card := by
  constructor
  · intro hk
    have hsub : Finset.Iic k ⊆ s := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact hinit k hk j hlt
      · exact hk
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro h
    by_contra hk
    have hsub : s ⊆ Finset.Iio k := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hjk
      push_neg at hjk
      rcases lt_or_eq_of_le hjk with hlt | heq
      · exact hk (hinit j hj k hlt)
      · exact hk (heq ▸ hj)
    have h' := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h'
    omega

/-- An upward closed finset of `Fin N` is the final segment of its cardinality. -/
lemma mem_iff_sub_card_le {N : ℕ} {s : Finset (Fin N)}
    (hfin : ∀ k ∈ s, ∀ k' : Fin N, k < k' → k' ∈ s) (k : Fin N) :
    k ∈ s ↔ N - s.card ≤ k.val := by
  constructor
  · intro hk
    have hsub : Finset.Ici k ⊆ s := by
      intro j hj
      rw [Finset.mem_Ici] at hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact hfin k hk j hlt
      · exact hk
    have h := Finset.card_le_card hsub
    rw [Fin.card_Ici] at h
    have hsc : s.card ≤ N := by simpa using Finset.card_le_univ s
    omega
  · intro h
    by_contra hk
    have hsub : s ⊆ Finset.Ioi k := by
      intro j hj
      rw [Finset.mem_Ioi]
      by_contra hjk
      push_neg at hjk
      rcases lt_or_eq_of_le hjk with hlt | heq
      · exact hk (hfin j hj k hlt)
      · exact hk (heq ▸ hj)
    have h' := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at h'
    omega

/-! ## The general counting identity -/

/-- If the ranges of `f` and `g` partition `Fin 8` and exactly `e k` elements of the range of
`f` lie below `f k`, then `f k` is `e k` plus the number of elements of the range of `g`
below `f k`. -/
lemma val_eq_add_card {e : Fin 4 → ℕ} {f g : Fin 4 → Fin 8}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ i j : Fin 4, f i ≠ g j)
    (hcover : (univ.image f) ∪ (univ.image g) = (univ : Finset (Fin 8)))
    (hself : ∀ k : Fin 4, (univ.filter (fun i : Fin 4 => f i < f k)).card = e k) :
    ∀ k : Fin 4, (f k).val = e k + (univ.filter (fun j : Fin 4 => g j < f k)).card := by
  intro k
  set T : Finset (Fin 8) := univ.filter (fun x : Fin 8 => x < f k) with hT
  have hTcard : T.card = (f k).val := by
    have hTeq : T = Finset.Iio (f k) := by
      ext x; simp [hT, Finset.mem_Iio]
    rw [hTeq, Fin.card_Iio]
  have hpart : T = (T ∩ (univ.image f)) ∪ (T ∩ (univ.image g)) := by
    ext x
    simp only [hT, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro hx
      have hx' : x ∈ (univ.image f) ∪ (univ.image g) := by rw [hcover]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx' with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hdisjT : Disjoint (T ∩ (univ.image f)) (T ∩ (univ.image g)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨-, hxf⟩ := Finset.mem_inter.mp hx
    obtain ⟨-, hxg⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxf
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxg
    exact hdisj i j (hi.trans hj.symm)
  have hf_eq : (T ∩ (univ.image f)).card = e k := by
    have hEq : T ∩ (univ.image f) = (univ.filter (fun i : Fin 4 => f i < f k)).image f := by
      ext x
      simp only [hT, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hx, i, hi⟩
        rw [← hi] at hx
        exact ⟨i, hx, hi⟩
      · rintro ⟨i, hi, hx⟩
        rw [hx] at hi
        exact ⟨hi, i, hx⟩
    rw [hEq, card_image_of_injective _ hf, hself k]
  have hg_eq : (T ∩ (univ.image g)).card
      = (univ.filter (fun j : Fin 4 => g j < f k)).card := by
    have hEq : T ∩ (univ.image g) = (univ.filter (fun j : Fin 4 => g j < f k)).image g := by
      ext x
      simp only [hT, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hx, j, hj⟩
        rw [← hj] at hx
        exact ⟨j, hx, hj⟩
      · rintro ⟨j, hi, hx⟩
        rw [hx] at hi
        exact ⟨hi, j, hx⟩
    rw [hEq, card_image_of_injective _ hg]
  have hsum := congrArg Finset.card hpart
  rw [hT, card_union_of_disjoint hdisjT, hf_eq, hg_eq, hTcard] at hsum
  exact hsum

/-! ## The four counting identities for the two chains -/

section Chains

variable {row row2 col col2 : Fin 4 → Fin 8}

/-- The row of `x_k` is `k` plus the number of decreasing-chain rows above it. -/
lemma row_val_eq (hrow : ∀ i j : Fin 4, i < j → row i < row j)
    (hrow2 : ∀ i j : Fin 4, i < j → row2 i < row2 j)
    (hdisj : ∀ i j : Fin 4, row i ≠ row2 j) (k : Fin 4) :
    (row k).val = k.val + (univ.filter (fun j : Fin 4 => row2 j < row k)).card := by
  have hself : ∀ k : Fin 4, (univ.filter (fun i : Fin 4 => row i < row k)).card = k.val := by
    intro k
    have hset : (univ.filter (fun i : Fin 4 => row i < row k)) = Finset.Iio k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨fun h => by
        by_contra hge
        push_neg at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact absurd h (not_lt.mpr (le_of_lt (hrow k i hlt)))
        · rw [heq] at h; exact absurd h (lt_irrefl _), fun h => hrow i k h⟩
    rw [hset, Fin.card_Iio]
  exact val_eq_add_card (e := fun k => k.val) (StrictMono.injective hrow)
    (StrictMono.injective hrow2) hdisj (image_union_univ (StrictMono.injective hrow)
      (StrictMono.injective hrow2) hdisj) hself k

/-- The column of `x_k` is `k` plus the number of decreasing-chain columns left of it. -/
lemma col_val_eq (hcol : ∀ i j : Fin 4, i < j → col i < col j)
    (hcol2 : ∀ i j : Fin 4, i < j → col2 j < col2 i)
    (hdisj : ∀ i j : Fin 4, col i ≠ col2 j) (k : Fin 4) :
    (col k).val = k.val + (univ.filter (fun j : Fin 4 => col2 j < col k)).card := by
  have hself : ∀ k : Fin 4, (univ.filter (fun i : Fin 4 => col i < col k)).card = k.val := by
    intro k
    have hset : (univ.filter (fun i : Fin 4 => col i < col k)) = Finset.Iio k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨fun h => by
        by_contra hge
        push_neg at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact absurd h (not_lt.mpr (le_of_lt (hcol k i hlt)))
        · rw [heq] at h; exact absurd h (lt_irrefl _), fun h => hcol i k h⟩
    rw [hset, Fin.card_Iio]
  exact val_eq_add_card (e := fun k => k.val) (StrictMono.injective hcol)
    (StrictAnti.injective hcol2) hdisj (image_union_univ (StrictMono.injective hcol)
      (StrictAnti.injective hcol2) hdisj) hself k

/-- The row of `y_l` is `l` plus the number of increasing-chain rows above it. -/
lemma row2_val_eq (hrow : ∀ i j : Fin 4, i < j → row i < row j)
    (hrow2 : ∀ i j : Fin 4, i < j → row2 i < row2 j)
    (hdisj : ∀ i j : Fin 4, row i ≠ row2 j) (l : Fin 4) :
    (row2 l).val = l.val + (univ.filter (fun i : Fin 4 => row i < row2 l)).card := by
  have hself : ∀ k : Fin 4, (univ.filter (fun i : Fin 4 => row2 i < row2 k)).card = k.val := by
    intro k
    have hset : (univ.filter (fun i : Fin 4 => row2 i < row2 k)) = Finset.Iio k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨fun h => by
        by_contra hge
        push_neg at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact absurd h (not_lt.mpr (le_of_lt (hrow2 k i hlt)))
        · rw [heq] at h; exact absurd h (lt_irrefl _), fun h => hrow2 i k h⟩
    rw [hset, Fin.card_Iio]
  exact val_eq_add_card (e := fun k => k.val) (StrictMono.injective hrow2)
    (StrictMono.injective hrow) (fun i j => Ne.symm (hdisj j i))
    (image_union_univ (StrictMono.injective hrow2) (StrictMono.injective hrow)
      (fun i j => Ne.symm (hdisj j i))) hself l

/-- The column of `y_l` is `3 - l` plus the number of increasing-chain columns left of it. -/
lemma col2_val_eq (hcol : ∀ i j : Fin 4, i < j → col i < col j)
    (hcol2 : ∀ i j : Fin 4, i < j → col2 j < col2 i)
    (hdisj : ∀ i j : Fin 4, col i ≠ col2 j) (l : Fin 4) :
    (col2 l).val = (3 - l.val) + (univ.filter (fun i : Fin 4 => col i < col2 l)).card := by
  have hself : ∀ k : Fin 4,
      (univ.filter (fun i : Fin 4 => col2 i < col2 k)).card = 3 - k.val := by
    intro k
    have hset : (univ.filter (fun i : Fin 4 => col2 i < col2 k)) = Finset.Ioi k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      constructor
      · intro h
        by_contra hle
        push_neg at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact absurd h (not_lt.mpr (le_of_lt (hcol2 i k hlt)))
        · rw [heq] at h; exact absurd h (lt_irrefl _)
      · intro h; exact hcol2 k i h
    rw [hset, Fin.card_Ioi]
  exact val_eq_add_card (e := fun k => 3 - k.val) (StrictAnti.injective hcol2)
    (StrictMono.injective hcol) (fun i j => Ne.symm (hdisj j i))
    (image_union_univ (StrictAnti.injective hcol2) (StrictMono.injective hcol)
      (fun i j => Ne.symm (hdisj j i))) hself l

end Chains

/-! ## Prefix and suffix descriptions -/

section Iffs

variable {row row2 col col2 : Fin 4 → Fin 8}

/-- The decreasing-chain rows below `row k` form the initial segment of size
`#{j | row2 j < row k}`. -/
lemma row2_lt_iff (hrow2 : ∀ i j : Fin 4, i < j → row2 i < row2 j)
    (k : Fin 4) (i : Fin 4) :
    (row2 i < row k) ↔
      i.val < (univ.filter (fun j : Fin 4 => row2 j < row k)).card := by
  have hinit : ∀ j ∈ (univ.filter (fun j : Fin 4 => row2 j < row k)),
      ∀ j' : Fin 4, j' < j → j' ∈ (univ.filter (fun j : Fin 4 => row2 j < row k)) := by
    intro j hj j' hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans (hrow2 j' j hlt) hj
  have := mem_iff_lt_card hinit i
  simpa using this

/-- The decreasing-chain columns left of `col k` form the final segment of size
`#{j | col2 j < col k}`. -/
lemma col2_lt_iff (hcol2 : ∀ i j : Fin 4, i < j → col2 j < col2 i)
    (k : Fin 4) (i : Fin 4) :
    (col2 i < col k) ↔
      4 - (univ.filter (fun j : Fin 4 => col2 j < col k)).card ≤ i.val := by
  have hfin : ∀ j ∈ (univ.filter (fun j : Fin 4 => col2 j < col k)),
      ∀ j' : Fin 4, j < j' → j' ∈ (univ.filter (fun j : Fin 4 => col2 j < col k)) := by
    intro j hj j' hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans (hcol2 j j' hlt) hj
  have := mem_iff_sub_card_le hfin i
  simpa using this

/-- The increasing-chain rows below `row2 l` form the initial segment of size
`#{i | row i < row2 l}`. -/
lemma row_lt_iff (hrow : ∀ i j : Fin 4, i < j → row i < row j)
    (l : Fin 4) (i : Fin 4) :
    (row i < row2 l) ↔
      i.val < (univ.filter (fun j : Fin 4 => row j < row2 l)).card := by
  have hinit : ∀ j ∈ (univ.filter (fun j : Fin 4 => row j < row2 l)),
      ∀ j' : Fin 4, j' < j → j' ∈ (univ.filter (fun j : Fin 4 => row j < row2 l)) := by
    intro j hj j' hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans (hrow j' j hlt) hj
  have := mem_iff_lt_card hinit i
  simpa using this

/-- The increasing-chain columns left of `col2 l` form the initial segment of size
`#{i | col i < col2 l}`. -/
lemma col_lt_iff (hcol : ∀ i j : Fin 4, i < j → col i < col j)
    (l : Fin 4) (i : Fin 4) :
    (col i < col2 l) ↔
      i.val < (univ.filter (fun j : Fin 4 => col j < col2 l)).card := by
  have hinit : ∀ j ∈ (univ.filter (fun j : Fin 4 => col j < col2 l)),
      ∀ j' : Fin 4, j' < j → j' ∈ (univ.filter (fun j : Fin 4 => col j < col2 l)) := by
    intro j hj j' hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans (hcol j' j hlt) hj
  have := mem_iff_lt_card hinit i
  simpa using this

end Iffs

/-! ## The arithmetic insertion index -/

/-- If `a, b ≤ 4` and `|a - b| ≤ 1` there is an index `l : Fin 4` with `l ≤ a`, `l ≤ b`,
`a ≤ l + 1` and `b ≤ l + 1`. -/
lemma exists_split_index (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4)
    (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    ∃ l : Fin 4, l.val ≤ a ∧ l.val ≤ b ∧ a ≤ l.val + 1 ∧ b ≤ l.val + 1 := by
  rcases le_or_gt a b with hle | hlt
  · rcases Nat.eq_or_lt_of_le hle with heq | hlt'
    · subst heq
      have h4 : (if a = 4 then 3 else a) < 4 := by split_ifs with h <;> omega
      refine ⟨⟨if a = 4 then 3 else a, h4⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Fin.val_mk] <;> split_ifs <;> omega
    · have hb' : b = a + 1 := by omega
      subst hb'
      refine ⟨⟨a, by omega⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.val_mk] <;> omega
  · have ha' : a = b + 1 := by omega
    subst ha'
    refine ⟨⟨b, by omega⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.val_mk] <;> omega

end Submission.Obl.FoolingSlackOne__rigid_base_cond
