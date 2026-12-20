import Mathlib
import ChallengeDeps

/-!
# Block counts of rows of coins

For a word `l : List Coin`, `nb l` is the number of maximal blocks (runs of equal
consecutive letters) of `l`, i.e. the length of `l.destutter (· ≠ ·)`.

Main result:

* `nb_append`: `nb (u ++ v) + eps u v = nb u + nb v`, where `eps u v` is `1` exactly
  when both `u` and `v` are nonempty and the last letter of `u` equals the first
  letter of `v`.
-/

namespace Submission.Lib.RowBlocks

open Imo2022P1

/-- The number of maximal blocks of equal coins of a word. -/
def nb (l : List Coin) : ℕ := (l.destutter (fun x y => x ≠ y)).length

/-- `eps u v` is `1` when `u` and `v` are nonempty and the last letter of `u` equals
the first letter of `v`, and `0` otherwise. -/
def eps (u v : List Coin) : ℕ :=
  match u.getLast?, v.head? with
  | some x, some y => if x = y then 1 else 0
  | _, _ => 0

/-- `eps` in the two-element-match form used by the frozen split statements. -/
lemma eps_eq_match (u v : List Coin) :
    eps u v = (match u.getLast?, v.head? with
               | some x, some y => if x = y then 1 else 0
               | _, _ => 0) := rfl

lemma nb_nil : nb [] = 0 := rfl

lemma nb_cons (a : Coin) (l : List Coin) :
    nb (a :: l) = if l.head? = some a then nb l else nb l + 1 := by
  cases l with
  | nil => simp [nb]
  | cons b t =>
    by_cases h : a = b
    · subst h
      simp [nb, List.destutter_cons']
    · have h' : ¬ (b = a) := fun hh => h hh.symm
      simp [nb, h, h', List.destutter_cons']

lemma eps_nil_left (l : List Coin) : eps [] l = 0 := rfl

lemma eps_nil_right (l : List Coin) : eps l [] = 0 := by
  cases l <;> rfl

lemma eps_cons_cons (a b : Coin) (t l : List Coin) : eps (a :: b :: t) l = eps (b :: t) l := rfl

lemma eps_cons_head (a : Coin) (l : List Coin) :
    eps [a] l = if l.head? = some a then 1 else 0 := by
  cases l with
  | nil => rfl
  | cons b t => cases a <;> cases b <;> rfl

lemma eps_le_one (u v : List Coin) : eps u v ≤ 1 := by
  cases u with
  | nil => simp [eps_nil_left]
  | cons a u =>
    cases u with
    | nil =>
      rw [eps_cons_head]
      split_ifs <;> omega
    | cons b u' => rw [eps_cons_cons]; exact eps_le_one (b :: u') v

/-- The number of blocks of a concatenation, with the correction term. -/
theorem nb_append (u v : List Coin) : nb (u ++ v) + eps u v = nb u + nb v := by
  induction u with
  | nil => simp [nb, eps_nil_left]
  | cons a u ih =>
    rw [List.cons_append, nb_cons]
    cases u with
    | nil =>
      rw [List.nil_append, eps_cons_head]
      have hnb : nb [a] = 1 := rfl
      rw [hnb]
      by_cases h : v.head? = some a
      · rw [if_pos h, if_pos h]; omega
      · rw [if_neg h, if_neg h]; omega
    | cons b t =>
      rw [List.cons_append] at ih
      rw [eps_cons_cons, List.cons_append]
      by_cases h : a = b
      · subst h
        rw [if_pos (show ((a :: (t ++ v))).head? = some a from rfl)]
        have e : nb (a :: a :: t) = nb (a :: t) := by rw [nb_cons]; simp
        rw [e]
        exact ih
      · have hcond : ¬((b :: (t ++ v)).head? = some a) := by
          rw [List.head?_cons]
          exact fun hh => h (Option.some.inj hh).symm
        rw [if_neg hcond]
        have e : nb (a :: b :: t) = nb (b :: t) + 1 := by
          rw [nb_cons]
          rw [if_neg (by rw [List.head?_cons]; exact fun hh => h (Option.some.inj hh).symm)]
        rw [e]
        omega

/-- The number of blocks is subadditive over concatenation. -/
theorem nb_append_le (u v : List Coin) : nb (u ++ v) ≤ nb u + nb v := by
  have h := nb_append u v
  omega

/-- If `eps u v = 0`, the block counts add up exactly. -/
theorem nb_append_eq (u v : List Coin) (h : eps u v = 0) : nb (u ++ v) = nb u + nb v := by
  have h' := nb_append u v
  omega

end Submission.Lib.RowBlocks
