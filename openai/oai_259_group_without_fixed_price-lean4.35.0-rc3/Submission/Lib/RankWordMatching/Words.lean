/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! Signed words and their evaluation, as used in Section 6. -/

namespace Submission.Lib.RankWordMatching

abbrev Word (V : Type*) := List (V × Bool)

variable {V G : Type*} [Group G]

def letterValue (x : V → G) (d : V × Bool) : G :=
  if d.2 then x d.1 else (x d.1)⁻¹

def value (x : V → G) (w : Word V) : G :=
  (w.map (letterValue x)).prod

def inverseLetter (d : V × Bool) : V × Bool := (d.1, !d.2)

def inverseWord (w : Word V) : Word V := w.reverse.map inverseLetter

@[simp] theorem value_nil (x : V → G) : value x [] = 1 := rfl

@[simp] theorem value_cons (x : V → G) (d : V × Bool) (w : Word V) :
    value x (d :: w) = letterValue x d * value x w := rfl

@[simp] theorem value_append (x : V → G) (u w : Word V) :
    value x (u ++ w) = value x u * value x w := by
  simp [value]

@[simp] theorem letterValue_inverseLetter (x : V → G) (d : V × Bool) :
    letterValue x (inverseLetter d) = (letterValue x d)⁻¹ := by
  rcases d with ⟨v, b⟩
  cases b <;> simp [letterValue, inverseLetter]

@[simp] theorem inverseLetter_inverseLetter (d : V × Bool) :
    inverseLetter (inverseLetter d) = d := by
  rcases d with ⟨v, b⟩
  cases b <;> rfl

@[simp] theorem inverseWord_nil : inverseWord ([] : Word V) = [] := rfl

@[simp] theorem inverseWord_append (u w : Word V) :
    inverseWord (u ++ w) = inverseWord w ++ inverseWord u := by
  simp [inverseWord]

@[simp] theorem inverseWord_inverseWord (w : Word V) :
    inverseWord (inverseWord w) = w := by
  simp [inverseWord, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem length_inverseWord (w : Word V) :
    (inverseWord w).length = w.length := by
  simp [inverseWord]

@[simp] theorem value_inverseWord (x : V → G) (w : Word V) :
    value x (inverseWord w) = (value x w)⁻¹ := by
  induction w with
  | nil => simp
  | cons d w ih =>
    have hw : inverseWord (d :: w) = inverseWord w ++ [inverseLetter d] := by
      simp [inverseWord]
    simp [hw, ih]

theorem value_rotate_of_value_eq_one (x : V → G) (u w : Word V)
    (h : value x (u ++ w) = 1) : value x (w ++ u) = 1 := by
  simp only [value_append] at h ⊢
  rw [mul_eq_one_iff_eq_inv.mp h, mul_inv_cancel]

theorem value_rotate_eq_one (x : V → G) (w : Word V)
    (hw : value x w = 1) (start : ℕ) : value x (w.rotate start) = 1 := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply value_rotate_of_value_eq_one
  simpa only [List.take_append_drop] using hw

theorem value_isRotated_eq_one (x : V → G) {u w : Word V}
    (hu : value x u = 1) (h : u.IsRotated w) : value x w = 1 := by
  obtain ⟨start, rfl⟩ := h
  exact value_rotate_eq_one x u hu start

/-- The inverse of the complement of a null relator has the value of the
chosen interval. The complement is read in its cyclic order. -/
theorem value_interval_complement (x : V → G) (a q b : Word V)
    (h : value x (a ++ q ++ b) = 1) :
    value x (inverseWord (b ++ a)) = value x q := by
  have hr := value_rotate_of_value_eq_one x a (q ++ b) (by simpa [List.append_assoc] using h)
  simp only [value_append] at hr
  have hc : value x q * value x (b ++ a) = 1 := by
    simpa only [value_append, mul_assoc] using hr
  simpa only [value_inverseWord] using (eq_inv_of_mul_eq_one_left hc).symm

/-- Only the length of the matching interval is needed for the bound on
the original-alphabet complement. -/
theorem short_complement (a q b : Word V)
    (hlen : (a ++ q ++ b).length = 100) (hlong : 88 ≤ q.length)
    (hproper : q.length < 100) :
    1 ≤ (inverseWord (b ++ a)).length ∧
      (inverseWord (b ++ a)).length ≤ 12 := by
  simp only [List.length_append] at hlen
  simp only [length_inverseWord, List.length_append]
  omega

section Exterior

variable [DecidableEq V]

/-- Exterior occurrences, with their multiplicities and signs retained. -/
def exterior (A : Finset V) (w : Word V) : Word V :=
  w.filter (fun d => decide (d.1 ∉ A))

@[simp] theorem exterior_nil (A : Finset V) : exterior A [] = [] := rfl

@[simp] theorem exterior_append (A : Finset V) (u w : Word V) :
    exterior A (u ++ w) = exterior A u ++ exterior A w := by
  simp [exterior]

theorem exterior_cons_of_not_mem (A : Finset V) (d : V × Bool) (w : Word V)
    (hd : d.1 ∉ A) : exterior A (d :: w) = d :: exterior A w := by
  simp [exterior, hd]

theorem length_exterior_le (A : Finset V) (w : Word V) :
    (exterior A w).length ≤ w.length := List.length_filter_le _ _

theorem length_exterior_rotate (A : Finset V) (w : Word V) (start : ℕ) :
    (exterior A (w.rotate start)).length = (exterior A w).length := by
  exact (List.Perm.filter _ (List.rotate_perm w start)).length_eq

theorem length_exterior_isRotated (A : Finset V) {u w : Word V}
    (h : u.IsRotated w) : (exterior A u).length = (exterior A w).length := by
  exact (List.Perm.filter _ h.perm).length_eq

omit [DecidableEq V] in
theorem nodup_inverseWord_indices (w : Word V) (hw : (w.map Prod.fst).Nodup) :
    ((inverseWord w).map Prod.fst).Nodup := by
  simpa [inverseWord, List.map_map, List.map_reverse, inverseLetter,
    Function.comp_def] using hw

theorem nodup_exterior_indices (A : Finset V) (w : Word V)
    (hw : (w.map Prod.fst).Nodup) : ((exterior A w).map Prod.fst).Nodup := by
  have hs : (exterior A w).Sublist w := List.filter_sublist
  exact hw.sublist (hs.map _)

theorem exterior_inverseWord (A : Finset V) (w : Word V) :
    exterior A (inverseWord w) = inverseWord (exterior A w) := by
  simp [exterior, inverseWord, List.filter_map, List.filter_reverse,
    inverseLetter, Function.comp_def]
  rfl

end Exterior

end Submission.Lib.RankWordMatching
