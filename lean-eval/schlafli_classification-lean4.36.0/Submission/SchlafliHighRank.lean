import Submission.SchlafliWindows

noncomputable section

namespace Submission.SchlafliHighRank

open LeanEval.Geometry.SchlafliClassification
open Submission.SchlafliInvariant
open Submission.SchlafliWindows

/-- Translate the five-node panel constraint into a four-entry window of
the canonical Schläfli symbol. -/
theorem schlafliSymbol_four_entry_window {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (a : ℕ) (ha : a + 4 < d) :
    (schlafliSymbol P hP ⟨a, by omega⟩ = 3 ∧
        schlafliSymbol P hP ⟨a + 1, by omega⟩ = 3 ∧
          schlafliSymbol P hP ⟨a + 2, by omega⟩ = 3 ∧
            schlafliSymbol P hP ⟨a + 3, by omega⟩ = 3) ∨
      (schlafliSymbol P hP ⟨a, by omega⟩ = 4 ∧
        schlafliSymbol P hP ⟨a + 1, by omega⟩ = 3 ∧
          schlafliSymbol P hP ⟨a + 2, by omega⟩ = 3 ∧
            schlafliSymbol P hP ⟨a + 3, by omega⟩ = 3) ∨
      (schlafliSymbol P hP ⟨a, by omega⟩ = 3 ∧
        schlafliSymbol P hP ⟨a + 1, by omega⟩ = 3 ∧
          schlafliSymbol P hP ⟨a + 2, by omega⟩ = 3 ∧
            schlafliSymbol P hP ⟨a + 3, by omega⟩ = 4) := by
  let i : Fin d := ⟨a, by omega⟩
  let j : Fin d := ⟨a + 1, by omega⟩
  let k : Fin d := ⟨a + 2, by omega⟩
  let l : Fin d := ⟨a + 3, by omega⟩
  let r : Fin d := ⟨a + 4, by omega⟩
  have hwindow :=
    five_node_order_window
      P hP (regularDiamond P hP) (regularBaseFlag P hP)
      (i := i) (j := j) (k := k) (l := l) (r := r)
      (by simp [i, j]) (by simp [j, k])
      (by simp [k, l]) (by simp [l, r])
  simpa only [schlafliSymbol_apply, leftRank, rightRank,
    i, j, k, l, r] using hwindow

/-- Every non-endpoint Schläfli entry in dimension at least five is
three. -/
theorem schlafliSymbol_eq_three_of_internal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 5 ≤ d) (q : Fin (d - 1))
    (hqLeft : 0 < q.val) (hqRight : q.val + 2 < d) :
    schlafliSymbol P hP q = 3 := by
  by_cases hroom : q.val + 3 < d
  · let a := q.val - 1
    have ha : a + 4 < d := by
      dsimp only [a]
      omega
    have hwindow :=
      schlafliSymbol_four_entry_window P hP a ha
    have hq :
        q = (⟨a + 1, by omega⟩ : Fin (d - 1)) := by
      apply Fin.ext
      dsimp only [a]
      omega
    rw [hq]
    rcases hwindow with h | h | h <;> exact h.2.1
  · have hqTwo : 2 ≤ q.val := by
      omega
    let a := q.val - 2
    have ha : a + 4 < d := by
      dsimp only [a]
      omega
    have hwindow :=
      schlafliSymbol_four_entry_window P hP a ha
    have hq :
        q = (⟨a + 2, by omega⟩ : Fin (d - 1)) := by
      apply Fin.ext
      dsimp only [a]
      omega
    rw [hq]
    rcases hwindow with h | h | h <;> exact h.2.2.1

/-- The first entry of a high-dimensional Schläfli string is either
three or four. -/
theorem schlafliSymbol_left_endpoint {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 5 ≤ d) (q : Fin (d - 1)) (hq : q.val = 0) :
    schlafliSymbol P hP q = 3 ∨
      schlafliSymbol P hP q = 4 := by
  have hwindow :=
    schlafliSymbol_four_entry_window P hP 0 (by omega)
  have hq' :
      q = (⟨0, by omega⟩ : Fin (d - 1)) := by
    apply Fin.ext
    exact hq
  rw [hq']
  rcases hwindow with h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
  · exact Or.inl h.1

/-- The last entry of a high-dimensional Schläfli string is either
three or four. -/
theorem schlafliSymbol_right_endpoint {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 5 ≤ d) (q : Fin (d - 1)) (hq : q.val + 2 = d) :
    schlafliSymbol P hP q = 3 ∨
      schlafliSymbol P hP q = 4 := by
  let a := d - 5
  have ha : a + 4 < d := by
    dsimp only [a]
    omega
  have hwindow :=
    schlafliSymbol_four_entry_window P hP a ha
  have hq' :
      q = (⟨a + 3, by omega⟩ : Fin (d - 1)) := by
    apply Fin.ext
    dsimp only [a]
    omega
  rw [hq']
  rcases hwindow with h | h | h
  · exact Or.inl h.2.2.2
  · exact Or.inl h.2.2.2
  · exact Or.inr h.2.2.2

/-- In dimension at least five, a Schläfli entry can differ from three
only at an endpoint, where its only other value is four. -/
theorem schlafliSymbol_high_entry_classification {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 5 ≤ d) (q : Fin (d - 1)) :
    schlafliSymbol P hP q = 3 ∨
      (schlafliSymbol P hP q = 4 ∧
        (q.val = 0 ∨ q.val + 2 = d)) := by
  by_cases hleft : q.val = 0
  · rcases schlafliSymbol_left_endpoint P hP hd q hleft with
      hthree | hfour
    · exact Or.inl hthree
    · exact Or.inr ⟨hfour, Or.inl hleft⟩
  · by_cases hright : q.val + 2 = d
    · rcases schlafliSymbol_right_endpoint P hP hd q hright with
        hthree | hfour
      · exact Or.inl hthree
      · exact Or.inr ⟨hfour, Or.inr hright⟩
    · left
      apply schlafliSymbol_eq_three_of_internal P hP hd q
      · omega
      · have hqBound : q.val < d - 1 := q.isLt
        omega

end Submission.SchlafliHighRank
