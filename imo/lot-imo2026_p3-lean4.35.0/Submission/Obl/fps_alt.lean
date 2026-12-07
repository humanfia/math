import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.fps_alt`

Twice the first-player share of a list equals its total sum plus the alternating
sum of its entries in decreasing order.

The first-player share is the sum of the entries at the even positions
(0-indexed) of the list sorted non-increasingly.  For an arbitrary list `y` we
prove the elementary identity
`2 * (even-position sum of y) = y.sum + y.alternatingSum`, and then apply it to
`y = L.mergeSort (· ≥ ·)`, whose sum is that of `L` because sorting only
permutes the entries.

The two ingredients are `evSum`, which sums the entries whose index has a fixed
parity relative to a starting offset, and the invariance of that sum under
shifting the starting offset by two (`evSum_shift`).
-/

namespace Submission.Obl.fps_alt

/-- The sum of the entries of `y` whose index `i` satisfies `(n + i) % 2 = 0`,
i.e. the entries at the even positions relative to the starting index `n`. -/
def evSum (n : ℕ) (y : List ℝ) : ℝ :=
  (((y.zipIdx n).filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map (fun p => p.1)).sum

/-- Starting the index numbering two positions later does not change the parity
of the indices, so it does not change the entries selected by `evSum`. -/
lemma zipIdx_add_two (y : List ℝ) (n : ℕ) :
    y.zipIdx (n + 2) = (y.zipIdx n).map (fun p : ℝ × ℕ => (p.1, p.2 + 2)) := by
  rw [Nat.add_comm n 2, ← List.map_snd_add_zipIdx_eq_zipIdx (l := y) (n := 2) (k := n)]
  rfl

lemma map_fst_filter_even_zipIdx_shift (y : List ℝ) (n : ℕ) :
    ((y.zipIdx (n + 2)).filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map (fun p => p.1)
      = ((y.zipIdx n).filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map (fun p => p.1) := by
  rw [zipIdx_add_two, List.filter_map, List.map_map]
  have h1 : ((fun p : ℝ × ℕ => p.1) ∘ fun p : ℝ × ℕ => (p.1, p.2 + 2))
      = (fun p : ℝ × ℕ => p.1) := rfl
  rw [h1]
  have h2 : List.filter ((fun p : ℝ × ℕ => p.2 % 2 = 0) ∘ fun p : ℝ × ℕ => (p.1, p.2 + 2))
        (y.zipIdx n)
      = List.filter (fun p : ℝ × ℕ => p.2 % 2 = 0) (y.zipIdx n) := by
    apply List.filter_congr
    intro p _
    simp [Function.comp_apply]
  rw [h2]

lemma evSum_shift (y : List ℝ) (n : ℕ) : evSum (n + 2) y = evSum n y := by
  unfold evSum
  rw [map_fst_filter_even_zipIdx_shift]

/-- Peeling the first two entries of a list: the even-position sum picks up the
first entry and continues with the remaining list. -/
lemma evSum_zero_cons_cons (a b : ℝ) (t : List ℝ) :
    evSum 0 (a :: b :: t) = a + evSum 2 t := by
  unfold evSum
  rw [List.zipIdx_cons, List.zipIdx_cons]
  norm_num [List.filter_cons]

/-- The key identity: twice the even-position sum of a list is its total sum
plus its alternating sum. -/
lemma two_mul_evSum_zero : ∀ (y : List ℝ),
    2 * evSum 0 y = y.sum + y.alternatingSum
  | [] => by simp [evSum]
  | [a] => by simp [evSum]; ring
  | a :: b :: t => by
      rw [evSum_zero_cons_cons, evSum_shift t 0]
      simp only [List.sum_cons, List.alternatingSum_cons_cons']
      have ih := two_mul_evSum_zero t
      linarith [ih]

end Submission.Obl.fps_alt

theorem Submission.fps_alt : ∀ (L : List ℝ), 2 * LiuBangXiangYu.firstPlayerShare L = L.sum + List.alternatingSum (L.mergeSort (· ≥ ·)) := by
  intro L
  have hperm : (L.mergeSort (· ≥ ·)).Perm L := List.mergeSort_perm L _
  have hsum : (L.mergeSort (· ≥ ·)).sum = L.sum := hperm.sum_eq
  have hfps : LiuBangXiangYu.firstPlayerShare L = Submission.Obl.fps_alt.evSum 0 (L.mergeSort (· ≥ ·)) := by
    unfold LiuBangXiangYu.firstPlayerShare Submission.Obl.fps_alt.evSum
    rfl
  rw [hfps, Submission.Obl.fps_alt.two_mul_evSum_zero, hsum]
