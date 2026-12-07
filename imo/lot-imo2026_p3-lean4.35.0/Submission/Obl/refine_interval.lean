import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.refine_interval`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.refine_interval`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/refine_interval/`
belong to this obligation.
-/

namespace Submission.Obl.refine_interval

/-- Auxiliary statement, proved by induction on the block list: if `a < b` and `bl` is a list
of positive reals summing to `b - a`, the interior partial sums of `bl` starting at `a` form a
finset `P ⊆ (a,b)` with `P.card = bl.length - 1` whose consecutive differences, together with the
endpoints, give back `bl`. -/
theorem refine_aux (a b : ℝ) (bl : List ℝ) (hab : a < b)
    (hpos : ∀ x ∈ bl, 0 < x) (hsum : bl.sum = b - a) :
    ∃ P : Finset ℝ, (↑P ⊆ Set.Ioo a b) ∧ P.card = bl.length - 1 ∧
      List.Perm (List.zipWith (fun x y => y - x)
        (a :: (P.sort (fun x y => x ≤ y)) ++ [b])
        ((P.sort (fun x y => x ≤ y)) ++ [b])) bl := by
  induction bl generalizing a b with
  | nil =>
    simp only [List.sum_nil] at hsum
    linarith
  | cons x xs ih =>
    have hx : 0 < x := hpos x (by simp)
    cases xs with
    | nil =>
      have hxa : x = b - a := by simpa using hsum
      refine ⟨∅, by simp, by simp, ?_⟩
      simp [← hxa]
    | cons y ys =>
      have hpos' : ∀ z ∈ y :: ys, 0 < z := fun z hz => hpos z (by simp [hz])
      have hsum' : (y :: ys).sum = b - (a + x) := by
        simp only [List.sum_cons] at hsum ⊢
        linarith
      have hb' : a + x < b := by
        have hp : 0 < (y :: ys).sum := List.sum_pos (y :: ys) hpos' (by simp)
        linarith
      obtain ⟨P', hsub', hcard', hperm'⟩ := ih (a + x) b hb' hpos' hsum'
      have hnotmem : (a + x) ∉ P' := by
        intro hmem
        have h1 := hsub' hmem
        exact absurd h1.1 (lt_irrefl (a + x))
      have hle : ∀ z ∈ P', a + x ≤ z := by
        intro z hz
        have h1 := hsub' hz
        linarith [h1.1]
      refine ⟨insert (a + x) P', ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact ⟨by linarith, hb'⟩
        · have h1 := hsub' hz
          exact ⟨by linarith [h1.1], h1.2⟩
      · rw [Finset.card_insert_of_notMem hnotmem, hcard']
        simp only [List.length_cons]
        omega
      · rw [Finset.sort_insert (r := fun x y => x ≤ y) hle hnotmem]
        have hzip : List.zipWith (fun x y => y - x)
            (a :: ((a + x) :: P'.sort (fun x y => x ≤ y)) ++ [b])
            (((a + x) :: P'.sort (fun x y => x ≤ y)) ++ [b])
            = x :: List.zipWith (fun x y => y - x)
                (((a + x) :: P'.sort (fun x y => x ≤ y)) ++ [b])
                (P'.sort (fun x y => x ≤ y) ++ [b]) := by
          simp
        rw [hzip]
        exact hperm'.cons x

end Submission.Obl.refine_interval

theorem Submission.refine_interval : ∀ (a b : ℝ) (bl : List ℝ), a < b → (∀ x ∈ bl, 0 < x) → bl.sum = b - a → ∃ P : Finset ℝ, (↑P ⊆ Set.Ioo a b) ∧ P.card = bl.length - 1 ∧ List.Perm (List.zipWith (fun x y => y - x) (a :: (P.sort (fun x y => x ≤ y)) ++ [b]) ((P.sort (fun x y => x ≤ y)) ++ [b])) bl := by
  intro a b bl hab hpos hsum
  exact Submission.Obl.refine_interval.refine_aux a b bl hab hpos hsum
