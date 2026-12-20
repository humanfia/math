import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__partition
import Submission.Obl.FoolingSlackLD5__level_seg
import Submission.Obl.FoolingSlackLD5__quadrant
import Submission.Obl.FoolingSlackLD5__boxes
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.levels`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackLD5__levels`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackLD5__levels/`
belong to this obligation.
-/

theorem Submission.FoolingSlackLD5.levels : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∃ k m u v : ℕ, u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) := by
  intro n hn all_black hcard hinjrow hinjcol L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
  -- Stage 1: the partition of the board and the four count identities.
  obtain ⟨hdisj, hcntI, hcntJ, hpcntI, hpcntJ⟩ :=
    Submission.FoolingSlackLD5.partition n hn all_black hcard hinjrow hinjcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
  -- Stage 2: the levels never vanish and there are k, m with the two level equivalences.
  obtain ⟨k, m, hnzI, hnzJ, hk, hm⟩ :=
    Submission.FoolingSlackLD5.level_seg n hn all_black hcard hinjrow hinjcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
      ⟨hdisj, hcntI, hcntJ, hpcntI, hpcntJ⟩
  -- Stage 3: the four cross inequalities.
  obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ :=
    Submission.FoolingSlackLD5.quadrant n hn all_black hcard hinjrow hinjcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
      ⟨hdisj, hcntI, hcntJ, hpcntI, hpcntJ⟩ k m
      ⟨hnzI, hnzJ, hk, hm⟩
  -- Stage 4: the row and column boxes and the boundary 1 <= u, v <= n.
  obtain ⟨⟨hu1, hun, hv1, hvn⟩, hboxI, hboxJ⟩ :=
    Submission.FoolingSlackLD5.boxes n hn all_black hcard hinjrow hinjcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
      ⟨hdisj, hcntI, hcntJ, hpcntI, hpcntJ⟩ k m (k + m) (k + (D - m)) rfl rfl
      ⟨hnzI, hnzJ, hk, hm⟩
      ⟨hQ1, hQ2, hQ3, hQ4⟩
  exact ⟨k, m, k + m, k + (D - m), rfl, rfl, hu1, hun, hv1, hvn, hk, hm, hboxI, hboxJ⟩
