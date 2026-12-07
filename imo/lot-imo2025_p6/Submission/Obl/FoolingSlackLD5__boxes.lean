import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__boxes.Main
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.boxes`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackLD5__boxes`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackLD5__boxes/`
belong to this obligation.
-/

theorem Submission.FoolingSlackLD5.boxes : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card = D + i.val - (col i).val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card = (col2 j).val - (D - 1 - j.val)) → ∀ k m u v : ℕ, u = k + m → v = k + (D - m) → (∀ i : Fin L, (row i).val + (col i).val ≠ D + 2 * i.val) ∧ (∀ j : Fin D, (row2 j).val + D - 1 ≠ (col2 j).val + 2 * j.val) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) → (∀ i : Fin L, ∀ j : Fin D, k ≤ i.val → j.val < m → (row2 j).val < (row i).val) ∧ (∀ i : Fin L, ∀ j : Fin D, i.val < k → m ≤ j.val → (row i).val < (row2 j).val) ∧ (∀ i : Fin L, ∀ j : Fin D, k ≤ i.val → m ≤ j.val → (col2 j).val < (col i).val) ∧ (∀ i : Fin L, ∀ j : Fin D, i.val < k → j.val < m → (col i).val < (col2 j).val) → ((1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val))) := by
  intro n hn all_black hcard hrowuniq hcoluniq L D row col row2 col2 hI hIrow hIcol
    hJ hJrow hJcol hLmax hDmax hsum hcover h5 hcounts k m u v hu hv hlevel hcross
  obtain ⟨hdisj, hA, hB, hC, hD⟩ := hcounts
  obtain ⟨hne_d, hne_e, hk, hm⟩ := hlevel
  obtain ⟨hA_up, hB_up, hC_up, hD_up⟩ := hcross
  let c : Submission.Obl.FoolingSlackLD5__boxes.Ctx n :=
    { hn := hn, black := all_black, hcard := hcard, hrowuniq := hrowuniq, hcoluniq := hcoluniq
      L := L, D := D, row := row, col := col, row2 := row2, col2 := col2
      hI := hI, hIrow := hIrow, hIcol := hIcol, hJ := hJ, hJrow := hJrow, hJcol := hJcol
      hLmax := hLmax, hDmax := hDmax, hsum := hsum, hcover := hcover, h5 := h5
      hdisj := hdisj, hA := hA, hB := hC, hC := hB, hD := hD }
  let q : Submission.Obl.FoolingSlackLD5__boxes.Quad c :=
    { k := k, m := m, u := u, v := v, hu := hu, hv := hv, hne_d := hne_d, hne_e := hne_e
      hk := hk, hm := hm, hA_up := hA_up, hB_up := hB_up, hC_up := hC_up, hD_up := hD_up }
  exact Submission.Obl.FoolingSlackLD5__boxes.boxes_main c q
