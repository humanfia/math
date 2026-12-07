import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_L4_cut
import Submission.Obl.FoolingSlackOne__rigid_L4_build
import Submission.Obl.FoolingSlackOne__rigid_L4_sep
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_step_L4`

The `L = 4` case of the rigid step, from the three children of the split: the cut lemma
(`rigid_L4_cut`) gives a cut `(u,v)`; every cell of the increasing chain is northwest or
southeast of it and every cell of the decreasing chain is northeast or southwest of it.
The candidate set is the centre cell `(u-1,v-1)` plus, for every black cell, the two
flags pointing away from the cut. `rigid_L4_build` proves that it has
`n - 1 + L + D - 2 = 2n - 3` cells and no black cell, and `rigid_L4_sep` proves that it is
pairwise separated.
-/

open Imo2025P6


theorem Submission.FoolingSlackOne.rigid_step_L4 : ∀ (n : ℕ), 9 ≤ n → (∀ (m : ℕ), 2 ≤ m → m < n → ∀ (all_black : Finset (Imo2025P6.Point m)), all_black.card = m → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin m) (row2 col2 : Fin D → Fin m), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin m), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin m), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = m → (∀ x : Imo2025P6.Point m, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point m, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin m) (col' : Fin L → Fin m), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin m) (col' : Fin D → Fin m), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ∃ S : Finset (Imo2025P6.Point m), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = m - 1 + L + D - 2) → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (L = 4) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  classical
  intro n hn IH all_black hcard hinj hinj2 L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover hess hL
  -- the cut
  obtain ⟨u, v, hu1, hu2, hv1, hv2, hclI, hclJ, hcentre⟩ :=
    Submission.FoolingSlackOne.rigid_L4_cut n hn all_black hcard hinj hinj2
      L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover hess hL
  -- the cardinality and whiteness of the candidate set
  obtain ⟨hcardS, hwhiteS⟩ :=
    Submission.FoolingSlackOne.rigid_L4_build n hn all_black hcard hinj hinj2
      L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover hess hL
      u v hu1 hu2 hv1 hv2 hclI hclJ hcentre
  -- the separation of the candidate set
  have hsepS : ∀ z : Imo2025P6.Point n, ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ (x.1.val < u ∧ z.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ (x.2.val < v ∧ z.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → ∀ z' : Imo2025P6.Point n, ((z'.1.val + 1 = u ∧ z'.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z'.2 ∧ (x.1.val < u ∧ z'.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z'.1.val)) ∨ (∃ x ∈ all_black, x.1 = z'.1 ∧ (x.2.val < v ∧ z'.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z'.2.val))) → z ≠ z' → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val :=
    Submission.FoolingSlackOne.rigid_L4_sep n hn all_black hcard hinj hinj2
      L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover hess hL
      u v hu1 hu2 hv1 hv2 hclI hclJ
  refine ⟨Finset.univ.filter (fun z : Imo2025P6.Point n => ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ (x.1.val < u ∧ z.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ (x.2.val < v ∧ z.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))), ?_, ?_, ?_⟩
  · intro z hz
    exact hwhiteS z (Finset.mem_filter.mp hz).2
  · intro z hz z' hz' hne
    exact hsepS z (Finset.mem_filter.mp hz).2 z' (Finset.mem_filter.mp hz').2 hne
  · exact hcardS
