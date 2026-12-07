import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__levels
import Submission.Obl.FoolingSlackLD5__flags
import Submission.Obl.FoolingSlackLD5__sep_cross
import Submission.Obl.FoolingSlackLD5__sep_row
import Submission.Obl.FoolingSlackLD5__center
import Submission.Obl.FoolingSlackOne__rigid_step_LD5.Defs
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_step_LD5`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_step_LD5`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_step_LD5/`
belong to this obligation.
-/

theorem Submission.FoolingSlackOne.rigid_step_LD5 : ∀ (n : ℕ), 9 ≤ n → (∀ (m : ℕ), 2 ≤ m → m < n → ∀ (all_black : Finset (Imo2025P6.Point m)), all_black.card = m → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin m) (row2 col2 : Fin D → Fin m), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin m), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin m), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = m → (∀ x : Imo2025P6.Point m, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point m, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin m) (col' : Fin L → Fin m), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin m) (col' : Fin D → Fin m), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ∃ S : Finset (Imo2025P6.Point m), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = m - 1 + L + D - 2) → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (5 ≤ L ∧ 5 ≤ D) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n hn ih all_black hcard hrow hcol L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover hess h5
  obtain ⟨k, m, u, v, hkm, hvm, hu1, hun, hv1, hvn, hkdef, hmdef, hkI, hmJ⟩ :=
    Submission.FoolingSlackLD5.levels n hn all_black hcard hrow hcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
  have hstruct : u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧
      (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧
      (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧
      (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧
      (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) :=
    ⟨hkm, hvm, hu1, hun, hv1, hvn, hkdef, hmdef, hkI, hmJ⟩
  let S : Finset (Imo2025P6.Point n) :=
    Submission.Obl.FoolingSlackOne__rigid_step_LD5.flagSet row col row2 col2 k m
  have hS : ∀ z : Imo2025P6.Point n, z ∈ S ↔
      Submission.Obl.FoolingSlackOne__rigid_step_LD5.FlagPred row col row2 col2 k m z := by
    intro z
    exact Submission.Obl.FoolingSlackOne__rigid_step_LD5.mem_flagSet row col row2 col2 k m z
  have hflags :=
    Submission.FoolingSlackLD5.flags n hn all_black hcard hrow hcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5 k m u v hstruct S hS
  obtain ⟨hcardS, hwhiteS⟩ := hflags
  have hcross :=
    Submission.FoolingSlackLD5.sep_cross n hn all_black hcard hrow hcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5 k m u v hstruct S hS
  have hrowsep :=
    Submission.FoolingSlackLD5.sep_row n hn all_black hcard hrow hcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5 k m u v hstruct S hS
  let z0 : Imo2025P6.Point n := (⟨u - 1, by omega⟩, ⟨v - 1, by omega⟩)
  have hz0u : z0.1.val + 1 = u := by
    have h := Nat.sub_add_cancel hu1
    simpa [z0] using h
  have hz0v : z0.2.val + 1 = v := by
    have h := Nat.sub_add_cancel hv1
    simpa [z0] using h
  have hcenter :=
    Submission.FoolingSlackLD5.center n hn all_black hcard hrow hcol L D row col row2 col2
      hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5 k m u v hstruct S hS z0 hz0u hz0v
  obtain ⟨hz0white, hz0notS, hz0sep⟩ := hcenter
  refine ⟨S ∪ {z0}, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hwhiteS z hz
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact hz0white
  · intro z hz z' hz' hne
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz' with hz' | hz'
      · by_cases hr : z.1.val = z'.1.val
        · exact hrowsep z hz z' hz' hne hr
        · exact hcross z hz z' hz' hne hr
      · rw [Finset.mem_singleton] at hz'
        subst hz'
        exact hz0sep z hz
    · rw [Finset.mem_singleton] at hz
      subst hz
      rcases Finset.mem_union.mp hz' with hz' | hz'
      · obtain ⟨b, hb, hbox⟩ := hz0sep z' hz'
        exact ⟨b, hb, Submission.Obl.FoolingSlackOne__rigid_step_LD5.box_comm hbox⟩
      · rw [Finset.mem_singleton] at hz'
        subst hz'
        exact absurd rfl hne
  · have hunion : S ∪ {z0} = insert z0 S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    rw [hunion, Finset.card_insert_of_notMem hz0notS, hcardS]
    omega
