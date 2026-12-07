import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_structure
import Submission.Obl.FoolingSlackOne__rigid_counts_dec.Helpers
import Submission.Obl.FoolingSlackOne__rigid_counts_dec.Insert
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.FoolingSlackOne.rigid_counts_dec`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_counts_dec`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_counts_dec/`
belong to this obligation.
-/

theorem Submission.FoolingSlackOne.rigid_counts_dec : ∀ (n : ℕ), 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ((∀ j : Fin D, j.val ≤ 1 → (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)).card = 0) ∧ (∀ j : Fin D, D - 2 ≤ j.val → (Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)).card = 0) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val)).card + (Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val)).card ≤ L - 2)) := by
  intro n hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hmaxL hmaxD hLD hess
  -- The two chains cover all black cells (`rigid_structure`, o080)
  have hcover : ∀ x : Imo2025P6.Point n, x ∈ all_black →
      (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x) :=
    Submission.FoolingSlackOne.rigid_structure n hn all_black hcard hrowinj hcolinj
      L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hess
  -- ... hence they are disjoint (`L + D = n = all_black.card`)
  have hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j) :=
    Submission.Obl.FoolingSlackOne__rigid_counts_dec.chains_disjoint
      hcard hLD hI hJ hIrow hJrow hcover
  have hinjI : Function.Injective (fun i : Fin L => (row i, col i)) :=
    Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_chain_injective hIrow
  have hinjJ : Function.Injective (fun j : Fin D => (row2 j, col2 j)) :=
    Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_injective hJrow
  refine ⟨?_, ?_, ?_⟩
  · -- Goal 1: no cell of `I` is above-right of `e 0` or `e 1`.
    intro j hj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i - ⟨hrij, hcji⟩
    have hcases : j.val = 0 ∨ j.val = 1 := by omega
    rcases hcases with h0 | h1
    · -- j = 0: prepend `c i` to `J`, contradicting maximality of `D`
      have hD : 0 < D := by have := j.isLt; omega
      have hj0 : j = ⟨0, hD⟩ := Fin.ext (by simpa using h0)
      rw [hj0] at hrij hcji
      obtain ⟨r', c', hmem, hrow', hcol'⟩ :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.exists_dec_chain_prepend_zero
          (n := n) hD hJ hJrow hJcol (hI i) (Fin.lt_def.mpr hrij) (Fin.lt_def.mpr hcji)
      have := hmaxD (D + 1) r' c' hmem hrow' hcol'
      omega
    · -- j = 1: replace `e 0` by `c i`; the resulting `D`-chain avoids `e 0`
      have hD : 0 < D := by have := j.isLt; omega
      have h1' : 1 < D := by have := j.isLt; omega
      have hj1 : j = ⟨1, h1'⟩ := Fin.ext (by simpa using h1)
      rw [hj1] at hrij hcji
      have hrow2mono : Monotone row2 := StrictMono.monotone hJrow
      have hcol2anti : Antitone col2 := StrictAnti.antitone hJcol
      have hleft_r : ∀ i' : Fin D, i' < (⟨0, hD⟩ : Fin D) → row2 i' < row i := by
        intro i' hi'
        have h : (i' : ℕ) < 0 := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simpa using h'
        omega
      have hright_r : ∀ i' : Fin D, (⟨0, hD⟩ : Fin D) < i' → row i < row2 i' := by
        intro i' hi'
        have h1le_nat : (1 : ℕ) ≤ (i' : ℕ) := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simp only [Fin.val_mk] at h'
          omega
        have h1le : (⟨1, h1'⟩ : Fin D) ≤ i' := by
          rw [Fin.le_def]
          simpa using h1le_nat
        exact lt_of_lt_of_le (Fin.lt_def.mpr hrij) (hrow2mono h1le)
      have hleft_c : ∀ i' : Fin D, i' < (⟨0, hD⟩ : Fin D) → col i < col2 i' := by
        intro i' hi'
        have h : (i' : ℕ) < 0 := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simpa using h'
        omega
      have hright_c : ∀ i' : Fin D, (⟨0, hD⟩ : Fin D) < i' → col2 i' < col i := by
        intro i' hi'
        have h1le_nat : (1 : ℕ) ≤ (i' : ℕ) := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simp only [Fin.val_mk] at h'
          omega
        have h1le : (⟨1, h1'⟩ : Fin D) ≤ i' := by
          rw [Fin.le_def]
          simpa using h1le_nat
        exact lt_of_le_of_lt (hcol2anti h1le) (Fin.lt_def.mpr hcji)
      obtain ⟨hrow', hcol'⟩ :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_update
          (k := (⟨0, hD⟩ : Fin D)) (ry := row i) (cy := col i)
          hJrow hJcol hleft_r hright_r hleft_c hright_c
      refine hess (row2 ⟨0, hD⟩, col2 ⟨0, hD⟩) (hJ ⟨0, hD⟩) ⟨?_, ?_⟩
      · exact ⟨row, col, hI, hIrow, hIcol, fun i' => hdisj i' ⟨0, hD⟩⟩
      · refine ⟨Function.update row2 ⟨0, hD⟩ (row i),
                Function.update col2 ⟨0, hD⟩ (col i), ?_, hrow', hcol', ?_⟩
        · intro a
          rcases eq_or_ne a (⟨0, hD⟩ : Fin D) with ha | ha
          · rw [ha, Function.update_self, Function.update_self]
            exact hI i
          · rw [Function.update_of_ne ha, Function.update_of_ne ha]
            exact hJ a
        · intro a
          rcases eq_or_ne a (⟨0, hD⟩ : Fin D) with ha | ha
          · rw [ha, Function.update_self, Function.update_self]
            exact hdisj i ⟨0, hD⟩
          · rw [Function.update_of_ne ha, Function.update_of_ne ha]
            intro h
            exact ha (hinjJ h)
  · -- Goal 2: no cell of `I` is below-left of `e (D-1)` or `e (D-2)`.
    intro j hj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i - ⟨hrij, hcji⟩
    have hcases : j.val = D - 1 ∨ (2 ≤ D ∧ j.val = D - 2) := by omega
    rcases hcases with hlast | ⟨hD2, hdm2⟩
    · -- j = D-1: append `c i` to `J`, contradicting maximality of `D`
      have hlt : D - 1 < D := by omega
      have hjD : j = ⟨D - 1, hlt⟩ := Fin.ext (by simpa using hlast)
      rw [hjD] at hrij hcji
      have hrow2mono : Monotone row2 := StrictMono.monotone hJrow
      have hcol2anti : Antitone col2 := StrictAnti.antitone hJcol
      have hleft_r : ∀ i' : Fin D, i'.val < (⟨D, by omega⟩ : Fin (D + 1)).val → row2 i' < row i := by
        intro i' _
        have hle_nat : (i' : ℕ) ≤ D - 1 := by
          have := i'.isLt
          omega
        have hle : i' ≤ (⟨D - 1, hlt⟩ : Fin D) := by
          rw [Fin.le_def]
          simpa using hle_nat
        exact lt_of_le_of_lt (hrow2mono hle) (Fin.lt_def.mpr hrij)
      have hright_r : ∀ i' : Fin D, (⟨D, by omega⟩ : Fin (D + 1)).val ≤ i'.val → row i < row2 i' := by
        intro i' hi'
        have hi'' : D ≤ (i' : ℕ) := by simpa using hi'
        have := i'.isLt
        omega
      have hleft_c : ∀ i' : Fin D, i'.val < (⟨D, by omega⟩ : Fin (D + 1)).val → col i < col2 i' := by
        intro i' _
        have hle_nat : (i' : ℕ) ≤ D - 1 := by
          have := i'.isLt
          omega
        have hle : i' ≤ (⟨D - 1, hlt⟩ : Fin D) := by
          rw [Fin.le_def]
          simpa using hle_nat
        exact lt_of_lt_of_le (Fin.lt_def.mpr hcji) (hcol2anti hle)
      have hright_c : ∀ i' : Fin D, (⟨D, by omega⟩ : Fin (D + 1)).val ≤ i'.val → col2 i' < col i := by
        intro i' hi'
        have hi'' : D ≤ (i' : ℕ) := by simpa using hi'
        have := i'.isLt
        omega
      obtain ⟨hrow', hcol'⟩ :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_insertNth
          (k := (⟨D, by omega⟩ : Fin (D + 1))) (ry := row i) (cy := col i)
          hJrow hJcol hleft_r hright_r hleft_c hright_c
      have hmem : ∀ t : Fin (D + 1),
          (Fin.insertNth (α := fun _ => Fin n) (⟨D, by omega⟩ : Fin (D + 1)) (row i) row2 t,
           Fin.insertNth (α := fun _ => Fin n) (⟨D, by omega⟩ : Fin (D + 1)) (col i) col2 t) ∈ all_black := by
        intro t
        rcases Fin.eq_self_or_eq_succAbove (⟨D, by omega⟩ : Fin (D + 1)) t with ht | ⟨a, ht⟩
        · rw [ht, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          exact hI i
        · rw [ht, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hJ a
      have := hmaxD (D + 1)
        (Fin.insertNth (α := fun _ => Fin n) (⟨D, by omega⟩ : Fin (D + 1)) (row i) row2)
        (Fin.insertNth (α := fun _ => Fin n) (⟨D, by omega⟩ : Fin (D + 1)) (col i) col2)
        hmem hrow' hcol'
      omega
    · -- j = D-2: replace `e (D-1)` by `c i`; the resulting `D`-chain avoids `e (D-1)`
      have hlt : D - 1 < D := by omega
      have hdlt : D - 2 < D := by omega
      have hjD : j = ⟨D - 2, hdlt⟩ := Fin.ext (by simpa using hdm2)
      rw [hjD] at hrij hcji
      have hrow2mono : Monotone row2 := StrictMono.monotone hJrow
      have hcol2anti : Antitone col2 := StrictAnti.antitone hJcol
      have hleft_r : ∀ i' : Fin D, i' < (⟨D - 1, hlt⟩ : Fin D) → row2 i' < row i := by
        intro i' hi'
        have hle_nat : (i' : ℕ) ≤ D - 2 := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simp only [Fin.val_mk] at h'
          omega
        have hle : i' ≤ (⟨D - 2, hdlt⟩ : Fin D) := by
          rw [Fin.le_def]
          simpa using hle_nat
        exact lt_of_le_of_lt (hrow2mono hle) (Fin.lt_def.mpr hrij)
      have hright_r : ∀ i' : Fin D, (⟨D - 1, hlt⟩ : Fin D) < i' → row i < row2 i' := by
        intro i' hi'
        have hi'' : D - 1 < (i' : ℕ) := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simpa using h'
        have := i'.isLt
        omega
      have hleft_c : ∀ i' : Fin D, i' < (⟨D - 1, hlt⟩ : Fin D) → col i < col2 i' := by
        intro i' hi'
        have hle_nat : (i' : ℕ) ≤ D - 2 := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simp only [Fin.val_mk] at h'
          omega
        have hle : i' ≤ (⟨D - 2, hdlt⟩ : Fin D) := by
          rw [Fin.le_def]
          simpa using hle_nat
        exact lt_of_lt_of_le (Fin.lt_def.mpr hcji) (hcol2anti hle)
      have hright_c : ∀ i' : Fin D, (⟨D - 1, hlt⟩ : Fin D) < i' → col2 i' < col i := by
        intro i' hi'
        have hi'' : D - 1 < (i' : ℕ) := by
          have h' := hi'
          rw [Fin.lt_def] at h'
          simpa using h'
        have := i'.isLt
        omega
      obtain ⟨hrow', hcol'⟩ :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_update
          (k := (⟨D - 1, hlt⟩ : Fin D)) (ry := row i) (cy := col i)
          hJrow hJcol hleft_r hright_r hleft_c hright_c
      refine hess (row2 ⟨D - 1, hlt⟩, col2 ⟨D - 1, hlt⟩) (hJ ⟨D - 1, hlt⟩) ⟨?_, ?_⟩
      · exact ⟨row, col, hI, hIrow, hIcol, fun i' => hdisj i' ⟨D - 1, hlt⟩⟩
      · refine ⟨Function.update row2 ⟨D - 1, hlt⟩ (row i),
                Function.update col2 ⟨D - 1, hlt⟩ (col i), ?_, hrow', hcol', ?_⟩
        · intro a
          rcases eq_or_ne a (⟨D - 1, hlt⟩ : Fin D) with ha | ha
          · rw [ha, Function.update_self, Function.update_self]
            exact hI i
          · rw [Function.update_of_ne ha, Function.update_of_ne ha]
            exact hJ a
        · intro a
          rcases eq_or_ne a (⟨D - 1, hlt⟩ : Fin D) with ha | ha
          · rw [ha, Function.update_self, Function.update_self]
            exact hdisj i ⟨D - 1, hlt⟩
          · rw [Function.update_of_ne ha, Function.update_of_ne ha]
            intro h
            exact ha (hinjJ h)
  · -- Goal 3: for every `e j`, the number of `I`-cells above-left plus below-right
    -- of `e j` is at most `L - 2`.
    intro j
    set A : Finset (Fin L) :=
      Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val) with hA
    set B : Finset (Fin L) :=
      Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val) with hB
    have hA_mem : ∀ i : Fin L, i ∈ A ↔
        (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val := by
      intro i; rw [hA]; simp
    have hB_mem : ∀ i : Fin L, i ∈ B ↔
        (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val := by
      intro i; rw [hB]; simp
    have hrowmono : Monotone row := StrictMono.monotone hIrow
    have hcolmono : Monotone col := StrictMono.monotone hIcol
    have hA_down : ∀ i : Fin L, i ∈ A → ∀ i' : Fin L, i' ≤ i → i' ∈ A := by
      intro i hi i' hi'
      rw [hA_mem] at hi ⊢
      exact ⟨lt_of_le_of_lt (hrowmono hi') hi.1, lt_of_le_of_lt (hcolmono hi') hi.2⟩
    have hB_up : ∀ i : Fin L, i ∈ B → ∀ i' : Fin L, i ≤ i' → i' ∈ B := by
      intro i hi i' hi'
      rw [hB_mem] at hi ⊢
      exact ⟨lt_of_lt_of_le hi.1 (hrowmono hi'), lt_of_lt_of_le hi.2 (hcolmono hi')⟩
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      rw [hA_mem] at hiA
      rw [hB_mem] at hiB
      omega
    have hAcard_le : A.card ≤ L := by
      have hsub : A ⊆ Finset.univ := by rw [hA]; exact Finset.filter_subset _ _
      have h := Finset.card_le_card hsub
      simpa using h
    have hA_fwd : ∀ i : Fin L, i ∈ A → i.val < A.card := by
      intro i hi
      have hsub : (Finset.univ.filter (fun i' : Fin L => i'.val ≤ i.val)) ⊆ A := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact hA_down i hi i' hi'
      have hcard : (Finset.univ.filter (fun i' : Fin L => i'.val ≤ i.val)).card = i.val + 1 := by
        have hIic : (Finset.univ.filter (fun i' : Fin L => i'.val ≤ i.val)) = Finset.Iic i := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
        rw [hIic, Fin.card_Iic]
      have := Finset.card_le_card hsub
      omega
    have hA_seg : ∀ i : Fin L, i ∈ A ↔ i.val < A.card := by
      intro i
      constructor
      · exact hA_fwd i
      · intro hi
        have hsub : A ⊆ Finset.univ.filter (fun i' : Fin L => i'.val < A.card) := by
          intro i' hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hA_fwd i' hi'
        have heq : A = Finset.univ.filter (fun i' : Fin L => i'.val < A.card) := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt L A.card hAcard_le]
        rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
    have hBcard_le : B.card ≤ L := by
      have hsub : B ⊆ Finset.univ := by rw [hB]; exact Finset.filter_subset _ _
      have h := Finset.card_le_card hsub
      simpa using h
    have hB_fwd : ∀ i : Fin L, i ∈ B → L - B.card ≤ i.val := by
      intro i hi
      have hsub : (Finset.univ.filter (fun i' : Fin L => i.val ≤ i'.val)) ⊆ B := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact hB_up i hi i' hi'
      have hcard : (Finset.univ.filter (fun i' : Fin L => i.val ≤ i'.val)).card = L - i.val := by
        have hIci : (Finset.univ.filter (fun i' : Fin L => i.val ≤ i'.val)) = Finset.Ici i := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
        rw [hIci, Fin.card_Ici]
      have := Finset.card_le_card hsub
      omega
    have hB_seg : ∀ i : Fin L, i ∈ B ↔ L - B.card ≤ i.val := by
      intro i
      constructor
      · exact hB_fwd i
      · intro hi
        have hsub : B ⊆ Finset.univ.filter (fun i' : Fin L => L - B.card ≤ i'.val) := by
          intro i' hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hB_fwd i' hi'
        have heq : B = Finset.univ.filter (fun i' : Fin L => L - B.card ≤ i'.val) := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_le L (L - B.card) (by omega)]
          omega
        rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
    have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
    have hsum : A.card + B.card ≤ L := by
      have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
      have h := Finset.card_le_card hsub
      rw [hunion_card] at h
      simpa using h
    by_contra hcon
    push_neg at hcon
    have hge : L - 1 ≤ A.card + B.card := by omega
    rcases eq_or_lt_of_le hsum with hEq | hLt
    · -- `A.card + B.card = L`: `A ∪ B` is everything, so insert `e j` into `I`
      have hunion : A ∪ B = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [hunion_card, hEq]
        simp
      let k : Fin (L + 1) := ⟨A.card, by omega⟩
      have hkval : k.val = A.card := rfl
      have hleft_r : ∀ i : Fin L, i.val < k.val → row i < row2 j := by
        intro i hi
        have hi' : i.val < A.card := by
          have h := hi
          simpa using h
        have hiA : i ∈ A := (hA_seg i).mpr hi'
        exact Fin.lt_def.mpr ((hA_mem i).mp hiA).1
      have hright_r : ∀ i : Fin L, k.val ≤ i.val → row2 j < row i := by
        intro i hi
        have hi' : A.card ≤ i.val := by
          have h := hi
          simpa using h
        have hiA : i ∉ A := by rw [hA_seg]; omega
        have hiB : i ∈ B := by
          rcases Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ i) with h | h
          · exact absurd h hiA
          · exact h
        exact Fin.lt_def.mpr ((hB_mem i).mp hiB).1
      have hleft_c : ∀ i : Fin L, i.val < k.val → col i < col2 j := by
        intro i hi
        have hi' : i.val < A.card := by
          have h := hi
          simpa using h
        have hiA : i ∈ A := (hA_seg i).mpr hi'
        exact Fin.lt_def.mpr ((hA_mem i).mp hiA).2
      have hright_c : ∀ i : Fin L, k.val ≤ i.val → col2 j < col i := by
        intro i hi
        have hi' : A.card ≤ i.val := by
          have h := hi
          simpa using h
        have hiA : i ∉ A := by rw [hA_seg]; omega
        have hiB : i ∈ B := by
          rcases Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ i) with h | h
          · exact absurd h hiA
          · exact h
        exact Fin.lt_def.mpr ((hB_mem i).mp hiB).2
      obtain ⟨hrow', hcol'⟩ :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_chain_insertNth
          (k := k) (ry := row2 j) (cy := col2 j) hIrow hIcol hleft_r hright_r hleft_c hright_c
      have hmem : ∀ t : Fin (L + 1),
          (Fin.insertNth (α := fun _ => Fin n) k (row2 j) row t,
           Fin.insertNth (α := fun _ => Fin n) k (col2 j) col t) ∈ all_black := by
        intro t
        rcases Fin.eq_self_or_eq_succAbove k t with ht | ⟨a, ht⟩
        · rw [ht, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          exact hJ j
        · rw [ht, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hI a
      have := hmaxL (L + 1)
        (Fin.insertNth (α := fun _ => Fin n) k (row2 j) row)
        (Fin.insertNth (α := fun _ => Fin n) k (col2 j) col)
        hmem hrow' hcol'
      omega
    · -- `A.card + B.card = L - 1`: replace `c (A.card)` by `e j`
      have hEq' : A.card + B.card = L - 1 := by omega
      have hklt : A.card < L := by omega
      let k : Fin L := ⟨A.card, hklt⟩
      have hkval : k.val = A.card := rfl
      have hleft_r : ∀ i : Fin L, i < k → row i < row2 j := by
        intro i hi
        have hi' : i.val < A.card := by
          have h := hi
          rw [Fin.lt_def] at h
          rw [hkval] at h
          exact h
        exact Fin.lt_def.mpr ((hA_mem i).mp ((hA_seg i).mpr hi')).1
      have hright_r : ∀ i : Fin L, k < i → row2 j < row i := by
        intro i hi
        have hi' : A.card ≤ i.val := by
          have h := le_of_lt hi
          rw [Fin.le_def] at h
          rw [hkval] at h
          exact h
        have hiB : i ∈ B := (hB_seg i).mpr (by omega)
        exact Fin.lt_def.mpr ((hB_mem i).mp hiB).1
      have hleft_c : ∀ i : Fin L, i < k → col i < col2 j := by
        intro i hi
        have hi' : i.val < A.card := by
          have h := hi
          rw [Fin.lt_def] at h
          rw [hkval] at h
          exact h
        exact Fin.lt_def.mpr ((hA_mem i).mp ((hA_seg i).mpr hi')).2
      have hright_c : ∀ i : Fin L, k < i → col2 j < col i := by
        intro i hi
        have hi' : A.card ≤ i.val := by
          have h := le_of_lt hi
          rw [Fin.le_def] at h
          rw [hkval] at h
          exact h
        have hiB : i ∈ B := (hB_seg i).mpr (by omega)
        exact Fin.lt_def.mpr ((hB_mem i).mp hiB).2
      obtain ⟨hrow', hcol'⟩ :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_chain_update
          (k := k) (ry := row2 j) (cy := col2 j) hIrow hIcol hleft_r hright_r hleft_c hright_c
      refine hess (row k, col k) (hI k) ⟨?_, ?_⟩
      · refine ⟨Function.update row k (row2 j),
                Function.update col k (col2 j), ?_, hrow', hcol', ?_⟩
        · intro a
          rcases eq_or_ne a k with ha | ha
          · rw [ha, Function.update_self, Function.update_self]
            exact hJ j
          · rw [Function.update_of_ne ha, Function.update_of_ne ha]
            exact hI a
        · intro a
          rcases eq_or_ne a k with ha | ha
          · rw [ha, Function.update_self, Function.update_self]
            intro h
            exact hdisj k j h.symm
          · rw [Function.update_of_ne ha, Function.update_of_ne ha]
            intro h
            exact ha (hinjI h)
      · exact ⟨row2, col2, hJ, hJrow, hJcol, fun a h => hdisj k a h.symm⟩
