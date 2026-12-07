import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_counts_inc`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_counts_inc`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_counts_inc/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_counts_inc

open Finset

/-- A strictly increasing family of rows is injective. -/
theorem chain_inj {n L : ℕ} {f g : Fin L → Fin n}
    (hf : ∀ i j : Fin L, i < j → f i < f j) :
    Function.Injective (fun i : Fin L => (f i, g i)) := by
  intro i j h
  have hfij : f i = f j := by
    have := congrArg Prod.fst h
    simpa using this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hfij (ne_of_lt (hf i j hlt))
  · exact absurd hfij (ne_of_gt (hf j i hlt))

/-- **Cover and disjointness.**  Under the frozen hypotheses, the increasing chain `c` and the
decreasing chain `e` are disjoint.  The cover step `I ∪ J = B` is the part that PROOF.md §0
leaves out: a black cell on neither chain would be avoided by both, contradicting essentiality.
The cardinalities then give `|I ∩ J| = L + D - |B| = 0`. -/
theorem chain_disjoint {n L D : ℕ} {all_black : Finset (Imo2025P6.Point n)}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hcard : all_black.card = n)
    (h1 : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (h1row : ∀ i j : Fin L, i < j → row i < row j)
    (h1col : ∀ i j : Fin L, i < j → col i < col j)
    (h4 : ∀ i : Fin D, (row2 i, col2 i) ∈ all_black)
    (h4row : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (h4col : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hsum : L + D = n)
    (hess : ∀ x : Imo2025P6.Point n, x ∈ all_black →
      ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n),
            (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧
            (∀ i j : Fin L, i < j → row' i < row' j) ∧
            (∀ i j : Fin L, i < j → col' i < col' j) ∧
            (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧
         (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n),
            (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧
            (∀ i j : Fin D, i < j → row' i < row' j) ∧
            (∀ i j : Fin D, i < j → col' j < col' i) ∧
            (∀ i : Fin D, (row' i, col' i) ≠ x)))) :
    ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j) := by
  classical
  set I : Finset (Imo2025P6.Point n) := univ.image (fun i : Fin L => (row i, col i)) with hI
  set J : Finset (Imo2025P6.Point n) := univ.image (fun j : Fin D => (row2 j, col2 j)) with hJ
  have hcover : all_black ⊆ I ∪ J := by
    intro z hz
    by_contra hznot
    have hzI : ∀ i : Fin L, (row i, col i) ≠ z := by
      intro i hi
      apply hznot
      rw [← hi]
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have hzJ : ∀ j : Fin D, (row2 j, col2 j) ≠ z := by
      intro j hj
      apply hznot
      rw [← hj]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    exact hess z hz ⟨⟨row, col, h1, h1row, h1col, hzI⟩, ⟨row2, col2, h4, h4row, h4col, hzJ⟩⟩
  have hsub : I ∪ J ⊆ all_black := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact h1 i
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      exact h4 j
  have heq : I ∪ J = all_black := Subset.antisymm hsub hcover
  have hcardI : I.card = L := by
    rw [hI, card_image_of_injective _ (chain_inj h1row), card_univ]
    simp
  have hcardJ : J.card = D := by
    rw [hJ, card_image_of_injective _ (chain_inj h4row), card_univ]
    simp
  have hdisjcard : (I ∩ J).card = 0 := by
    have h := card_union_add_card_inter I J
    rw [heq, hcard, hcardI, hcardJ, hsum] at h
    omega
  have hdisj : I ∩ J = ∅ := card_eq_zero.mp hdisjcard
  intro i j hij
  have hmem : (row i, col i) ∈ I ∩ J := by
    refine mem_inter.mpr ⟨?_, ?_⟩
    · rw [hI]
      exact mem_image_of_mem _ (mem_univ i)
    · rw [hJ, hij]
      exact mem_image_of_mem _ (mem_univ j)
  rw [hdisj] at hmem
  simpa using hmem

/-- Prepending a cell strictly smaller than every cell of a strictly increasing chain keeps it
strictly increasing (as a chain on `Fin (L+1)`). -/
theorem chain_prepend {n L : ℕ} {f : Fin L → Fin n} {x : Fin n}
    (hx : ∀ i : Fin L, x < f i) (hf : ∀ i j : Fin L, i < j → f i < f j) :
    ∀ a b : Fin (L + 1), a < b →
      (Fin.cons (α := fun _ => Fin n) x f) a < (Fin.cons (α := fun _ => Fin n) x f) b := by
  rcases eq_or_ne L 0 with rfl | hL
  · intro a b hab
    simp only [Fin.lt_def] at hab
    omega
  · obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl (0 : Fin (L' + 1 + 1)))
      · rw [Fin.cons_zero, Fin.cons_succ]
        exact hx b'
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp only [Fin.lt_def, Fin.val_zero] at hab
        omega
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hf a' b' (by simpa using hab)

/-- Appending a cell strictly larger than every cell of a strictly increasing chain keeps it
strictly increasing (as a chain on `Fin (L+1)`). -/
theorem chain_append {n L : ℕ} {f : Fin L → Fin n} {x : Fin n}
    (hx : ∀ i : Fin L, f i < x) (hf : ∀ i j : Fin L, i < j → f i < f j) :
    ∀ a b : Fin (L + 1), a < b →
      (Fin.snoc (α := fun _ => Fin n) f x) a < (Fin.snoc (α := fun _ => Fin n) f x) b := by
  rcases eq_or_ne L 0 with rfl | hL
  · intro a b hab
    simp only [Fin.lt_def] at hab
    omega
  · obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
    intro a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hf a' b' (by simpa using hab)
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hx a'
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hab
        omega
      · exact absurd hab (lt_irrefl _)

/-- A strictly increasing map is monotone. -/
theorem le_of_strict {α β : Type*} [PartialOrder α] [Preorder β] {f : α → β}
    (h : ∀ a b, a < b → f a < f b) {a b : α} (hab : a ≤ b) : f a ≤ f b :=
  (show StrictMono f from h).monotone hab

/-- Replacing the entry at `p` by `x` preserves strict monotonicity when `x` sits strictly
between the neighbouring values. -/
theorem replace_strictMono {α : Type*} [LinearOrder α] {N : ℕ} {f : Fin N → α}
    (hf : ∀ i j : Fin N, i < j → f i < f j) {p : Fin N} {x : α}
    (hprev : ∀ k : Fin N, k < p → f k < x)
    (hnext : ∀ k : Fin N, p < k → x < f k) :
    ∀ i j : Fin N, i < j →
      (if i = p then x else f i) < (if j = p then x else f j) := by
  intro i j hij
  by_cases hi : i = p
  · have hj : j ≠ p := by
      intro hj
      rw [hj] at hij
      rw [hi] at hij
      exact lt_irrefl p hij
    rw [if_pos hi, if_neg hj]
    exact hnext j (by rwa [hi] at hij)
  · by_cases hj : j = p
    · rw [if_neg hi, if_pos hj]
      exact hprev i (by rwa [hj] at hij)
    · rw [if_neg hi, if_neg hj]
      exact hf i j hij

/-- Replacing the entry at `p` by `x` preserves strict antitonicity when `x` sits strictly
between the neighbouring values. -/
theorem replace_strictAnti {α : Type*} [LinearOrder α] {N : ℕ} {f : Fin N → α}
    (hf : ∀ i j : Fin N, i < j → f j < f i) {p : Fin N} {x : α}
    (hprev : ∀ k : Fin N, k < p → x < f k)
    (hnext : ∀ k : Fin N, p < k → f k < x) :
    ∀ i j : Fin N, i < j →
      (if j = p then x else f j) < (if i = p then x else f i) := by
  intro i j hij
  by_cases hi : i = p
  · have hj : j ≠ p := by
      intro hj
      rw [hj] at hij
      rw [hi] at hij
      exact lt_irrefl p hij
    rw [if_neg hj, if_pos hi]
    exact hnext j (by rwa [hi] at hij)
  · by_cases hj : j = p
    · rw [if_pos hj, if_neg hi]
      exact hprev i (by rwa [hj] at hij)
    · rw [if_neg hj, if_neg hi]
      exact hf i j hij

/-- For a downward closed finset of `Fin D`, membership follows from the index being below
the cardinality. -/
theorem mem_of_lt_card {D : ℕ} {s : Finset (Fin D)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin D, k' < k → k' ∈ s) {k : Fin D} (h : k.val < s.card) :
    k ∈ s := by
  by_contra hk
  have hsub : s ⊆ Finset.Iio k := by
    intro k' hk'
    rw [Finset.mem_Iio]
    by_contra hnot
    have hle : k ≤ k' := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hk (hinit k' hk' k hlt)
    · exact hk (heq ▸ hk')
  have hle := Finset.card_le_card hsub
  rw [Fin.card_Iio] at hle
  omega

/-- For an upward closed finset of `Fin D`, membership follows from the index being at least
`D - card`. -/
theorem mem_of_sub_card_le {D : ℕ} {s : Finset (Fin D)}
    (hfin : ∀ k ∈ s, ∀ k' : Fin D, k < k' → k' ∈ s) {k : Fin D}
    (h : D - s.card ≤ k.val) : k ∈ s := by
  by_contra hk
  have hsub : s ⊆ Finset.Ioi k := by
    intro k' hk'
    rw [Finset.mem_Ioi]
    by_contra hnot
    have hle : k' ≤ k := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hk (hfin k' hk' k hlt)
    · exact hk (heq ▸ hk')
  have hle := Finset.card_le_card hsub
  rw [Fin.card_Ioi] at hle
  omega

end Submission.Obl.FoolingSlackOne__rigid_counts_inc

open Submission.Obl.FoolingSlackOne__rigid_counts_inc in
theorem Submission.FoolingSlackOne.rigid_counts_inc : ∀ (n : ℕ), 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ((∀ i : Fin L, i.val ≤ 1 → (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val)).card = 0) ∧ (∀ i : Fin L, L - 2 ≤ i.val → (Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val)).card = 0) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)).card + (Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)).card ≤ D - 2)) := by
  intro n hn all_black hcard hrowInj hcolInj L D row col row2 col2
    h1 h1row h1col h4 h4row h4col hmaxL hmaxD hsum hess
  have hnd := chain_disjoint hcard h1 h1row h1col h4 h4row h4col hsum hess
  -- `D ≥ 1`, since a single black cell is a decreasing chain of length one.
  have hD1 : 1 ≤ D := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    have h := hmaxD 1 (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2)
      (fun _ => by simpa using hp)
      (fun i j hij => by have := i.isLt; have := j.isLt; omega)
      (fun i j hij => by have := i.isLt; have := j.isLt; omega)
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · -- (CI.1): no decreasing-chain cell above-left of `c_0` or `c_1`.
    intro i hi
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hrow2i : row2 j < row i := hj.1
    have hcol2i : col2 j < col i := hj.2
    rcases lt_or_ge i.val 1 with hlt | hge
    · -- `i = 0`: prepend `e_j` to `I`, an increasing chain of length `L+1`.
      have hxrow : ∀ k : Fin L, row2 j < row k := by
        intro k
        have hik : i ≤ k := by rw [Fin.le_def]; omega
        exact lt_of_lt_of_le hrow2i (le_of_strict h1row hik)
      have hxcol : ∀ k : Fin L, col2 j < col k := by
        intro k
        have hik : i ≤ k := by rw [Fin.le_def]; omega
        exact lt_of_lt_of_le hcol2i (le_of_strict h1col hik)
      have hmem : ∀ a : Fin (L + 1),
          ((Fin.cons (α := fun _ => Fin n) (row2 j) row) a,
           (Fin.cons (α := fun _ => Fin n) (col2 j) col) a) ∈ all_black := by
        intro a
        rcases Fin.eq_zero_or_eq_succ a with h | ⟨a', rfl⟩
        · rw [h]
          simp only [Fin.cons_zero]
          exact h4 j
        · simp only [Fin.cons_succ]
          exact h1 a'
      have hmax' := hmaxL (L + 1)
        (Fin.cons (α := fun _ => Fin n) (row2 j) row)
        (Fin.cons (α := fun _ => Fin n) (col2 j) col)
        hmem (chain_prepend hxrow h1row) (chain_prepend hxcol h1col)
      omega
    · -- `i = 1`: replace `c_0` by `e_j`, an increasing `L`-chain avoiding `c_0`.
      have hi1 : i.val = 1 := by omega
      have hL2 : 2 ≤ L := by omega
      let p : Fin L := ⟨0, by omega⟩
      have hpv : p.val = 0 := rfl
      have hrow_mono : ∀ a b : Fin L, a < b →
          (if a = p then row2 j else row a) < (if b = p then row2 j else row b) := by
        apply replace_strictMono h1row
        · intro k hk
          have hk' : k.val < 0 := hk
          omega
        · intro k hk
          have hk' : 0 < k.val := hk
          have hik : i ≤ k := by rw [Fin.le_def]; omega
          exact lt_of_lt_of_le hrow2i (le_of_strict h1row hik)
      have hcol_mono : ∀ a b : Fin L, a < b →
          (if a = p then col2 j else col a) < (if b = p then col2 j else col b) := by
        apply replace_strictMono h1col
        · intro k hk
          have hk' : k.val < 0 := hk
          omega
        · intro k hk
          have hk' : 0 < k.val := hk
          have hik : i ≤ k := by rw [Fin.le_def]; omega
          exact lt_of_lt_of_le hcol2i (le_of_strict h1col hik)
      have hmem : ∀ k : Fin L,
          ((if k = p then row2 j else row k),
           (if k = p then col2 j else col k)) ∈ all_black := by
        intro k
        by_cases hk : k = p
        · simp only [if_pos hk]
          exact h4 j
        · simp only [if_neg hk]
          exact h1 k
      have hav : ∀ k : Fin L,
          ((if k = p then row2 j else row k),
           (if k = p then col2 j else col k)) ≠ (row p, col p) := by
        intro k
        by_cases hk : k = p
        · simp only [if_pos hk]
          exact Ne.symm (hnd p j)
        · simp only [if_neg hk]
          intro heq
          apply hk
          have hroweq : row k = row p := congrArg Prod.fst heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hltp | hltp
          · exact absurd hroweq (ne_of_lt (h1row k p hltp))
          · exact absurd hroweq.symm (ne_of_lt (h1row p k hltp))
      exact hess (row p, col p) (h1 p)
        ⟨⟨(fun k => if k = p then row2 j else row k),
          (fun k => if k = p then col2 j else col k),
          hmem, hrow_mono, hcol_mono, hav⟩,
         ⟨row2, col2, h4, h4row, h4col, fun j' => Ne.symm (hnd p j')⟩⟩
  · -- (CI.2): no decreasing-chain cell below-right of `c_{L-1}` or `c_{L-2}`.
    intro i hi
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hrowi2 : row i < row2 j := hj.1
    have hcoli2 : col i < col2 j := hj.2
    rcases lt_or_ge i.val (L - 1) with hlt | hge
    · -- `i = L - 2`: replace `c_{L-1}` by `e_j`, an increasing `L`-chain avoiding `c_{L-1}`.
      have hi2 : i.val = L - 2 := by omega
      have hL2 : 2 ≤ L := by omega
      let p : Fin L := ⟨L - 1, by omega⟩
      have hpv : p.val = L - 1 := rfl
      have hrow_mono : ∀ a b : Fin L, a < b →
          (if a = p then row2 j else row a) < (if b = p then row2 j else row b) := by
        apply replace_strictMono h1row
        · intro k hk
          have hk' : k.val < L - 1 := hk
          have hki : k ≤ i := by rw [Fin.le_def]; omega
          exact lt_of_le_of_lt (le_of_strict h1row hki) hrowi2
        · intro k hk
          have hk' : L - 1 < k.val := hk
          omega
      have hcol_mono : ∀ a b : Fin L, a < b →
          (if a = p then col2 j else col a) < (if b = p then col2 j else col b) := by
        apply replace_strictMono h1col
        · intro k hk
          have hk' : k.val < L - 1 := hk
          have hki : k ≤ i := by rw [Fin.le_def]; omega
          exact lt_of_le_of_lt (le_of_strict h1col hki) hcoli2
        · intro k hk
          have hk' : L - 1 < k.val := hk
          omega
      have hmem : ∀ k : Fin L,
          ((if k = p then row2 j else row k),
           (if k = p then col2 j else col k)) ∈ all_black := by
        intro k
        by_cases hk : k = p
        · simp only [if_pos hk]
          exact h4 j
        · simp only [if_neg hk]
          exact h1 k
      have hav : ∀ k : Fin L,
          ((if k = p then row2 j else row k),
           (if k = p then col2 j else col k)) ≠ (row p, col p) := by
        intro k
        by_cases hk : k = p
        · simp only [if_pos hk]
          exact Ne.symm (hnd p j)
        · simp only [if_neg hk]
          intro heq
          apply hk
          have hroweq : row k = row p := congrArg Prod.fst heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hltp | hltp
          · exact absurd hroweq (ne_of_lt (h1row k p hltp))
          · exact absurd hroweq.symm (ne_of_lt (h1row p k hltp))
      exact hess (row p, col p) (h1 p)
        ⟨⟨(fun k => if k = p then row2 j else row k),
          (fun k => if k = p then col2 j else col k),
          hmem, hrow_mono, hcol_mono, hav⟩,
         ⟨row2, col2, h4, h4row, h4col, fun j' => Ne.symm (hnd p j')⟩⟩
    · -- `i = L - 1`: append `e_j` to `I`, an increasing chain of length `L+1`.
      have hiL1 : i.val = L - 1 := by omega
      have hxrow : ∀ k : Fin L, row k < row2 j := by
        intro k
        have hki : k ≤ i := by rw [Fin.le_def]; omega
        exact lt_of_le_of_lt (le_of_strict h1row hki) hrowi2
      have hxcol : ∀ k : Fin L, col k < col2 j := by
        intro k
        have hki : k ≤ i := by rw [Fin.le_def]; omega
        exact lt_of_le_of_lt (le_of_strict h1col hki) hcoli2
      have hmem : ∀ a : Fin (L + 1),
          ((Fin.snoc (α := fun _ => Fin n) row (row2 j)) a,
           (Fin.snoc (α := fun _ => Fin n) col (col2 j)) a) ∈ all_black := by
        intro a
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]
          exact h1 a'
        · simp only [Fin.snoc_last]
          exact h4 j
      have hmax' := hmaxL (L + 1)
        (Fin.snoc (α := fun _ => Fin n) row (row2 j))
        (Fin.snoc (α := fun _ => Fin n) col (col2 j))
        hmem (chain_append hxrow h1row) (chain_append hxcol h1col)
      omega
  · -- (CI.3): `AR(c_i) + BL(c_i) ≤ D - 2`.
    intro i
    set A : Finset (Fin D) :=
      Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)
      with hA
    set B : Finset (Fin D) :=
      Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)
      with hB
    change A.card + B.card ≤ D - 2
    by_contra hcon
    push_neg at hcon
    have hAB : D - 1 ≤ A.card + B.card := by omega
    have hAcard : A.card ≤ D := by simpa using Finset.card_le_univ A
    have hBcard : B.card ≤ D := by simpa using Finset.card_le_univ B
    have hAinit : ∀ k ∈ A, ∀ k' : Fin D, k' < k → k' ∈ A := by
      intro k hk k' hk'
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨lt_trans (h4row k' k hk') hk.1, lt_trans hk.2 (h4col k' k hk')⟩
    have hBfin : ∀ k ∈ B, ∀ k' : Fin D, k < k' → k' ∈ B := by
      intro k hk k' hk'
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨lt_trans hk.1 (h4row k k' hk'), lt_trans (h4col k k' hk') hk.2⟩
    set j : ℕ := max 0 (D - 1 - B.card) with hjdef
    have hjD : j < D := by
      rw [hjdef]
      exact max_lt (by omega) (by omega)
    have hjA : j ≤ A.card := by
      rw [hjdef]
      exact max_le (by omega) (by omega)
    have hjB : D - B.card ≤ j + 1 := by
      rw [hjdef]
      rcases lt_or_ge 0 (D - 1 - B.card) with h | h
      · rw [max_eq_right (le_of_lt h)]
        omega
      · rw [max_eq_left h]
        omega
    have hleft : ∀ k : Fin D, k.val < j → row2 k < row i ∧ col i < col2 k := by
      intro k hk
      have hkA : k ∈ A := mem_of_lt_card hAinit (by omega)
      have hkA' : (row2 k).val < (row i).val ∧ (col i).val < (col2 k).val := by
        simpa only [hA, Finset.mem_filter, Finset.mem_univ, true_and] using hkA
      exact hkA'
    have hright : ∀ k : Fin D, j < k.val → row i < row2 k ∧ col2 k < col i := by
      intro k hk
      have hkB : k ∈ B := mem_of_sub_card_le hBfin (by omega)
      have hkB' : (row i).val < (row2 k).val ∧ (col2 k).val < (col i).val := by
        simpa only [hB, Finset.mem_filter, Finset.mem_univ, true_and] using hkB
      exact hkB'
    let p : Fin D := ⟨j, hjD⟩
    have hpv : p.val = j := rfl
    have hrow_mono : ∀ a b : Fin D, a < b →
        (if a = p then row i else row2 a) < (if b = p then row i else row2 b) := by
      apply replace_strictMono h4row
      · intro k hk
        exact (hleft k hk).1
      · intro k hk
        exact (hright k hk).1
    have hcol_mono : ∀ a b : Fin D, a < b →
        (if b = p then col i else col2 b) < (if a = p then col i else col2 a) := by
      apply replace_strictAnti h4col
      · intro k hk
        exact (hleft k hk).2
      · intro k hk
        exact (hright k hk).2
    have hmem : ∀ k : Fin D,
        ((if k = p then row i else row2 k),
         (if k = p then col i else col2 k)) ∈ all_black := by
      intro k
      by_cases hk : k = p
      · simp only [if_pos hk]
        exact h1 i
      · simp only [if_neg hk]
        exact h4 k
    have hav : ∀ k : Fin D,
        ((if k = p then row i else row2 k),
         (if k = p then col i else col2 k)) ≠ (row2 p, col2 p) := by
      intro k
      by_cases hk : k = p
      · simp only [if_pos hk]
        exact hnd i p
      · simp only [if_neg hk]
        intro heq
        apply hk
        have hroweq : row2 k = row2 p := congrArg Prod.fst heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hltp | hltp
        · exact absurd hroweq (ne_of_lt (h4row k p hltp))
        · exact absurd hroweq.symm (ne_of_lt (h4row p k hltp))
    exact hess (row2 p, col2 p) (h4 p)
      ⟨⟨row, col, h1, h1row, h1col, fun i' => hnd i' p⟩,
       ⟨(fun k => if k = p then row i else row2 k),
        (fun k => if k = p then col i else col2 k),
        hmem, hrow_mono, hcol_mono, hav⟩⟩
