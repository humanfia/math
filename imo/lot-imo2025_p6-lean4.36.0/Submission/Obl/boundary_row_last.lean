import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.boundary_row_last`

A black cell `(r, c)` with `r.val = n - 1` is not both on every maximum increasing
chain and on every maximum decreasing chain.

Splice argument: `x = (r,c)` is the last element of the increasing witness and the last
element of the decreasing witness.  Let `y = (n-2, c1)` be the black cell of row `n-2`.
If `c < c1`, replace the last element of the increasing witness by `y`; if `c1 < c`, replace
the last element of the decreasing witness by `y`.  In both cases the result is a chain of
the same length avoiding `x`, contradicting essentiality.
-/

namespace Submission.Obl.boundary_row_last

variable {n : ℕ}

/-- Every row of a valid configuration contains a black cell. -/
private theorem exists_black_row [NeZero n]
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) (i : Fin n) :
    ∃ j : Fin n, (i, j) ∈ all_black := by
  have hcard : all_black.card = n := hv.1
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.1) (↑all_black : Set _) :=
    fun p hp q hq hpq => hv.2.1 p hp q hq (by simpa using congrArg Fin.val hpq)
  have himg : (all_black.image (fun p : Imo2025P6.Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point n => p.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    simpa using himg
  have hmem : i ∈ all_black.image (fun p : Imo2025P6.Point n => p.1) := by
    rw [huniv]
    exact Finset.mem_univ i
  obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp hmem
  refine ⟨p.2, ?_⟩
  have hpeq : (i, p.2) = p := by ext <;> simp [hpi]
  rw [hpeq]
  exact hp

/-- In a strictly increasing chain, if the row is the last row of the board then the
index is the last index of the chain. -/
private theorem val_eq_last_of_row_eq
    {L : ℕ} {row : Fin L → Fin n} {r : Fin n} {i : Fin L}
    (hrow : ∀ a b : Fin L, a < b → row a < row b) (hi : row i = r)
    (hr : r.val = n - 1) : i.val = L - 1 := by
  by_contra hne
  have hilt : i.val + 1 < L := by
    have := i.isLt
    omega
  let j : Fin L := ⟨i.val + 1, hilt⟩
  have hij : i < j := by
    simp only [Fin.lt_def]
    simp [j]
  have hlt : row i < row j := hrow i j hij
  rw [hi] at hlt
  have h1 : r.val < (row j).val := by simpa using hlt
  have h2 : (row j).val < n := (row j).isLt
  omega

end Submission.Obl.boundary_row_last

theorem Submission.boundary_row_last : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∀ (r c : Fin n), (r, c) ∈ all_black → r.val = n - 1 → ¬((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) ∧ (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c)) := by
  intro n _ hn all_black partition hvalid L row col hmem hrow hcol _hmaxL D row2 col2 hmem2
    hrow2 hcol2 _hmaxD r c hrc hr
  rintro ⟨hinc, hdec⟩
  -- a black cell in the second-to-last row
  have hrow_exists : ∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ all_black :=
    fun i => Submission.Obl.boundary_row_last.exists_black_row hvalid i
  obtain ⟨hcard, hrowinj, hcolinj, _⟩ := hvalid
  let i0 : Fin n := ⟨n - 2, by omega⟩
  obtain ⟨c1, hc1⟩ := hrow_exists i0
  have hi0r : i0 ≠ r := by
    intro h
    have hv : i0.val = r.val := congrArg Fin.val h
    simp only [i0] at hv
    omega
  have hc1c : c1 ≠ c := by
    intro h
    have heq : (i0, c1) = (r, c) :=
      hcolinj (i0, c1) hc1 (r, c) hrc (by simp [h])
    exact hi0r (congrArg Prod.fst heq)
  rcases lt_or_gt_of_ne hc1c with hlt_c | hgt_c
  · -- case `c1 < c`: splice the black cell of row `n-2` into the decreasing witness
    obtain ⟨i2, hi2row, hi2col⟩ := hdec row2 col2 hmem2 hrow2 hcol2
    have hi2D : i2.val = D - 1 := Submission.Obl.boundary_row_last.val_eq_last_of_row_eq hrow2 hi2row hr
    have hDpos : 0 < D := by
      have := i2.isLt
      omega
    let dlast : Fin D := ⟨D - 1, by omega⟩
    have hi2eq : i2 = dlast := Fin.ext (by simpa [dlast] using hi2D)
    have hlastmaxD : ∀ l : Fin D, ¬ (dlast < l) := by
      intro l hl
      have h2 : dlast.val < l.val := by simpa using hl
      simp only [dlast] at h2
      have := l.isLt
      omega
    have hlt_dlast : ∀ k : Fin D, k ≠ dlast → k < dlast := by
      intro k hk
      have hkval : k.val ≠ D - 1 := by
        intro h
        exact hk (Fin.ext (by simpa [dlast] using h))
      simp only [Fin.lt_def, dlast]
      have := k.isLt
      omega
    let g2 : Fin D → Imo2025P6.Point n :=
      fun k => if k = dlast then (i0, c1) else (row2 k, col2 k)
    have hg2mem : ∀ k : Fin D, g2 k ∈ all_black := by
      intro k
      by_cases hk : k = dlast
      · simp [g2, hk, hc1]
      · simp [g2, hk, hmem2 k]
    have hg2row : ∀ k l : Fin D, k < l → (g2 k).1 < (g2 l).1 := by
      intro k l hkl
      by_cases hl : l = dlast
      · by_cases hk : k = dlast
        · exact absurd (hk ▸ hkl) (hlastmaxD l)
        · have hki : k < i2 := by
            rw [hi2eq]
            exact hlt_dlast k hk
          have hrowk : row2 k < row2 i2 := hrow2 k i2 hki
          rw [hi2row] at hrowk
          have hne_i0 : row2 k ≠ i0 := by
            intro heq
            have hEq : (row2 k, col2 k) = (i0, c1) :=
              hrowinj (row2 k, col2 k) (hmem2 k) (i0, c1) hc1 (by simp [heq])
            have hcolk : col2 k = c1 := congrArg Prod.snd hEq
            have hdec_col : col2 i2 < col2 k := hcol2 k i2 hki
            rw [hi2col] at hdec_col
            rw [hcolk] at hdec_col
            exact absurd hdec_col (not_lt.mpr (le_of_lt hlt_c))
          have hrowk_val : (row2 k).val < n - 1 := by
            have h1 : (row2 k).val < r.val := by simpa using hrowk
            omega
          have hne_val : (row2 k).val ≠ n - 2 := by
            intro h
            exact hne_i0 (Fin.ext (by simpa [i0] using h))
          have hval : (row2 k).val < i0.val := by
            simp only [i0]
            omega
          simpa [g2, hk, hl] using hval
      · by_cases hk : k = dlast
        · exact absurd (hk ▸ hkl) (hlastmaxD l)
        · simpa [g2, hk, hl] using hrow2 k l hkl
    have hg2col : ∀ k l : Fin D, k < l → (g2 l).2 < (g2 k).2 := by
      intro k l hkl
      by_cases hl : l = dlast
      · by_cases hk : k = dlast
        · exact absurd (hk ▸ hkl) (hlastmaxD l)
        · have hki : k < i2 := by
            rw [hi2eq]
            exact hlt_dlast k hk
          have hcolk : col2 i2 < col2 k := hcol2 k i2 hki
          rw [hi2col] at hcolk
          have hval : c1 < col2 k := lt_trans hlt_c hcolk
          simpa [g2, hk, hl] using hval
      · by_cases hk : k = dlast
        · exact absurd (hk ▸ hkl) (hlastmaxD l)
        · simpa [g2, hk, hl] using hcol2 k l hkl
    obtain ⟨k, hkrow, _⟩ :=
      hdec (fun k => (g2 k).1) (fun k => (g2 k).2) hg2mem hg2row hg2col
    have hkne : (g2 k).1 ≠ r := by
      by_cases hk : k = dlast
      · simpa [g2, hk] using hi0r
      · have hki : k < i2 := by
          rw [hi2eq]
          exact hlt_dlast k hk
        have hrowk : row2 k < row2 i2 := hrow2 k i2 hki
        rw [hi2row] at hrowk
        have hval : (g2 k).1 = row2 k := by simp [g2, hk]
        rw [hval]
        exact ne_of_lt hrowk
    exact hkne hkrow
  · -- case `c < c1`: splice the black cell of row `n-2` into the increasing witness
    obtain ⟨i, hi1, hi2⟩ := hinc row col hmem hrow hcol
    have hiL : i.val = L - 1 := Submission.Obl.boundary_row_last.val_eq_last_of_row_eq hrow hi1 hr
    have hLpos : 0 < L := by
      have := i.isLt
      omega
    let ilast : Fin L := ⟨L - 1, by omega⟩
    have hieq : i = ilast := Fin.ext (by simpa [ilast] using hiL)
    have hlastmax : ∀ l : Fin L, ¬ (ilast < l) := by
      intro l hl
      have h2 : ilast.val < l.val := by simpa using hl
      simp only [ilast] at h2
      have := l.isLt
      omega
    have hlt_ilast : ∀ k : Fin L, k ≠ ilast → k < ilast := by
      intro k hk
      have hkval : k.val ≠ L - 1 := by
        intro h
        exact hk (Fin.ext (by simpa [ilast] using h))
      simp only [Fin.lt_def, ilast]
      have := k.isLt
      omega
    let g : Fin L → Imo2025P6.Point n :=
      fun k => if k = ilast then (i0, c1) else (row k, col k)
    have hgmem : ∀ k : Fin L, g k ∈ all_black := by
      intro k
      by_cases hk : k = ilast
      · simp [g, hk, hc1]
      · simp [g, hk, hmem k]
    have hgrow : ∀ k l : Fin L, k < l → (g k).1 < (g l).1 := by
      intro k l hkl
      by_cases hl : l = ilast
      · by_cases hk : k = ilast
        · exact absurd (hk ▸ hkl) (hlastmax l)
        · have hki : k < i := by
            rw [hieq]
            exact hlt_ilast k hk
          have hrowk : row k < row i := hrow k i hki
          rw [hi1] at hrowk
          have hne_i0 : row k ≠ i0 := by
            intro heq
            have hEq : (row k, col k) = (i0, c1) :=
              hrowinj (row k, col k) (hmem k) (i0, c1) hc1 (by simp [heq])
            have hcolk : col k = c1 := congrArg Prod.snd hEq
            have hcolk_lt : col k < col i := hcol k i hki
            rw [hi2] at hcolk_lt
            rw [hcolk] at hcolk_lt
            exact absurd hcolk_lt (not_lt.mpr (le_of_lt hgt_c))
          have hrowk_val : (row k).val < n - 1 := by
            have h1 : (row k).val < r.val := by simpa using hrowk
            omega
          have hne_val : (row k).val ≠ n - 2 := by
            intro h
            exact hne_i0 (Fin.ext (by simpa [i0] using h))
          have hval : (row k).val < i0.val := by
            simp only [i0]
            omega
          simpa [g, hk, hl] using hval
      · by_cases hk : k = ilast
        · exact absurd (hk ▸ hkl) (hlastmax l)
        · simpa [g, hk, hl] using hrow k l hkl
    have hgcol : ∀ k l : Fin L, k < l → (g k).2 < (g l).2 := by
      intro k l hkl
      by_cases hl : l = ilast
      · by_cases hk : k = ilast
        · exact absurd (hk ▸ hkl) (hlastmax l)
        · have hki : k < i := by
            rw [hieq]
            exact hlt_ilast k hk
          have hcolk : col k < col i := hcol k i hki
          rw [hi2] at hcolk
          have hval : col k < c1 := lt_trans hcolk hgt_c
          simpa [g, hk, hl] using hval
      · by_cases hk : k = ilast
        · exact absurd (hk ▸ hkl) (hlastmax l)
        · simpa [g, hk, hl] using hcol k l hkl
    obtain ⟨k, hkrow, _⟩ :=
      hinc (fun k => (g k).1) (fun k => (g k).2) hgmem hgrow hgcol
    have hkne : (g k).1 ≠ r := by
      by_cases hk : k = ilast
      · simpa [g, hk] using hi0r
      · have hki : k < i := by
          rw [hieq]
          exact hlt_ilast k hk
        have hrowk : row k < row i := hrow k i hki
        rw [hi1] at hrowk
        have hval : (g k).1 = row k := by simp [g, hk]
        rw [hval]
        exact ne_of_lt hrowk
    exact hkne hkrow
