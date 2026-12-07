import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__level_seg
import Submission.Obl.FoolingSlackLD5__flag_drops.Basic
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.flag_drops`

Exactly four candidate flags fall off the board.

Two parts. First, `u ≤ n - 1` and `v ≤ n - 1`: if `u = n` then every index lies below the
cut (`k = L`, `m = D`), so `QI` and `QJ` put every `x`-cell and every `y`-cell strictly above
row `n - 1`, which the row `n - 1` cannot afford; dually `v = n` leaves column `n - 1` empty.
Second, each of the four sides of the board carries exactly one black cell, and that cell lies
on exactly one of the two chains and on exactly one side of its quadrant, so exactly one of
the two candidate flags looking at that side falls off the board: `OFF = 4`.
-/

open Submission.Obl.FoolingSlackLD5__flag_drops

theorem Submission.FoolingSlackLD5.flag_drops : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∀ (k m u v : ℕ), (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card = D + i.val - (col i).val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card = (col2 j).val - (D - 1 - j.val)) → (∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ all_black) ∧ (∀ c : Fin n, ∃ r : Fin n, (r, c) ∈ all_black) → (∀ i : Fin L, (row i).val + (col i).val ≠ D + 2 * i.val) ∧ (∀ j : Fin D, (row2 j).val + D - 1 ≠ (col2 j).val + 2 * j.val) → u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) → (∀ i : Fin L, k ≤ i.val → u ≤ (row i).val) ∧ (∀ i : Fin L, k ≤ i.val → v ≤ (col i).val) ∧ (∀ j : Fin D, m ≤ j.val → u ≤ (row2 j).val) ∧ (∀ j : Fin D, m ≤ j.val → (col2 j).val < v) → (((Finset.univ.filter (fun i : Fin L => i.val < k ∧ (row i).val = 0)).card + (Finset.univ.filter (fun i : Fin L => i.val < k ∧ (col i).val = 0)).card + (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)).card + (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)).card + (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (row2 j).val = 0)).card + (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)).card + (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)).card + (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)).card) = 4) := by
  intro n hn all_black hcard hrowuniqB hcoluniqB L D row col row2 col2
    hxmem hrowmono hcolmono hymem hrow2mono hcol2anti hLmax hDmax hLD hcov hLD5
    k m u v hP hsurj hDE hu hST3
  classical
  obtain ⟨hdisj, hcnt1, hcnt2, hcnt3, hcnt4⟩ := hP
  obtain ⟨hsurjR, hsurjC⟩ := hsurj
  obtain ⟨hDEnx, hDEny⟩ := hDE
  obtain ⟨hu_uv, hv_uv, hu1, hun, hv1, hvn, hQI, hQJ, hST1, hST2⟩ := hu
  obtain ⟨hST3a, hST3b, hST3c, hST3d⟩ := hST3
  obtain ⟨hL5, hD5⟩ := hLD5
  -- monotone chains are injective
  have hrow_inj : Function.Injective row := by
    intro i i' hii
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hrowmono i i' hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
    · have h := hrowmono i' i hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
  have hcol_inj : Function.Injective col := by
    intro i i' hii
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hcolmono i i' hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
    · have h := hcolmono i' i hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
  have hrow2_inj : Function.Injective row2 := by
    intro i i' hii
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hrow2mono i i' hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
    · have h := hrow2mono i' i hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
  have hcol2_inj : Function.Injective col2 := by
    intro i i' hii
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hcol2anti i i' hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
    · have h := hcol2anti i' i hlt
      rw [hii] at h
      exact absurd h (lt_irrefl _)
  -- the board's rows and columns each carry exactly one black cell
  have huniq_fst : ∀ p ∈ all_black, ∀ q ∈ all_black, Prod.fst p = Prod.fst q → p = q := by
    intro p hp q hq hpq
    exact hrowuniqB p hp q hq (by simpa using congrArg Fin.val hpq)
  have huniq_snd : ∀ p ∈ all_black, ∀ q ∈ all_black, Prod.snd p = Prod.snd q → p = q := by
    intro p hp q hq hpq
    exact hcoluniqB p hp q hq (by simpa using congrArg Fin.val hpq)
  -- **the cut points lie strictly inside the board**
  have hu_le : u ≤ n - 1 := by
    by_contra hlt
    have hune : u = n := by omega
    have hkL : L ≤ k := by
      by_contra hk
      obtain ⟨i0, hi0⟩ : ∃ i : Fin L, i.val = L - 1 := ⟨⟨L - 1, by omega⟩, rfl⟩
      have hk' : k ≤ i0.val := by omega
      have h1 : u ≤ (row i0).val := hST3a i0 hk'
      have h2 : (row i0).val < u := by
        have := (row i0).isLt
        omega
      omega
    have hmD : D ≤ m := by
      by_contra hm
      obtain ⟨j0, hj0⟩ : ∃ j : Fin D, j.val = D - 1 := ⟨⟨D - 1, by omega⟩, rfl⟩
      have hm' : m ≤ j0.val := by omega
      have h1 : u ≤ (row2 j0).val := hST3c j0 hm'
      have h2 : (row2 j0).val < u := by
        have := (row2 j0).isLt
        omega
      omega
    have hk' : k = L := by omega
    have hm' : m = D := by omega
    have hQIk : ∀ i : Fin L, (row i).val + (col i).val < D + 2 * i.val := by
      intro i
      exact (hQI i).mp (by have := i.isLt; omega)
    have hQJk : ∀ j : Fin D, (row2 j).val + D - 1 < (col2 j).val + 2 * j.val := by
      intro j
      exact (hQJ j).mp (by have := j.isLt; omega)
    have hcol_ge : ∀ i : Fin L, i.val ≤ (col i).val := fun i =>
      Submission.Obl.FoolingSlackLD5__level_seg.val_le_of_strictMono hcolmono i
    have ha_lt : ∀ i : Fin L, (row i).val < n - 1 := by
      intro i
      have h1 := hQIk i
      have h2 := hcol_ge i
      have h3 : i.val ≤ L - 1 := by have := i.isLt; omega
      omega
    have hq_le : ∀ j : Fin D, (col2 j).val + j.val ≤ n - 1 := fun j =>
      Submission.Obl.FoolingSlackLD5__level_seg.val_add_le_of_strictAnti hcol2anti j
    have hb_lt : ∀ j : Fin D, (row2 j).val < n - 1 := by
      intro j
      have h1 := hQJk j
      have h2 := hq_le j
      have h3 : j.val ≤ D - 1 := by have := j.isLt; omega
      omega
    obtain ⟨c, hc⟩ := hsurjR ⟨n - 1, by omega⟩
    rcases hcov (⟨n - 1, by omega⟩, c) hc with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hri : (row i).val = n - 1 := by
        have h2 := congrArg (fun z : Imo2025P6.Point n => z.1.val) hi
        simpa using h2
      have h3 := ha_lt i
      omega
    · have hrj : (row2 j).val = n - 1 := by
        have h2 := congrArg (fun z : Imo2025P6.Point n => z.1.val) hj
        simpa using h2
      have h3 := hb_lt j
      omega
  have hv_le : v ≤ n - 1 := by
    by_contra hlt
    have hvne : v = n := by omega
    have hkL : L ≤ k := by
      by_contra hk
      obtain ⟨i0, hi0⟩ : ∃ i : Fin L, i.val = L - 1 := ⟨⟨L - 1, by omega⟩, rfl⟩
      have hpi : (col i0).val < v := by
        have := (col i0).isLt
        omega
      have hk' : k ≤ i0.val := by omega
      have h1 : v ≤ (col i0).val := hST3b i0 hk'
      omega
    have hm0 : m = 0 := by
      obtain ⟨j0, hj0⟩ : ∃ j : Fin D, j.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
      have hqv : (col2 j0).val < v := by
        have := (col2 j0).isLt
        omega
      have hmj : m ≤ j0.val := by
        by_contra h
        have hjm : j0.val < m := by omega
        have h1 := (hST2 j0).mp hjm
        omega
      omega
    have hk' : k = L := by omega
    have hu' : u = L := by omega
    have hQIk : ∀ i : Fin L, (row i).val + (col i).val < D + 2 * i.val := by
      intro i
      exact (hQI i).mp (by have := i.isLt; omega)
    have hrow_ge : ∀ i : Fin L, i.val ≤ (row i).val := fun i =>
      Submission.Obl.FoolingSlackLD5__level_seg.val_le_of_strictMono hrowmono i
    have hcol_lt : ∀ i : Fin L, (col i).val < n - 1 := by
      intro i
      have h1 := hQIk i
      have h2 := hrow_ge i
      have h3 : i.val ≤ L - 1 := by have := i.isLt; omega
      omega
    have hQJ' : ∀ j : Fin D, (col2 j).val + 2 * j.val < (row2 j).val + D - 1 := by
      intro j
      have h1 : ¬ ((row2 j).val + D - 1 < (col2 j).val + 2 * j.val) := by
        intro hlt'
        have hjm : j.val < m := (hQJ j).mpr hlt'
        omega
      have h2 := hDEny j
      omega
    have hrow2_le : ∀ j : Fin D, (row2 j).val ≤ L + j.val := by
      intro j
      have h1 := Submission.Obl.FoolingSlackLD5__level_seg.val_add_le_of_strictMono hrow2mono j
      have h2 : j.val ≤ D - 1 := by have := j.isLt; omega
      omega
    have hcol2_lt : ∀ j : Fin D, (col2 j).val < n - 1 := by
      intro j
      have h1 := hQJ' j
      have h2 := hrow2_le j
      have h3 : j.val ≤ D - 1 := by have := j.isLt; omega
      omega
    obtain ⟨r0, hr0⟩ := hsurjC ⟨n - 1, by omega⟩
    rcases hcov (r0, ⟨n - 1, by omega⟩) hr0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hci : (col i).val = n - 1 := by
        have h2 := congrArg (fun z : Imo2025P6.Point n => z.2.val) hi
        simpa using h2
      have h3 := hcol_lt i
      omega
    · have hcj : (col2 j).val = n - 1 := by
        have h2 := congrArg (fun z : Imo2025P6.Point n => z.2.val) hj
        simpa using h2
      have h3 := hcol2_lt j
      omega
  -- **each of the four sides carries exactly one black cell, so exactly one flag drops**
  have htop : (Finset.univ.filter (fun i : Fin L => i.val < k ∧ (row i).val = 0)).card +
      (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (row2 j).val = 0)).card = 1 := by
    have hPI : ∀ i : Fin L,
        (i.val < k ∧ (row i).val = 0) ↔ row i = (⟨0, by omega⟩ : Fin n) := by
      intro i
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (row i).val = 0 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : k ≤ i.val := not_lt.mp hk
        have h1 := hST3a i hk'
        omega
    have hPJ : ∀ j : Fin D,
        (j.val < m ∧ (row2 j).val = 0) ↔ row2 j = (⟨0, by omega⟩ : Fin n) := by
      intro j
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (row2 j).val = 0 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : m ≤ j.val := not_lt.mp hk
        have h1 := hST3c j hk'
        omega
    have hside : ∃ z : Imo2025P6.Point n, z ∈ all_black ∧ Prod.fst z = (⟨0, by omega⟩ : Fin n) := by
      obtain ⟨c, hc⟩ := hsurjR ⟨0, by omega⟩
      exact ⟨(⟨0, by omega⟩, c), hc, rfl⟩
    have h := side_card (B := all_black) (π := Prod.fst) (r := ⟨0, by omega⟩)
      (row := row) (col := col) (row2 := row2) (col2 := col2)
      (f := row) (g := row2) (PI := fun i : Fin L => i.val < k ∧ (row i).val = 0)
      (PJ := fun j : Fin D => j.val < m ∧ (row2 j).val = 0)
      huniq_fst hside hxmem hymem hcov hdisj (fun _ => rfl) (fun _ => rfl)
      hPI hPJ (fun _ _ hh => hrow_inj hh) (fun _ _ hh => hrow2_inj hh)
    simpa using h
  have hbot : (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)).card +
      (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)).card = 1 := by
    have hPI : ∀ i : Fin L,
        (k ≤ i.val ∧ (row i).val = n - 1) ↔ row i = (⟨n - 1, by omega⟩ : Fin n) := by
      intro i
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (row i).val = n - 1 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : i.val < k := not_le.mp hk
        have h1 := (hST1 i).mp hk'
        omega
    have hPJ : ∀ j : Fin D,
        (m ≤ j.val ∧ (row2 j).val = n - 1) ↔ row2 j = (⟨n - 1, by omega⟩ : Fin n) := by
      intro j
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (row2 j).val = n - 1 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : j.val < m := not_le.mp hk
        have h1 := (hST2 j).mp hk'
        omega
    have hside : ∃ z : Imo2025P6.Point n, z ∈ all_black ∧ Prod.fst z = (⟨n - 1, by omega⟩ : Fin n) := by
      obtain ⟨c, hc⟩ := hsurjR ⟨n - 1, by omega⟩
      exact ⟨(⟨n - 1, by omega⟩, c), hc, rfl⟩
    have h := side_card (B := all_black) (π := Prod.fst) (r := ⟨n - 1, by omega⟩)
      (row := row) (col := col) (row2 := row2) (col2 := col2)
      (f := row) (g := row2) (PI := fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)
      (PJ := fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)
      huniq_fst hside hxmem hymem hcov hdisj (fun _ => rfl) (fun _ => rfl)
      hPI hPJ (fun _ _ hh => hrow_inj hh) (fun _ _ hh => hrow2_inj hh)
    simpa using h
  have hleft : (Finset.univ.filter (fun i : Fin L => i.val < k ∧ (col i).val = 0)).card +
      (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)).card = 1 := by
    have hPI : ∀ i : Fin L,
        (i.val < k ∧ (col i).val = 0) ↔ col i = (⟨0, by omega⟩ : Fin n) := by
      intro i
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (col i).val = 0 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : k ≤ i.val := not_lt.mp hk
        have h1 := hST3b i hk'
        omega
    have hPJ : ∀ j : Fin D,
        (m ≤ j.val ∧ (col2 j).val = 0) ↔ col2 j = (⟨0, by omega⟩ : Fin n) := by
      intro j
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (col2 j).val = 0 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : j.val < m := not_le.mp hk
        have h1 := (hST2 j).mp hk'
        omega
    have hside : ∃ z : Imo2025P6.Point n, z ∈ all_black ∧ Prod.snd z = (⟨0, by omega⟩ : Fin n) := by
      obtain ⟨c, hc⟩ := hsurjC ⟨0, by omega⟩
      exact ⟨(c, ⟨0, by omega⟩), hc, rfl⟩
    have h := side_card (B := all_black) (π := Prod.snd) (r := ⟨0, by omega⟩)
      (row := row) (col := col) (row2 := row2) (col2 := col2)
      (f := col) (g := col2) (PI := fun i : Fin L => i.val < k ∧ (col i).val = 0)
      (PJ := fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)
      huniq_snd hside hxmem hymem hcov hdisj (fun _ => rfl) (fun _ => rfl)
      hPI hPJ (fun _ _ hh => hcol_inj hh) (fun _ _ hh => hcol2_inj hh)
    simpa using h
  have hright : (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)).card +
      (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)).card = 1 := by
    have hPI : ∀ i : Fin L,
        (k ≤ i.val ∧ (col i).val = n - 1) ↔ col i = (⟨n - 1, by omega⟩ : Fin n) := by
      intro i
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (col i).val = n - 1 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : i.val < k := not_le.mp hk
        have h1 := (hST1 i).mp hk'
        omega
    have hPJ : ∀ j : Fin D,
        (j.val < m ∧ (col2 j).val = n - 1) ↔ col2 j = (⟨n - 1, by omega⟩ : Fin n) := by
      intro j
      constructor
      · rintro ⟨-, h0⟩
        exact Fin.ext (by simpa using h0)
      · intro h
        have h0 : (col2 j).val = n - 1 := by simpa using congrArg Fin.val h
        refine ⟨?_, h0⟩
        by_contra hk
        have hk' : m ≤ j.val := not_lt.mp hk
        have h1 := hST3d j hk'
        omega
    have hside : ∃ z : Imo2025P6.Point n, z ∈ all_black ∧ Prod.snd z = (⟨n - 1, by omega⟩ : Fin n) := by
      obtain ⟨c, hc⟩ := hsurjC ⟨n - 1, by omega⟩
      exact ⟨(c, ⟨n - 1, by omega⟩), hc, rfl⟩
    have h := side_card (B := all_black) (π := Prod.snd) (r := ⟨n - 1, by omega⟩)
      (row := row) (col := col) (row2 := row2) (col2 := col2)
      (f := col) (g := col2) (PI := fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)
      (PJ := fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)
      huniq_snd hside hxmem hymem hcov hdisj (fun _ => rfl) (fun _ => rfl)
      hPI hPJ (fun _ _ hh => hcol_inj hh) (fun _ _ hh => hcol2_inj hh)
    simpa using h
  omega
