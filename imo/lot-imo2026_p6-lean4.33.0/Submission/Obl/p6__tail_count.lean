import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-
# `Submission.p6.tail_count`

The `TAIL`-points (integers `m` with `b 0 ≤ m` and `m % L ∈ R`) lying in the interval
`[b i, b j]` are exactly the terms `b i, b (i + 1), …, b j`.

Each `b k` for `i ≤ k ≤ j` is a `TAIL`-point, and conversely a `TAIL`-point `m` in
`[b i, b j]` belongs to the range of `b` (by `henum`), say `m = b k`, and strict
monotonicity reflects order both ways, so `i ≤ k ≤ j`. Hence the filtered interval is the
image of the index range `Ico i (j + 1)` under `b`; since `b` is injective, that image has
the cardinality of `Ico i (j + 1)`, namely `j - i + 1`.
-/

theorem Submission.p6.tail_count : ∀ (b : ℕ → ℕ) (hb : StrictMono b) (L : ℕ) (R : Finset ℕ) (henum : ∀ m, b 0 ≤ m → (m ∈ Set.range b ↔ m % L ∈ R)) (i j : ℕ) (hij : i ≤ j), ((Finset.Icc (b i) (b j)).filter (fun m => b 0 ≤ m ∧ m % L ∈ R)).card = j - i + 1 := by
  intro b hb L R henum i j hij
  set P : ℕ → Prop := fun m => b 0 ≤ m ∧ m % L ∈ R
  have hb_inj := hb.injective
  -- The filtered interval equals the image of the index range under `b`.
  have hext : (Finset.Icc (b i) (b j)).filter P = (Finset.Ico i (j + 1)).image b := by
    ext m
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · -- A TAIL-point `m` in `[b i, b j]` is a term `b k` with `i ≤ k ≤ j`.
      rintro ⟨⟨hbi, hmj⟩, ⟨hP0, hres⟩⟩
      have hrange : m ∈ Set.range b := (henum m hP0).mpr hres
      obtain ⟨k, hk⟩ := hrange
      have hik : i ≤ k := (hb.le_iff_le).mp (by simpa [hk] using hbi)
      have hkj : k ≤ j := (hb.le_iff_le).mp (by simpa [hk] using hmj)
      exact ⟨k, Finset.mem_Ico.mpr ⟨hik, Nat.lt_succ_of_le hkj⟩, hk⟩
    · -- A term `b k` with `i ≤ k ≤ j` is a TAIL-point in `[b i, b j]`.
      rintro ⟨k, hk, hkbeq⟩
      rw [Finset.mem_Ico] at hk
      have hik : i ≤ k := hk.1
      have hkj : k ≤ j := Nat.lt_succ_iff.mp hk.2
      have h0 : b 0 ≤ b k := (hb.le_iff_le).mpr (Nat.zero_le k)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [hkbeq] using (hb.le_iff_le).mpr hik
      · simpa [hkbeq] using (hb.le_iff_le).mpr hkj
      · simpa [hkbeq] using h0
      · simpa [hkbeq] using (henum (b k) h0).mp (Set.mem_range_self k)
  -- `b` is injective, so the image has the card of the index range, which is `j - i + 1`.
  rw [hext, Finset.card_image_of_injective _ hb_inj, Nat.card_Ico]
  omega
