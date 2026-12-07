import Mathlib
import ChallengeDeps
import Submission.Obl.TightSep__both_hi
import Submission.Obl.TightSep__both_lo
import Submission.Obl.TightSep__cross_hi_lo
import Submission.Obl.TightSep__cross_lo_hi
set_option linter.unusedVariables false

/-!
# `Submission.FoolingTight.degree_separated`

Glue for the split of o062.  The four children are the four sign patterns of the
crossing lemma: if the two row black cells of `z, z' ∈ S` lie both right, both left, or
crossed (right/left, left/right) of the two columns of `z` and `z'`, then a black cell in
column `z.2` or `z'.2` has its row between the two rows, hence lies in the closed bounding
box of `z` and `z'`.

The glue itself treats the remaining cases: two cells in the same row (the row black cell
separates them), two cells in the same column (the column black cell separates them), and
the case where one of the two row black cells already lies inside the closed column
interval (that black cell is the witness).
-/

namespace Submission.Obl.FoolingTight__degree_separated

open Imo2025P6

/-- `b` lies in the closed bounding box of `z` and `z'`. -/
def Box {n : ℕ} (z z' b : Point n) : Prop :=
  min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
    min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val

theorem box_comm {n : ℕ} {z z' b : Point n} (h : Box z z' b) : Box z' z b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa [min_comm] using h1, by simpa [max_comm] using h2,
    by simpa [min_comm] using h3, by simpa [max_comm] using h4⟩

end Submission.Obl.FoolingTight__degree_separated

theorem Submission.FoolingTight.degree_separated : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n inst h2 all_black hcard hrowinj hcolinj L D row col row2 col2
    hmL hrL hcL hmD hrD hcD hmaxL hmaxD hLD S hScard hSwhite hleft hright habove hbelow
  classical
  -- ## Step 1: the black cell of every row and of every column
  have hinjrow : Set.InjOn (fun p : Imo2025P6.Point n => p.1) (↑all_black : Set (Imo2025P6.Point n)) := by
    intro p hp q hq hpq
    exact hrowinj p hp q hq (by simpa using congrArg Fin.val hpq)
  have hrowcard : (all_black.image (fun p : Imo2025P6.Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinjrow, hcard]
  have hrowuniv : all_black.image (fun p : Imo2025P6.Point n => p.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hrowcard]
    simp
  have hrowex : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ all_black := by
    intro r
    have hr : r ∈ all_black.image (fun p : Imo2025P6.Point n => p.1) := by
      rw [hrowuniv]; exact Finset.mem_univ r
    obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hr
    exact ⟨p.2, by simpa [← hpr] using hp⟩
  let sigma : Fin n → Fin n := fun r => Classical.choose (hrowex r)
  have hsigma_mem : ∀ r : Fin n, (r, sigma r) ∈ all_black := fun r =>
    Classical.choose_spec (hrowex r)
  have hsigma_uniq : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c = sigma r := by
    intro r c hc
    have heq : (r, c) = (r, sigma r) :=
      hrowinj (r, c) hc (r, sigma r) (hsigma_mem r) rfl
    exact congrArg Prod.snd heq
  have hinjcol : Set.InjOn (fun p : Imo2025P6.Point n => p.2) (↑all_black : Set (Imo2025P6.Point n)) := by
    intro p hp q hq hpq
    exact hcolinj p hp q hq (by simpa using congrArg Fin.val hpq)
  have hcolcard : (all_black.image (fun p : Imo2025P6.Point n => p.2)).card = n := by
    rw [Finset.card_image_of_injOn hinjcol, hcard]
  have hcoluniv : all_black.image (fun p : Imo2025P6.Point n => p.2) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hcolcard]
    simp
  have hcolex : ∀ c : Fin n, ∃ r : Fin n, (r, c) ∈ all_black := by
    intro c
    have hc : c ∈ all_black.image (fun p : Imo2025P6.Point n => p.2) := by
      rw [hcoluniv]; exact Finset.mem_univ c
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hc
    exact ⟨p.1, by simpa [← hpc] using hp⟩
  let tau : Fin n → Fin n := fun c => Classical.choose (hcolex c)
  have htau_mem : ∀ c : Fin n, (tau c, c) ∈ all_black := fun c =>
    Classical.choose_spec (hcolex c)
  have htau_uniq : ∀ (c : Fin n) (r : Fin n), (r, c) ∈ all_black → r = tau c := by
    intro c r hr
    have heq : (r, c) = (tau c, c) :=
      hcolinj (r, c) hr (tau c, c) (htau_mem c) rfl
    exact congrArg Prod.fst heq
  -- ## Step 2: two cells in the same row
  have hsame_row : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1 = z'.1 →
      Submission.Obl.FoolingTight__degree_separated.Box z z' (z.1, sigma z.1) := by
    intro z hz z' hz' hne hrow
    have hb : (z.1, sigma z.1) ∈ all_black := hsigma_mem z.1
    have hzw : z ∉ all_black := hSwhite z hz
    have hz'w : z' ∉ all_black := hSwhite z' hz'
    have hz_ne : z.2 ≠ sigma z.1 := by
      intro h
      exact hzw (by rw [show z = (z.1, sigma z.1) from Prod.ext rfl h]; exact hb)
    have hz'_ne : z'.2 ≠ sigma z.1 := by
      intro h
      exact hz'w (by rw [show z' = (z.1, sigma z.1) from Prod.ext hrow.symm h]; exact hb)
    by_cases h1 : z.2.val < (sigma z.1).val
    · by_cases h2 : z'.2.val < (sigma z.1).val
      · -- both left: the two cells would both be the unique left cell of the row
        have hpos : 0 < (sigma z.1).val := lt_of_le_of_lt (Nat.zero_le _) h1
        obtain ⟨w, hw, huniq⟩ := hleft z.1 (sigma z.1) hb hpos
        have hz_eq : z = w := huniq z ⟨hz, rfl, h1⟩
        have hz'_eq : z' = w := huniq z' ⟨hz', hrow.symm, h2⟩
        exact absurd (hz_eq.trans hz'_eq.symm) hne
      · -- z left, z' right of the black column: the black cell is the witness
        have h2' : (sigma z.1).val < z'.2.val := by
          rcases lt_trichotomy z'.2.val (sigma z.1).val with h | h | h
          · exact absurd h h2
          · exact absurd (Fin.ext h) hz'_ne
          · exact h
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact min_le_left _ _
        · exact le_max_left _ _
        · exact le_trans (min_le_left _ _) (le_of_lt h1)
        · exact le_trans (le_of_lt h2') (le_max_right _ _)
    · have h1' : (sigma z.1).val < z.2.val := by
        rcases lt_trichotomy z.2.val (sigma z.1).val with h | h | h
        · exact absurd h h1
        · exact absurd (Fin.ext h) hz_ne
        · exact h
      by_cases h2 : z'.2.val < (sigma z.1).val
      · -- z right, z' left of the black column: the black cell is the witness
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact min_le_left _ _
        · exact le_max_left _ _
        · exact le_trans (min_le_right _ _) (le_of_lt h2)
        · exact le_trans (le_of_lt h1') (le_max_left _ _)
      · -- both right
        have h2' : (sigma z.1).val < z'.2.val := by
          rcases lt_trichotomy z'.2.val (sigma z.1).val with h | h | h
          · exact absurd h h2
          · exact absurd (Fin.ext h) hz'_ne
          · exact h
        have hcn : (sigma z.1).val < n - 1 := by
          have := z'.2.isLt
          omega
        obtain ⟨w, hw, huniq⟩ := hright z.1 (sigma z.1) hb hcn
        have hz_eq : z = w := huniq z ⟨hz, rfl, h1'⟩
        have hz'_eq : z' = w := huniq z' ⟨hz', hrow.symm, h2'⟩
        exact absurd (hz_eq.trans hz'_eq.symm) hne
  -- ## Step 3: two cells in the same column
  have hsame_col : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.2 = z'.2 →
      Submission.Obl.FoolingTight__degree_separated.Box z z' (tau z.2, z.2) := by
    intro z hz z' hz' hne hcol
    have hb : (tau z.2, z.2) ∈ all_black := htau_mem z.2
    have hzw : z ∉ all_black := hSwhite z hz
    have hz'w : z' ∉ all_black := hSwhite z' hz'
    have hz_ne : z.1 ≠ tau z.2 := by
      intro h
      exact hzw (by rw [show z = (tau z.2, z.2) from Prod.ext h rfl]; exact hb)
    have hz'_ne : z'.1 ≠ tau z.2 := by
      intro h
      exact hz'w (by rw [show z' = (tau z.2, z.2) from Prod.ext h hcol.symm]; exact hb)
    by_cases h1 : z.1.val < (tau z.2).val
    · by_cases h2 : z'.1.val < (tau z.2).val
      · -- both above
        have hpos : 0 < (tau z.2).val := lt_of_le_of_lt (Nat.zero_le _) h1
        obtain ⟨w, hw, huniq⟩ := habove (tau z.2) z.2 hb hpos
        have hz_eq : z = w := huniq z ⟨hz, rfl, h1⟩
        have hz'_eq : z' = w := huniq z' ⟨hz', hcol.symm, h2⟩
        exact absurd (hz_eq.trans hz'_eq.symm) hne
      · -- z above, z' below: the column black cell is the witness
        have h2' : (tau z.2).val < z'.1.val := by
          rcases lt_trichotomy z'.1.val (tau z.2).val with h | h | h
          · exact absurd h h2
          · exact absurd (Fin.ext h) hz'_ne
          · exact h
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans (min_le_left _ _) (le_of_lt h1)
        · exact le_trans (le_of_lt h2') (le_max_right _ _)
        · simp [hcol]
        · simp [hcol]
    · have h1' : (tau z.2).val < z.1.val := by
        rcases lt_trichotomy z.1.val (tau z.2).val with h | h | h
        · exact absurd h h1
        · exact absurd (Fin.ext h) hz_ne
        · exact h
      by_cases h2 : z'.1.val < (tau z.2).val
      · -- z below, z' above: the column black cell is the witness
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans (min_le_right _ _) (le_of_lt h2)
        · exact le_trans (le_of_lt h1') (le_max_left _ _)
        · simp [hcol]
        · simp [hcol]
      · -- both below
        have h2' : (tau z.2).val < z'.1.val := by
          rcases lt_trichotomy z'.1.val (tau z.2).val with h | h | h
          · exact absurd h h2
          · exact absurd (Fin.ext h) hz'_ne
          · exact h
        have hrn : (tau z.2).val < n - 1 := by
          have := z'.1.isLt
          omega
        obtain ⟨w, hw, huniq⟩ := hbelow (tau z.2) z.2 hb hrn
        have hz_eq : z = w := huniq z ⟨hz, rfl, h1'⟩
        have hz'_eq : z' = w := huniq z' ⟨hz', hcol.symm, h2'⟩
        exact absurd (hz_eq.trans hz'_eq.symm) hne
  -- ## Step 4: distinct rows and columns
  have key : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val →
      ∃ b ∈ all_black, Submission.Obl.FoolingTight__degree_separated.Box z z' b := by
    intro z hz z' hz' hne hlt
    by_cases hcol : z.2 = z'.2
    · exact ⟨(tau z.2, z.2), htau_mem z.2, hsame_col z hz z' hz' hne hcol⟩
    · have hcolne : z.2.val ≠ z'.2.val := fun h => hcol (Fin.ext h)
      have hb : (z.1, sigma z.1) ∈ all_black := hsigma_mem z.1
      have hb' : (z'.1, sigma z'.1) ∈ all_black := hsigma_mem z'.1
      by_cases hin : min z.2.val z'.2.val ≤ (sigma z.1).val ∧ (sigma z.1).val ≤ max z.2.val z'.2.val
      · refine ⟨(z.1, sigma z.1), hb, ?_⟩
        refine ⟨min_le_left _ _, le_max_left _ _, hin.1, hin.2⟩
      · by_cases hin' : min z.2.val z'.2.val ≤ (sigma z'.1).val ∧ (sigma z'.1).val ≤ max z.2.val z'.2.val
        · refine ⟨(z'.1, sigma z'.1), hb', ?_⟩
          refine ⟨min_le_right _ _, le_max_right _ _, hin'.1, hin'.2⟩
        · -- both row black columns lie strictly outside the closed column interval
          have hb_out : (sigma z.1).val < min z.2.val z'.2.val ∨
              max z.2.val z'.2.val < (sigma z.1).val := by
            by_cases hlt' : (sigma z.1).val < min z.2.val z'.2.val
            · exact Or.inl hlt'
            · right
              have hle : min z.2.val z'.2.val ≤ (sigma z.1).val := not_lt.mp hlt'
              exact not_le.mp fun h => hin ⟨hle, h⟩
          have hb'_out : (sigma z'.1).val < min z.2.val z'.2.val ∨
              max z.2.val z'.2.val < (sigma z'.1).val := by
            by_cases hlt' : (sigma z'.1).val < min z.2.val z'.2.val
            · exact Or.inl hlt'
            · right
              have hle : min z.2.val z'.2.val ≤ (sigma z'.1).val := not_lt.mp hlt'
              exact not_le.mp fun h => hin' ⟨hle, h⟩
          -- the four children, one per sign pattern
          rcases hb_out with hbL | hbR
          · rcases hb'_out with hb'L | hb'R
            · -- both left
              have hres := Submission.TightSep.both_lo n h2 all_black hcard hrowinj hcolinj
                L D row col row2 col2 hmL hrL hcL hmD hrD hcD hmaxL hmaxD hLD
                S hScard hSwhite hleft hright habove hbelow
                z hz z' hz' hne hlt hcolne
                (z.1, sigma z.1) hb rfl (z'.1, sigma z'.1) hb' rfl hbL hb'L
              rcases hres with ⟨w, hwm, hwc, hwlo, hwhi⟩ | ⟨w, hwm, hwc, hwlo, hwhi⟩
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_left _ _
                · rw [hwc]; exact le_max_left _ _
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_right _ _
                · rw [hwc]; exact le_max_right _ _
            · -- row z.1 low, row z'.1 high: crossed
              have hres := Submission.TightSep.cross_lo_hi n h2 all_black hcard hrowinj hcolinj
                L D row col row2 col2 hmL hrL hcL hmD hrD hcD hmaxL hmaxD hLD
                S hScard hSwhite hleft hright habove hbelow
                z hz z' hz' hne hlt hcolne
                (z.1, sigma z.1) hb rfl (z'.1, sigma z'.1) hb' rfl hbL hb'R
              rcases hres with ⟨w, hwm, hwc, hwlo, hwhi⟩ | ⟨w, hwm, hwc, hwlo, hwhi⟩
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_left _ _
                · rw [hwc]; exact le_max_left _ _
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_right _ _
                · rw [hwc]; exact le_max_right _ _
          · rcases hb'_out with hb'L | hb'R
            · -- row z.1 high, row z'.1 low: crossed
              have hres := Submission.TightSep.cross_hi_lo n h2 all_black hcard hrowinj hcolinj
                L D row col row2 col2 hmL hrL hcL hmD hrD hcD hmaxL hmaxD hLD
                S hScard hSwhite hleft hright habove hbelow
                z hz z' hz' hne hlt hcolne
                (z.1, sigma z.1) hb rfl (z'.1, sigma z'.1) hb' rfl hbR hb'L
              rcases hres with ⟨w, hwm, hwc, hwlo, hwhi⟩ | ⟨w, hwm, hwc, hwlo, hwhi⟩
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_left _ _
                · rw [hwc]; exact le_max_left _ _
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_right _ _
                · rw [hwc]; exact le_max_right _ _
            · -- both right
              have hres := Submission.TightSep.both_hi n h2 all_black hcard hrowinj hcolinj
                L D row col row2 col2 hmL hrL hcL hmD hrD hcD hmaxL hmaxD hLD
                S hScard hSwhite hleft hright habove hbelow
                z hz z' hz' hne hlt hcolne
                (z.1, sigma z.1) hb rfl (z'.1, sigma z'.1) hb' rfl hbR hb'R
              rcases hres with ⟨w, hwm, hwc, hwlo, hwhi⟩ | ⟨w, hwm, hwc, hwlo, hwhi⟩
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_left _ _
                · rw [hwc]; exact le_max_left _ _
              · refine ⟨w, hwm, ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [min_eq_left (le_of_lt hlt)]; omega
                · rw [max_eq_right (le_of_lt hlt)]; omega
                · rw [hwc]; exact min_le_right _ _
                · rw [hwc]; exact le_max_right _ _
  -- ## Step 5: assemble
  intro z hz z' hz' hne
  change ∃ b ∈ all_black, Submission.Obl.FoolingTight__degree_separated.Box z z' b
  by_cases hrow : z.1 = z'.1
  · exact ⟨(z.1, sigma z.1), hsigma_mem z.1, hsame_row z hz z' hz' hne hrow⟩
  · have hrowne : z.1.val ≠ z'.1.val := fun h => hrow (Fin.ext h)
    rcases lt_or_gt_of_ne hrowne with hlt | hgt
    · exact key z hz z' hz' hne hlt
    · obtain ⟨b, hb, hbox⟩ := key z' hz' z hz (fun h => hne h.symm) hgt
      exact ⟨b, hb, Submission.Obl.FoolingTight__degree_separated.box_comm hbox⟩
