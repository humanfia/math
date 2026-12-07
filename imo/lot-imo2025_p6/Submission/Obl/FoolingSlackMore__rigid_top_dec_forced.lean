import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cut
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card
import Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cover

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_forced`

Glue: the frozen statement follows from the four children of the split (the admissible cut, the
star's whiteness and cardinality, the classification of the star's non-separated pairs, and the
cover of those pairs). No mathematics beyond the children is done here.
-/

set_option linter.unusedVariables false

private lemma pt_ext {n : ℕ} {z z' : Imo2025P6.Point n} (h1 : z.1.val = z'.1.val) (h2 : z.2.val = z'.2.val) : z = z' :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem Submission.FoolingSlackMore.rigid_top_dec_forced : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D < n - 2 → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → ¬((∃ (r0 : Fin n), r0.val = 0 ∧ ∃ (c0 : Fin n), (r0, c0) ∈ all_black ∧ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0))) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ (r0, c0))))) ∨ (∃ (r0 : Fin n), r0.val = n - 1 ∧ ∃ (c0 : Fin n), (r0, c0) ∈ all_black ∧ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0))) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ (r0, c0)))))) → ¬(∀ (r0 : Fin n), r0.val = 0 → ∀ (c0 : Fin n), (r0, c0) ∈ all_black → ¬ (∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0)))) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n _ h2n all_black hcard hrow hcol L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hmaxL hmaxD hle hlt hRig hnotfree hnotforced
  have hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j) :=
    fun i j => hRig row col row2 col2 hI hIrow hIcol hJ hJrow hJcol i j
  obtain ⟨u, v, hu1, hun, hv1, hvn, hQI, hQJ⟩ :=
    Submission.FoolingSlackMore.rigid_top_dec_cut n h2n all_black hcard hrow hcol L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hmaxL hmaxD hlt hdisj
  set S0 : Finset (Imo2025P6.Point n) := Finset.univ.filter (fun z : Imo2025P6.Point n => (z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))) with hS0def
  have hS0mem : ∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))) := by
    intro z; rw [hS0def]; simp
  set C : ℕ := (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∧ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card with hCdef
  have hcardS0 := Submission.FoolingSlackMore.rigid_top_dec_card n h2n all_black hcard hrow hcol L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hmaxL hmaxD hlt hdisj u v hu1 hun hv1 hvn hQI hQJ S0 hS0mem
  obtain ⟨hwhite, hS0card⟩ := hcardS0
  have hS0card' : S0.card + C = 2 * n - 3 := by rw [hCdef]; exact hS0card
  obtain ⟨W, hWsub, hWcard, hcovNW, hcovNE, hcovSW, hcovSE⟩ := Submission.FoolingSlackMore.rigid_top_dec_cover n h2n all_black hcard hrow hcol L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hmaxL hmaxD hlt hdisj u v hu1 hun hv1 hvn hQI hQJ S0 hS0mem
  have hWcard' : W.card + C ≤ n + 1 - L - D - 1 := by rw [hCdef]; exact hWcard
  have hsep : ∀ z ∈ S0 \ W, ∀ z' ∈ S0 \ W, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
    intro z hz z' hz' hne
    have hzS0 : z ∈ S0 := (Finset.mem_sdiff.mp hz).1
    have hzW : z ∉ W := (Finset.mem_sdiff.mp hz).2
    have hz'S0 : z' ∈ S0 := (Finset.mem_sdiff.mp hz').1
    have hz'W : z' ∉ W := (Finset.mem_sdiff.mp hz').2
    by_contra hcon
    rcases Submission.FoolingSlackMore.rigid_top_dec_conflict n h2n all_black hcard hrow hcol u v hu1 hun hv1 hvn S0 hS0mem z hzS0 z' hz'S0 hne hcon with hNW | hNE | hSW | hSE
    · obtain ⟨x, hx, y, hy, hQ1, hQ2, hQ3, hQ4, hfl⟩ := hNW
      rcases hcovNW x hx y hy ⟨hQ1, hQ2, hQ3, hQ4⟩ with hdeg | hbox | hv | hh
      · rcases hdeg with ⟨hdeg1, hdeg2⟩
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hne (pt_ext (by omega) (by omega))
        · exact hne (pt_ext (by omega) (by omega))
      · obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ := hbox
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hcon ⟨b, hb, by omega⟩
        · exact hcon ⟨b, hb, by omega⟩
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hzW (hv z ⟨hz1, hz2⟩)
        · exact hz'W (hv z' ⟨hz1, hz2⟩)
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hz'W (hh z' ⟨hz'1, hz'2⟩)
        · exact hzW (hh z ⟨hz'1, hz'2⟩)
    · obtain ⟨x, hx, y, hy, hQ1, hQ2, hQ3, hQ4, hfl⟩ := hNE
      rcases hcovNE x hx y hy ⟨hQ1, hQ2, hQ3, hQ4⟩ with hdeg | hbox | hv | hh
      · rcases hdeg with ⟨hdeg1, hdeg2⟩
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hne (pt_ext (by omega) (by omega))
        · exact hne (pt_ext (by omega) (by omega))
      · obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ := hbox
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hcon ⟨b, hb, by omega⟩
        · exact hcon ⟨b, hb, by omega⟩
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hzW (hv z ⟨hz1, hz2⟩)
        · exact hz'W (hv z' ⟨hz1, hz2⟩)
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hz'W (hh z' ⟨hz'1, hz'2⟩)
        · exact hzW (hh z ⟨hz'1, hz'2⟩)
    · obtain ⟨x, hx, y, hy, hQ1, hQ2, hQ3, hQ4, hfl⟩ := hSW
      rcases hcovSW x hx y hy ⟨hQ1, hQ2, hQ3, hQ4⟩ with hdeg | hbox | hv | hh
      · rcases hdeg with ⟨hdeg1, hdeg2⟩
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hne (pt_ext (by omega) (by omega))
        · exact hne (pt_ext (by omega) (by omega))
      · obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ := hbox
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hcon ⟨b, hb, by omega⟩
        · exact hcon ⟨b, hb, by omega⟩
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hzW (hv z ⟨hz1, hz2⟩)
        · exact hz'W (hv z' ⟨hz1, hz2⟩)
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hz'W (hh z' ⟨hz'1, hz'2⟩)
        · exact hzW (hh z ⟨hz'1, hz'2⟩)
    · obtain ⟨x, hx, y, hy, hQ1, hQ2, hQ3, hQ4, hfl⟩ := hSE
      rcases hcovSE x hx y hy ⟨hQ1, hQ2, hQ3, hQ4⟩ with hdeg | hbox | hv | hh
      · rcases hdeg with ⟨hdeg1, hdeg2⟩
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hne (pt_ext (by omega) (by omega))
        · exact hne (pt_ext (by omega) (by omega))
      · obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ := hbox
        rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hcon ⟨b, hb, by omega⟩
        · exact hcon ⟨b, hb, by omega⟩
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hzW (hv z ⟨hz1, hz2⟩)
        · exact hz'W (hv z' ⟨hz1, hz2⟩)
      · rcases hfl with ⟨hz1, hz2, hz'1, hz'2⟩ | ⟨hz1, hz2, hz'1, hz'2⟩
        · exact hz'W (hh z' ⟨hz'1, hz'2⟩)
        · exact hzW (hh z ⟨hz'1, hz'2⟩)
  have hcarddiff : (S0 \ W).card = S0.card - W.card := Finset.card_sdiff_of_subset hWsub
  have hbig : n - 1 + L + D - 2 ≤ (S0 \ W).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hbig
  refine ⟨S, ?_, ?_, hScard⟩
  · intro z hz
    exact hwhite z (Finset.mem_sdiff.mp (hSsub hz)).1
  · intro z hz z' hz' hne
    exact hsep z (hSsub hz) z' (hSsub hz') hne
