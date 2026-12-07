import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMeetCover__leftCover
import Submission.Obl.FoolingSlackMeetCover__rightCover
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMeet.coverAbove`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMeet__coverAbove`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMeet__coverAbove/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackMeet__coverAbove

/-- Cardinality of `filter (p ∨ q)` for predicates that are disjoint on the set. -/
lemma card_filter_or {α : Type*} [DecidableEq α] (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hdisj : ∀ x ∈ s, p x → q x → False) :
    (s.filter (fun x => p x ∨ q x)).card = (s.filter p).card + (s.filter q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  exact hdisj

/-- In `Fin n`, the rows of value `< k` number `k`. -/
lemma card_filter_val_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun r : Fin n => r.val < k)).card = k := by
  have himg : (Finset.univ.filter (fun r : Fin n => r.val < k))
      = (Finset.univ : Finset (Fin k)).image (fun i => (⟨i.val, by omega⟩ : Fin n)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      exact ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact i.isLt
  rw [himg, Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))]
  simp

end Submission.Obl.FoolingSlackMeet__coverAbove

open Submission.Obl.FoolingSlackMeet__coverAbove

theorem Submission.FoolingSlackMeet.coverAbove : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (σ : Fin n → Fin n) (rstar cstar : Fin n) (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cstar = σ rstar → (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∃ i : Fin L, row i = rstar) → (∃ j : Fin D, row2 j = rstar) → ∃ W : Finset (Imo2025P6.Point n), W.card + (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨ ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))))).card ≤ (rstar.val - (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card - (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card) ∧ (∀ z : Imo2025P6.Point n, z ∈ W → (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) ∨ z.1.val < rstar.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨ ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)))) ∧ (∀ z : Imo2025P6.Point n, z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) → ∀ z' : Imo2025P6.Point n, z'.1.val < rstar.val ∧ ((z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val) ∨ ((σ z'.1).val + 1 = z'.2.val ∧ cstar.val < (σ z'.1).val)) → z ≠ z' → z'.1.val ≤ z.1.val → ¬ (∃ b : Imo2025P6.Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → z ∈ W ∨ z' ∈ W) := by
  intro n hn0 hn B σ rstar cstar L D row col row2 col2 hgraph hinj hcstar hmem hrow hcol hmem2 hrow2 hcol2 hex hex2
  obtain ⟨WL, hWLcard, hWLflag, hWLcov⟩ :=
    @Submission.FoolingSlackMeetCover.leftCover n hn0 hn B σ rstar cstar L D row col row2 col2
      hgraph hinj hcstar hmem hrow hcol hmem2 hrow2 hcol2 hex hex2
  obtain ⟨WR, hWRcard, hWRflag, hWRcov⟩ :=
    @Submission.FoolingSlackMeetCover.rightCover n hn0 hn B σ rstar cstar L D row col row2 col2
      hgraph hinj hcstar hmem hrow hcol hmem2 hrow2 hcol2 hex hex2
  refine ⟨WL ∪ WR, ?_, ?_, ?_⟩
  · -- cardinality
    have hdisjLR : Disjoint WL WR := by
      rw [Finset.disjoint_left]
      intro z hzL hzR
      have hL : z.2.val < cstar.val := by
        rcases hWLflag z hzL with ⟨-, s, -, hzs, hlt⟩ | ⟨-, h1, h2⟩
        · rw [hzs]; exact hlt
        · omega
      have hR : cstar.val < z.2.val := by
        rcases hWRflag z hzR with ⟨-, s, -, hzs, hgt⟩ | ⟨-, h1, h2⟩
        · rw [hzs]; exact hgt
        · omega
      omega
    have hunion : (WL ∪ WR).card = WL.card + WR.card := Finset.card_union_of_disjoint hdisjLR
    have hd : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))).card
        = (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val))).card
          + (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))).card := by
      have heq : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))))
          = (Finset.univ.filter (fun r : Fin n => (r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨ (r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))) := by
        apply Finset.filter_congr
        intro r _
        constructor
        · rintro ⟨h, h1 | h2⟩
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (⟨h, h1⟩ | ⟨h, h2⟩)
          · exact ⟨h, Or.inl h1⟩
          · exact ⟨h, Or.inr h2⟩
      rw [heq, card_filter_or]
      intro r _ h1 h2
      obtain ⟨-, s, -, -, hlt⟩ := h1
      obtain ⟨-, s', -, -, hgt⟩ := h2
      omega
    have hnr : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val)).card = rstar.val := by
      simpa using card_filter_val_lt (n := n) rstar.val (le_of_lt rstar.isLt)
    have hn : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val)).card
        = (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (σ r).val < cstar.val)).card
          + (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ cstar.val < (σ r).val)).card := by
      have heq : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val))
          = (Finset.univ.filter (fun r : Fin n => (r.val < rstar.val ∧ (σ r).val < cstar.val) ∨ (r.val < rstar.val ∧ cstar.val < (σ r).val))) := by
        apply Finset.filter_congr
        intro r _
        constructor
        · intro h
          have hne : σ r ≠ cstar := by
            intro hc
            have hr : r = rstar := hinj (hc.trans hcstar)
            exact absurd (congrArg Fin.val hr) (by omega)
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨h, by omega⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact h
      rw [heq, card_filter_or]
      intro r _ h1 h2
      omega
    have ha : (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card
        = (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ (σ (row i)).val < cstar.val)).card
          + (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ cstar.val < (σ (row i)).val)).card := by
      have heq : (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val))
          = (Finset.univ.filter (fun i : Fin L => ((row i).val < rstar.val ∧ (σ (row i)).val < cstar.val) ∨ ((row i).val < rstar.val ∧ cstar.val < (σ (row i)).val))) := by
        apply Finset.filter_congr
        intro i _
        constructor
        · intro h
          have hne : σ (row i) ≠ cstar := by
            intro hc
            have hr : row i = rstar := hinj (hc.trans hcstar)
            exact absurd (congrArg Fin.val hr) (by omega)
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨h, by omega⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact h
      rw [heq, card_filter_or]
      intro i _ h1 h2
      omega
    have hb : (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card
        = (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ (σ (row2 j)).val < cstar.val)).card
          + (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ cstar.val < (σ (row2 j)).val)).card := by
      have heq : (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val))
          = (Finset.univ.filter (fun j : Fin D => ((row2 j).val < rstar.val ∧ (σ (row2 j)).val < cstar.val) ∨ ((row2 j).val < rstar.val ∧ cstar.val < (σ (row2 j)).val))) := by
        apply Finset.filter_congr
        intro j _
        constructor
        · intro h
          have hne : σ (row2 j) ≠ cstar := by
            intro hc
            have hr : row2 j = rstar := hinj (hc.trans hcstar)
            exact absurd (congrArg Fin.val hr) (by omega)
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨h, by omega⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact h
      rw [heq, card_filter_or]
      intro j _ h1 h2
      omega
    omega
  · -- flags
    intro z hz
    rcases Finset.mem_union.mp hz with hzL | hzR
    · rcases hWLflag z hzL with ⟨hr, s, hs, hzs, hlt⟩ | ⟨hr, h1, h2⟩
      · exact Or.inl ⟨hr, s, hs, hzs⟩
      · exact Or.inr ⟨hr, Or.inl ⟨h1, h2⟩⟩
    · rcases hWRflag z hzR with ⟨hr, s, hs, hzs, hgt⟩ | ⟨hr, h1, h2⟩
      · exact Or.inl ⟨hr, s, hs, hzs⟩
      · exact Or.inr ⟨hr, Or.inr ⟨h1, h2⟩⟩
  · -- coverage
    intro z hz z' hz' hne hle hsep
    obtain ⟨hzrow, s, hsval, hzs⟩ := hz
    have hz'row : z'.1.val < rstar.val := hz'.1
    have hσz'ne : (σ z'.1).val ≠ cstar.val := by
      intro hc
      have hne' : σ z'.1 = cstar := Fin.ext hc
      have hr : z'.1 = rstar := hinj (hne'.trans hcstar)
      exact absurd (congrArg Fin.val hr) (by omega)
    have hBmem : (z'.1, σ z'.1) ∈ B := (hgraph z'.1 (σ z'.1)).mpr rfl
    have black_witness : min z.2.val z'.2.val ≤ (σ z'.1).val → (σ z'.1).val ≤ max z.2.val z'.2.val → False := by
      intro h1 h2
      exact hsep ⟨(z'.1, σ z'.1), hBmem, by rw [min_eq_right hle], le_max_right _ _, h1, h2⟩
    have hγne : (σ s).val ≠ cstar.val := by
      intro hγ
      have hz2 : z.2.val = cstar.val := by rw [hzs, hγ]
      rcases hz'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine black_witness ?_ ?_
        · exact le_trans (min_le_right _ _) (by omega)
        · exact le_trans (by omega : (σ z'.1).val ≤ z.2.val) (le_max_left _ _)
      · refine black_witness ?_ ?_
        · exact le_trans (min_le_left _ _) (by omega)
        · exact le_trans (by omega : (σ z'.1).val ≤ z'.2.val) (le_max_right _ _)
    have hside : (σ s).val < cstar.val ↔ (σ z'.1).val < cstar.val := by
      constructor
      · intro hlt
        rcases lt_or_gt_of_ne hσz'ne with h | h
        · exact h
        · rcases hz'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · exfalso
            refine black_witness ?_ ?_
            · exact le_trans (min_le_left _ _) (by omega)
            · exact le_trans (by omega : (σ z'.1).val ≤ z'.2.val) (le_max_right _ _)
      · intro hlt
        rcases lt_or_gt_of_ne hγne with h | h
        · exact h
        · rcases hz'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso
            refine black_witness ?_ ?_
            · exact le_trans (min_le_right _ _) (by omega)
            · exact le_trans (by omega : (σ z'.1).val ≤ z.2.val) (le_max_left _ _)
          · omega
    rcases lt_or_gt_of_ne hγne with hleft | hright
    · have hzc : z.1.val < rstar.val ∧ ∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ (σ s).val < cstar.val :=
        ⟨hzrow, s, hsval, hzs, hleft⟩
      have hz'c : z'.1.val < rstar.val ∧ z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val := by
        refine ⟨hz'row, ?_, hside.mp hleft⟩
        rcases hz'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1
        · exact absurd (hside.mp hleft) (by omega)
      rcases hWLcov z hzc z' hz'c hne hle hsep with hzw | hz'w
      · exact Or.inl (Finset.mem_union.mpr (Or.inl hzw))
      · exact Or.inr (Finset.mem_union.mpr (Or.inl hz'w))
    · have hzc : z.1.val < rstar.val ∧ ∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ cstar.val < (σ s).val :=
        ⟨hzrow, s, hsval, hzs, hright⟩
      have hz'c : z'.1.val < rstar.val ∧ (σ z'.1).val + 1 = z'.2.val ∧ cstar.val < (σ z'.1).val := by
        refine ⟨hz'row, ?_, ?_⟩
        · rcases hz'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (hside.mpr h2) (by omega)
          · exact h1
        · rcases hz'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (hside.mpr h2) (by omega)
          · exact h2
      rcases hWRcov z hzc z' hz'c hne hle hsep with hzw | hz'w
      · exact Or.inl (Finset.mem_union.mpr (Or.inr hzw))
      · exact Or.inr (Finset.mem_union.mpr (Or.inr hz'w))
