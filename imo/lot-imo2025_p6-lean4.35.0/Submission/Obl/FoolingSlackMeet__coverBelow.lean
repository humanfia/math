import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackMeet__coverBelow.Basic
import Submission.Obl.FoolingSlackMeet__coverBelow.Low
import Submission.Obl.FoolingSlackMeet__coverBelow.High
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# `Submission.FoolingSlackMeet.coverBelow`

Cover of the lower conflict graph: below the cross row `rstar` there is a set `W` of cells
such that `W.card + d_below <= out_below`, every cell of `W` is a lower cross flag or a lower
own flag, and every non-separated pair of a lower cross flag in row `r` and a lower own flag in
row `r' >= r` meets `W`.

The lower rows split into the **low** rows (black cell left of `cstar`) and the **high** rows
(black cell right of `cstar`), and no conflict mixes the two sides.  On each side the given
chain is an antichain `A` for the order "`a < b` and the values increase" (low) resp.
"`a < b` and the values decrease" (high), and the cover `W` of `Low.lean` / `High.lean` is
built from `A`: the cross flags of the rows outside `A ∪ ↑A`, the own flags of the rows of
`↑A`, minus the coincidence cells.  The two covers are disjoint (their columns lie on opposite
sides of `cstar`), and their cardinalities add up to `out_below - d_below`.
-/

namespace Submission.Obl.FoolingSlackMeet__coverBelow

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- The statement filter over the lower rows is the union of the two side filters. -/
lemma dStat_apply {σ : Fin n → Fin n} {rstar cstar : Fin n} {r : Fin n}
    (hr : rstar.val < r.val) :
    ((∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
      (∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)) ↔
    r ∈ dLow σ rstar cstar ∨ r ∈ dHigh σ rstar cstar := by
  rw [mem_dLow, mem_dHigh]
  constructor
  · rintro (⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩)
    · exact Or.inl ⟨hr, h2, s, hs, h1⟩
    · exact Or.inr ⟨hr, h2, s, hs, h1⟩
  · rintro (⟨-, h2, s, hs, h1⟩ | ⟨-, h2, s, hs, h1⟩)
    · exact Or.inl ⟨s, hs, h1, h2⟩
    · exact Or.inr ⟨s, hs, h1, h2⟩

/-- The lower rows split into the two sides. -/
lemma below_card_eq {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar) :
    (lowRows σ rstar cstar).card + (highRows σ rstar cstar).card =
      (Finset.univ.filter (fun r : Fin n => rstar.val < r.val)).card := by
  classical
  have hpart : lowRows σ rstar cstar ∪ highRows σ rstar cstar =
      Finset.univ.filter (fun r : Fin n => rstar.val < r.val) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact (mem_lowRows.mp h).1
      · exact (mem_highRows.mp h).1
    · intro h
      exact below_partition hσ hc h
  rw [← hpart, Finset.card_union_of_disjoint (disjoint_lowRows_highRows σ rstar cstar)]

lemma below_card_eq_Ioi {σ : Fin n → Fin n} (rstar : Fin n) :
    (Finset.univ.filter (fun r : Fin n => rstar.val < r.val)).card = n - 1 - rstar.val := by
  classical
  have h : (Finset.univ.filter (fun r : Fin n => rstar.val < r.val)) = Finset.Ioi rstar := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    exact Fin.lt_def.symm
  rw [h]
  exact Fin.card_Ioi rstar

/-- The below part of the increasing chain is exactly the set of high chain rows. -/
lemma chain_highRows {σ : Fin n → Fin n}
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    {B : Finset (Point n)} (hgraph : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r)
    {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hx : ∃ i : Fin L, row i = rstar)
    {i : Fin L} (hi : rstar.val < (row i).val) :
    row i ∈ highRows σ rstar cstar := by
  classical
  obtain ⟨i0, hi0⟩ := hx
  have hcol0 : col i0 = cstar := by
    have h1 : col i0 = σ (row i0) := (hgraph (row i0) (col i0)).mp (hmem i0)
    rw [hi0] at h1
    rw [← hc] at h1
    exact h1
  have hii0 : i0 < i := by
    by_contra h
    have hle : i ≤ i0 := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hrow i i0 hlt
      rw [hi0] at this
      omega
    · rw [heq, hi0] at hi
      exact absurd hi (lt_irrefl _)
  rw [mem_highRows]
  refine ⟨hi, ?_⟩
  have h1 : col i0 < col i := hcol i0 i hii0
  rw [hcol0] at h1
  have h2 : col i = σ (row i) := (hgraph (row i) (col i)).mp (hmem i)
  rw [h2] at h1
  exact h1

/-- The below part of the decreasing chain is exactly the set of low chain rows. -/
lemma chain_lowRows {σ : Fin n → Fin n}
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    {B : Finset (Point n)} (hgraph : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r)
    {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hmem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hx : ∃ j : Fin D, row2 j = rstar)
    {j : Fin D} (hj : rstar.val < (row2 j).val) :
    row2 j ∈ lowRows σ rstar cstar := by
  classical
  obtain ⟨j0, hj0⟩ := hx
  have hcol0 : col2 j0 = cstar := by
    have h1 : col2 j0 = σ (row2 j0) := (hgraph (row2 j0) (col2 j0)).mp (hmem j0)
    rw [hj0] at h1
    rw [← hc] at h1
    exact h1
  have hjj0 : j0 < j := by
    by_contra h
    have hle : j ≤ j0 := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hrow j j0 hlt
      rw [hj0] at this
      omega
    · rw [heq, hj0] at hj
      exact absurd hj (lt_irrefl _)
  rw [mem_lowRows]
  refine ⟨hj, ?_⟩
  have h1 : col2 j < col2 j0 := hcol j0 j hjj0
  rw [hcol0] at h1
  have h2 : col2 j = σ (row2 j) := (hgraph (row2 j) (col2 j)).mp (hmem j)
  rw [h2] at h1
  exact h1

end Submission.Obl.FoolingSlackMeet__coverBelow

open Submission.Obl.FoolingSlackMeet__coverBelow

theorem Submission.FoolingSlackMeet.coverBelow : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (σ : Fin n → Fin n) (rstar cstar : Fin n) (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cstar = σ rstar → (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∃ i : Fin L, row i = rstar) → (∃ j : Fin D, row2 j = rstar) → ∃ W : Finset (Imo2025P6.Point n), W.card + (Finset.univ.filter (fun r : Fin n => rstar.val < r.val ∧ (((∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨ ((∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))))).card ≤ ((n - 1 - rstar.val) - (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card - (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card) ∧ (∀ z : Imo2025P6.Point n, z ∈ W → (rstar.val < z.1.val ∧ (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∨ rstar.val < z.1.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨ ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)))) ∧ (∀ z : Imo2025P6.Point n, rstar.val < z.1.val ∧ (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) → ∀ z' : Imo2025P6.Point n, rstar.val < z'.1.val ∧ ((z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val) ∨ ((σ z'.1).val + 1 = z'.2.val ∧ cstar.val < (σ z'.1).val)) → z ≠ z' → z.1.val ≤ z'.1.val → ¬ (∃ b : Imo2025P6.Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → z ∈ W ∨ z' ∈ W) := by
  intro n inst h2 B σ rstar cstar L D row col row2 col2 hgraph hσinj hcstar hmem hrowI hcolI
    hmem2 hrow2 hcol2 hxI hxJ
  classical
  have hB : ∀ r : Fin n, (r, σ r) ∈ B := fun r => (hgraph r (σ r)).mpr rfl
  -- the two antichains
  let AJ : Finset (Fin n) := (lowRows σ rstar cstar).filter (fun r => ∃ j : Fin D, row2 j = r)
  let AI : Finset (Fin n) := (highRows σ rstar cstar).filter (fun r => ∃ i : Fin L, row i = r)
  have hrow_inj : Function.Injective row := by
    intro a b h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (ne_of_lt (hrowI a b hlt))
    · exact absurd h.symm (ne_of_lt (hrowI b a hlt))
  have hrow2_inj : Function.Injective row2 := by
    intro a b h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (ne_of_lt (hrow2 a b hlt))
    · exact absurd h.symm (ne_of_lt (hrow2 b a hlt))
  have hantiJ : ∀ a ∈ AJ, ∀ b ∈ AJ, a < b → (σ b).val < (σ a).val := by
    intro a ha b hb hab
    obtain ⟨-, j, hj⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hb
    have hjk : j < k := by
      by_contra h
      have hle : k ≤ j := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hlt' : row2 k < row2 j := hrow2 k j hlt
        rw [hk, hj] at hlt'
        exact absurd hlt' (not_lt_of_ge (le_of_lt hab))
      · rw [heq] at hk
        rw [hk] at hj
        rw [hj] at hab
        exact absurd hab (lt_irrefl _)
    have h1 : col2 k < col2 j := hcol2 j k hjk
    have h2 : col2 j = σ a := by
      rw [← hj]; exact (hgraph (row2 j) (col2 j)).mp (hmem2 j)
    have h3 : col2 k = σ b := by
      rw [← hk]; exact (hgraph (row2 k) (col2 k)).mp (hmem2 k)
    rw [h2, h3] at h1
    exact h1
  have hantiI : ∀ a ∈ AI, ∀ b ∈ AI, a < b → (σ a).val < (σ b).val := by
    intro a ha b hb hab
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hb
    have hik : i < k := by
      by_contra h
      have hle : k ≤ i := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hlt' : row k < row i := hrowI k i hlt
        rw [hk, hi] at hlt'
        exact absurd hlt' (not_lt_of_ge (le_of_lt hab))
      · rw [heq] at hk
        rw [hk] at hi
        rw [hi] at hab
        exact absurd hab (lt_irrefl _)
    have h1 : col i < col k := hcolI i k hik
    have h2 : col i = σ a := by
      rw [← hi]; exact (hgraph (row i) (col i)).mp (hmem i)
    have h3 : col k = σ b := by
      rw [← hk]; exact (hgraph (row k) (col k)).mp (hmem k)
    rw [h2, h3] at h1
    exact h1
  -- the cardinalities of the two chain parts
  have hAJcard : AJ.card = (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card := by
    have hEq : AJ = (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).image row2 := by
      ext r
      simp only [AJ, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hrlow, j, hj⟩
        exact ⟨j, by rw [hj]; exact (mem_lowRows.mp hrlow).1, hj⟩
      · rintro ⟨j, hrj, hj⟩
        refine ⟨?_, j, hj⟩
        rw [← hj]
        exact chain_lowRows hcstar hgraph hmem2 hrow2 hcol2 hxJ hrj
    rw [hEq]
    exact Finset.card_image_of_injOn (fun a _ b _ h => hrow2_inj h)
  have hAIcard : AI.card = (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card := by
    have hEq : AI = (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).image row := by
      ext r
      simp only [AI, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hrhigh, i, hi⟩
        exact ⟨i, by rw [hi]; exact (mem_highRows.mp hrhigh).1, hi⟩
      · rintro ⟨i, hri, hi⟩
        refine ⟨?_, i, hi⟩
        rw [← hi]
        exact chain_highRows hcstar hgraph hmem hrowI hcolI hxI hri
    rw [hEq]
    exact Finset.card_image_of_injOn (fun a _ b _ h => hrow_inj h)
  have hAJsub : AJ ⊆ lowRows σ rstar cstar := fun _ hr => (Finset.mem_filter.mp hr).1
  have hAIsub : AI ⊆ highRows σ rstar cstar := fun _ hr => (Finset.mem_filter.mp hr).1
  -- the two side covers
  obtain ⟨Wl, hflagl, hcovl, hcardl⟩ :=
    low_side hσinj hcstar hB hAJsub hantiJ
  obtain ⟨Wh, hflagh, hcovh, hcardh⟩ :=
    high_side hσinj hcstar hB hAIsub hantiI
  refine ⟨Wl ∪ Wh, ?hcard, ?hflag, ?hcov⟩
  · -- cardinality
    have hunion : (Wl ∪ Wh).card ≤ Wl.card + Wh.card := Finset.card_union_le _ _
    have hd : (dStat σ rstar cstar).card = (dLow σ rstar cstar).card + (dHigh σ rstar cstar).card :=
      card_dStat σ rstar cstar
    have hpartition : (lowRows σ rstar cstar).card + (highRows σ rstar cstar).card =
        (Finset.univ.filter (fun r : Fin n => rstar.val < r.val)).card :=
      below_card_eq hσinj hcstar
    have hIoi := below_card_eq_Ioi (σ := σ) rstar
    have hAJle : AJ.card ≤ (lowRows σ rstar cstar).card := Finset.card_le_card hAJsub
    have hAIle : AI.card ≤ (highRows σ rstar cstar).card := Finset.card_le_card hAIsub
    change (Wl ∪ Wh).card + (dStat σ rstar cstar).card ≤
      ((n - 1 - rstar.val) - (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card -
        (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card)
    rw [hd, ← hAIcard, ← hAJcard]
    calc (Wl ∪ Wh).card + ((dLow σ rstar cstar).card + (dHigh σ rstar cstar).card)
        ≤ (Wl.card + Wh.card) + ((dLow σ rstar cstar).card + (dHigh σ rstar cstar).card) := by
          omega
      _ = (Wl.card + (dLow σ rstar cstar).card) + (Wh.card + (dHigh σ rstar cstar).card) := by ring
      _ ≤ ((lowRows σ rstar cstar).card - AJ.card) + ((highRows σ rstar cstar).card - AI.card) := by
          omega
      _ = ((lowRows σ rstar cstar).card + (highRows σ rstar cstar).card) - AJ.card - AI.card := by
          omega
      _ = (n - 1 - rstar.val) - AI.card - AJ.card := by
          rw [hpartition, hIoi, Nat.sub_right_comm]
  · -- every cell of the cover is a lower cross or own flag
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · rcases hflagl z h with ⟨h1, s, hs, hc⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, s, hs, hc⟩
      · exact Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · rcases hflagh z h with ⟨h1, s, hs, hc⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, s, hs, hc⟩
      · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩
  · -- every conflict is covered
    intro z hz z' hz' hne hle hsep
    obtain ⟨hz1, hzcross⟩ := hz
    obtain ⟨hz'1, hz'own⟩ := hz'
    rcases hz'own with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hcovl z z' hz1 hzcross hz'1 h1 h2 hne hle hsep with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · rcases hcovh z z' hz1 hzcross hz'1 h1 h2 hne hle hsep with h | h
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr (Finset.mem_union_right _ h)
