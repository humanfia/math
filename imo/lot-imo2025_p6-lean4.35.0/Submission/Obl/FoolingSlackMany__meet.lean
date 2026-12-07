import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMany__meet.Defs
import Submission.Obl.FoolingSlackMeet__slots
import Submission.Obl.FoolingSlackMeet__coverAbove
import Submission.Obl.FoolingSlackMeet__coverBelow
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMany.meet`

Deep slack (`L + D < n - 1`) with the given maximum increasing chain and maximum decreasing
chain sharing a cell `x* = (rstar, cstar)`.  The glue builds the slot set of
`Submission.Obl.FoolingSlackMany__meet.Defs` at `x*`, deletes the two covers supplied by the
children `FoolingSlackMeet.coverAbove` and `FoolingSlackMeet.coverBelow`, and uses the
bookkeeping of `FoolingSlackMeet.slots` for the cardinality and for the classification of the
non-separated pairs.
-/

theorem Submission.FoolingSlackMany.meet : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D < n - 1 ∧ (∃ (i : Fin L) (j : Fin D), (row i, col i) = (row2 j, col2 j)) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2 hmem hrowI hcolI hmem2 hrow2 hcol2
    hmaxL hmaxD hLD hconj
  obtain ⟨hlt, i0, j0, hij⟩ := hconj
  -- uniqueness in `Fin` form
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  have hcolB' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
  -- the graph column map
  choose σ hσ using fun r => Submission.Obl.FoolingSlackMany__meet.exists_black_row hcard hrowB' r
  have hσgraph : ∀ r c, (r, c) ∈ B ↔ c = σ r := by
    intro r c
    constructor
    · intro h
      exact congrArg Prod.snd (hrowB' (r, c) h (r, σ r) (hσ r) rfl)
    · intro h
      rw [h]
      exact hσ r
  have hσinj : Function.Injective σ := by
    intro r r' h
    have he : (r, σ r) = (r', σ r') :=
      hcolB' (r, σ r) (hσ r) (r', σ r') (hσ r') (by rw [h])
    exact congrArg Prod.fst he
  -- the shared cross cell
  set rstar : Fin n := row i0 with hrstar
  set cstar : Fin n := col i0 with hcstar_def
  have hxB : (rstar, cstar) ∈ B := hmem i0
  have hcstar : cstar = σ rstar := (hσgraph rstar cstar).mp hxB
  have hxI : ∃ i : Fin L, row i = rstar := ⟨i0, rfl⟩
  have hxJ : ∃ j : Fin D, row2 j = rstar := ⟨j0, (congrArg Prod.fst hij).symm⟩
  -- the three children
  have h1 := Submission.FoolingSlackMeet.slots n h2 B σ rstar cstar L D row col row2 col2
    hσgraph hσinj hcstar hmem hrowI hcolI hmem2 hrow2 hcol2 hxI hxJ
    (Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar)
    (fun z => Submission.Obl.FoolingSlackMany__meet.mem_slotSet)
  obtain ⟨hwhite, hslack, hcardS0, hclass⟩ := h1
  obtain ⟨Wup, hWup_card, hWup_sub, hWup_cov⟩ :=
    Submission.FoolingSlackMeet.coverAbove n h2 B σ rstar cstar L D row col row2 col2
      hσgraph hσinj hcstar hmem hrowI hcolI hmem2 hrow2 hcol2 hxI hxJ
  obtain ⟨Wdn, hWdn_card, hWdn_sub, hWdn_cov⟩ :=
    Submission.FoolingSlackMeet.coverBelow n h2 B σ rstar cstar L D row col row2 col2
      hσgraph hσinj hcstar hmem hrowI hcolI hmem2 hrow2 hcol2 hxI hxJ
  -- the set to delete and the surviving slot set
  set W : Finset (Imo2025P6.Point n) := Wup ∪ Wdn with hW
  set S : Finset (Imo2025P6.Point n) :=
    Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar \ W with hS
  -- the deleted cells are slots
  have hWupS : Wup ⊆ Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar := by
    intro z hz
    rw [Submission.Obl.FoolingSlackMany__meet.mem_slotSet]
    rcases hWup_sub z hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have hWdnS : Wdn ⊆ Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar := by
    intro z hz
    rw [Submission.Obl.FoolingSlackMany__meet.mem_slotSet]
    rcases hWdn_sub z hz with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hWS : W ⊆ Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar := by
    intro z hz
    rw [hW] at hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hWupS h
    · exact hWdnS h
  -- the survivors are white
  have hSwhite : ∀ z ∈ S, z ∉ B := by
    intro z hz
    exact hwhite z (Finset.mem_sdiff.mp hz).1
  -- the cover cells are deleted cells
  have hWup_in : ∀ u ∈ Wup, u ∈ W := by
    intro u hu
    rw [hW]
    exact Finset.mem_union_left _ hu
  have hWdn_in : ∀ u ∈ Wdn, u ∈ W := by
    intro u hu
    rw [hW]
    exact Finset.mem_union_right _ hu
  -- and pairwise separated
  have hSsep : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → Submission.Obl.FoolingSlackMany__meet.Sep B z z' := by
    intro z hz z' hz' hne
    by_contra hns
    have hzS0 : z ∈ Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar :=
      (Finset.mem_sdiff.mp hz).1
    have hz'S0 : z' ∈ Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar :=
      (Finset.mem_sdiff.mp hz').1
    have hzW : z ∉ W := (Finset.mem_sdiff.mp hz).2
    have hz'W : z' ∉ W := (Finset.mem_sdiff.mp hz').2
    have hcl := hclass z hzS0 z' hz'S0 hne hns
    -- the four possible shapes, in the flattened form of the child's statement
    rcases hcl with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · rcases hWdn_cov z ⟨h1, h2⟩ z' ⟨h3, h4⟩ hne h5 hns with h | h
      · exact hzW (hWdn_in z h)
      · exact hz'W (hWdn_in z' h)
    · rcases hWdn_cov z' ⟨h1, h2⟩ z ⟨h3, h4⟩ (Ne.symm hne) h5
        (fun hc => hns (Submission.Obl.FoolingSlackMany__meet.Sep.symm hc)) with h | h
      · exact hz'W (hWdn_in z' h)
      · exact hzW (hWdn_in z h)
    · rcases hWup_cov z ⟨h1, h2⟩ z' ⟨h3, h4⟩ hne h5 hns with h | h
      · exact hzW (hWup_in z h)
      · exact hz'W (hWup_in z' h)
    · rcases hWup_cov z' ⟨h1, h2⟩ z ⟨h3, h4⟩ (Ne.symm hne) h5
        (fun hc => hns (Submission.Obl.FoolingSlackMany__meet.Sep.symm hc)) with h | h
      · exact hz'W (hWup_in z' h)
      · exact hzW (hWup_in z h)
  -- the cardinality
  have hS_card : S.card = (Submission.Obl.FoolingSlackMany__meet.slotSet σ rstar cstar).card - W.card := by
    rw [hS]
    exact Finset.card_sdiff_of_subset hWS
  have hW_le : W.card ≤ Wup.card + Wdn.card := by
    rw [hW]
    exact Finset.card_union_le _ _
  have hbig : n - 1 + L + D - 2 ≤ S.card := by
    omega
  -- cut down to the exact target size
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hbig
  refine ⟨S', ?_, ?_, hS'card⟩
  · intro z hz
    exact hSwhite z (hS'sub hz)
  · intro z hz z' hz' hne
    exact hSsep z (hS'sub hz) z' (hS'sub hz') hne
