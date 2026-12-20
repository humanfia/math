import Mathlib
import ChallengeDeps
import Submission.Obl.deficiency_identity
import Submission.Obl.chain_compress_cells
import Submission.Obl.chain_delete_tiles
import Submission.Obl.chain_inc_compress
import Submission.Obl.chain_dec_compress
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `Submission.chain_induction`

Board-size induction assembling the chain-choice lemma into the staircase-chain bound
for the 2025 board.  The proof uses the three children of the split:

* `Submission.chain_compress_cells` (compression of the black cells),
* `Submission.chain_delete_tiles` (compression of the tiling),
* `Submission.chain_inc_compress` (increasing chain drop),
* `Submission.chain_dec_compress` (decreasing chain drop),

and the deficiency identity `Submission.deficiency_identity` from the library.
-/

namespace Submission.Obl.chain_induction

/-- A strictly monotone map `Fin L -> Fin n` has `L <= n`. -/
lemma card_le_of_strictMono {n L : ℕ} (f : Fin L → Fin n)
    (h : ∀ i j : Fin L, i < j → f i < f j) : L ≤ n := by
  have hmono : StrictMono f := h
  simpa using Fintype.card_le_of_injective f hmono.injective

/-- A strictly antitone map `Fin L -> Fin n` has `L <= n`. -/
lemma card_le_of_strictAnti {n L : ℕ} (f : Fin L → Fin n)
    (h : ∀ i j : Fin L, i < j → f j < f i) : L ≤ n := by
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (h i j hlt)) hij.symm
    · exact (ne_of_lt (h j i hgt)) hij
  simpa using Fintype.card_le_of_injective f hinj

/-- The arithmetic bookkeeping of the induction step, in the four cases given by the
two "every longest chain contains the deleted cell" propositions. -/
lemma arith_step {n L D L' D' K K' A Bc : ℕ} {PL PD : Prop}
    (hn : 2 ≤ n) (hcard : K' + A + Bc = K) (hb : (n - 1) - 1 + L' + D' ≤ K' + 2)
    (hL1 : L ≤ L' + 1) (hL2 : ¬ PL → L ≤ L')
    (hD1 : D ≤ D' + 1) (hD2 : ¬ PD → D ≤ D')
    (hk1 : 1 ≤ A + Bc) (hk2 : PL → 2 ≤ A + Bc) (hk3 : PD → 2 ≤ A + Bc)
    (hk4 : PL → PD → 3 ≤ A + Bc) :
    n - 1 + L + D ≤ K + 2 := by
  by_cases hPL : PL
  · by_cases hPD : PD
    · have hk := hk4 hPL hPD
      omega
    · have hk := hk2 hPL
      have hD' := hD2 hPD
      omega
  · by_cases hPD : PD
    · have hk := hk3 hPD
      have hL' := hL2 hPL
      omega
    · have hL' := hL2 hPL
      have hD' := hD2 hPD
      omega

end Submission.Obl.chain_induction

theorem Submission.chain_induction : (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∃ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j) ∧ (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row2 i < row2 j) ∧ (∀ i j : Fin D, i < j → col2 j < col2 i) ∧ (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) ∧ (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) ∧ ∃ (r c : Fin n), (r, c) ∈ all_black ∧ 1 ≤ (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card ∧ ((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) → 2 ≤ (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card) ∧ ((∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c) → 2 ≤ (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card) ∧ ((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c) → 3 ≤ (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card)) → (∀ (all_black : Finset (Imo2025P6.Point 2025)) (partition : Finset (Imo2025P6.Matilda 2025 all_black)), Imo2025P6.IsValidConfiguration 2025 all_black partition → ∃ (L D : ℕ) (row col : Fin L → Fin 2025) (row2 col2 : Fin D → Fin 2025), (∀ i : Fin L, (row i, col i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j) ∧ (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row2 i < row2 j) ∧ (∀ i j : Fin D, i < j → col2 j < col2 i) ∧ (∀ (L' : ℕ) (row' col' : Fin L' → Fin 2025), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) ∧ (∀ (D' : ℕ) (row' col' : Fin D' → Fin 2025), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) ∧ L + D ≤ (@Finset.filter (Imo2025P6.Matilda 2025 all_black) (fun M => ¬ ∃ (r c : Fin 2025), (r, c) ∈ all_black ∧ c.val + 1 = M.y_min ∧ M.x_min ≤ r.val ∧ r.val ≤ M.x_max) (Classical.decPred _) partition).card + 2) := by

  intro hchoice all_black partition hv
  have main : ∀ (n : ℕ) (h : NeZero n), 1 ≤ n →
      ∀ (B : Finset (Imo2025P6.Point n)) (P : Finset (@Imo2025P6.Matilda n h B)),
        @Imo2025P6.IsValidConfiguration n h B P →
        ∃ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n),
          (∀ i : Fin L, (row i, col i) ∈ B) ∧
          (∀ i j : Fin L, i < j → row i < row j) ∧
          (∀ i j : Fin L, i < j → col i < col j) ∧
          (∀ i : Fin D, (row2 i, col2 i) ∈ B) ∧
          (∀ i j : Fin D, i < j → row2 i < row2 j) ∧
          (∀ i j : Fin D, i < j → col2 j < col2 i) ∧
          (∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
            (∀ i : Fin L', (row' i, col' i) ∈ B) →
            (∀ i j : Fin L', i < j → row' i < row' j) →
            (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) ∧
          (∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
            (∀ i : Fin D', (row' i, col' i) ∈ B) →
            (∀ i j : Fin D', i < j → row' i < row' j) →
            (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) ∧
          n - 1 + L + D ≤ P.card + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hne hn1 B P hv
      haveI : NeZero n := hne
      by_cases h1 : n = 1
      · -- base case `n = 1`: the single cell is black, there are no tiles, and the
        -- only chains have length `1`
        subst n
        have hneB : B.Nonempty := Finset.card_pos.mp (by rw [hv.1]; omega)
        obtain ⟨p, hp⟩ := hneB
        refine ⟨1, 1, (fun _ => p.1), (fun _ => p.2), (fun _ => p.1), (fun _ => p.2),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; simpa using hp
        · intro i j hij; exact absurd hij (by omega)
        · intro i j hij; exact absurd hij (by omega)
        · intro i; simpa using hp
        · intro i j hij; exact absurd hij (by omega)
        · intro i j hij; exact absurd hij (by omega)
        · intro L' row' col' _ _ hcol'
          exact Submission.Obl.chain_induction.card_le_of_strictMono col' hcol'
        · intro D' row' col' _ _ hcol'
          exact Submission.Obl.chain_induction.card_le_of_strictAnti col' hcol'
        · omega
      · -- induction step
        have hn2 : 2 ≤ n := by omega
        -- the chain-choice hypothesis, giving maximum chains and the black cell
        obtain ⟨L, D, row, col, row2, col2, hcell, hrowm, hcolm, hcell2, hrow2m, hcol2m,
          hmax1, hmax2, r, c, hxB, hk1, hk2, hk3, hk4⟩ := hchoice n hn2 B P hv
        have hrowuniq : ∀ (p : Imo2025P6.Point n), p ∈ B →
            ∀ (q : Imo2025P6.Point n), q ∈ B → p.1.val = q.1.val → p = q :=
          fun p hp q hq h => hv.2.1 p hp q hq h
        have hcoluniq : ∀ (p : Imo2025P6.Point n), p ∈ B →
            ∀ (q : Imo2025P6.Point n), q ∈ B → p.2.val = q.2.val → p = q :=
          fun p hp q hq h => hv.2.2.1 p hp q hq h
        -- the deletion construction: compress the black cells, then the tiling
        haveI : NeZero (n - 1) := ⟨by omega⟩
        obtain ⟨B', rho, gam, hB'card, hB'row, hB'col, hrho, hgam, hmem⟩ :=
          Submission.chain_compress_cells n hn2 B hv.1 hrowuniq hcoluniq r c hxB
        obtain ⟨P', hv', hcard⟩ :=
          Submission.chain_delete_tiles n hn2 B P hv B' rho gam r c hxB hB'card hB'row
            hB'col hrho hgam hmem
        -- the induction hypothesis on the reduced configuration
        obtain ⟨L', D', row', col', row2', col2', hcell', hrowm', hcolm', hcell2', hrow2m',
          hcol2m', hmax1', hmax2', hbound'⟩ :=
          ih (n - 1) (by omega) (inferInstance : NeZero (n - 1)) (by omega) B' P' hv'
        -- the chain drops
        obtain ⟨hL1, hL2⟩ :=
          Submission.chain_inc_compress n hn2 B B' rho gam r c hxB hrowuniq hcoluniq
            hrho hgam hmem L ⟨row, col, hcell, hrowm, hcolm⟩ L' hmax1'
        obtain ⟨hD1, hD2⟩ :=
          Submission.chain_dec_compress n hn2 B B' rho gam r c hxB hrowuniq hcoluniq
            hrho hgam hmem D ⟨row2, col2, hcell2, hrow2m, hcol2m⟩ D' hmax2'
        -- arithmetic
        have hArith : n - 1 + L + D ≤ P.card + 2 :=
          Submission.Obl.chain_induction.arith_step hn2 hcard hbound' hL1 hL2 hD1 hD2
            hk1 hk2 hk3 hk4
        exact ⟨L, D, row, col, row2, col2, hcell, hrowm, hcolm, hcell2, hrow2m, hcol2m,
          hmax1, hmax2, hArith⟩
  -- apply the general statement to the 2025 board
  obtain ⟨L, D, row, col, row2, col2, hcell, hrowm, hcolm, hcell2, hrow2m, hcol2m,
    hmax1, hmax2, hbound⟩ :=
    main 2025 (inferInstance : NeZero 2025) (by norm_num) all_black partition hv
  refine ⟨L, D, row, col, row2, col2, hcell, hrowm, hcolm, hcell2, hrow2m, hcol2m,
    hmax1, hmax2, ?_⟩
  have hdef := Submission.deficiency_identity all_black partition hv
  omega
