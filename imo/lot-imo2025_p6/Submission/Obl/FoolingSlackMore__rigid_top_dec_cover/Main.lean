import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cover.Basic
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cover.Cover
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.Obl.FoolingSlackMore__rigid_top_dec_cover.Main`

The construction of the cover `W` of `Submission.FoolingSlackMore.rigid_top_dec_cover`: the
off-chain cells number `n - L - D`, the candidate cover `CSet` has at most one cell per off-chain
cell, every coin cell is in `CSet`, and removing the coins gives the required `W`.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_cover

open Imo2025P6

variable {n : ℕ} {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
variable {B : Finset (Point n)} {u v : ℕ}

/-- The number of black cells off the two chains is `n - L - D`. -/
lemma card_offChain
    (hI_mem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hJ_mem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    (hBcard : B.card = n) :
    (OffChain row col row2 col2 B).card = n - L - D := by
  classical
  have hinjI : Function.Injective (fun i : Fin L => (row i, col i)) := by
    intro i j hij
    have h1 : row i = row j := congrArg Prod.fst hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h1 (ne_of_lt (hIr i j h))
    · exact absurd h1.symm (ne_of_lt (hIr j i h))
  have hinjJ : Function.Injective (fun j : Fin D => (row2 j, col2 j)) := by
    intro i j hij
    have h1 : row2 i = row2 j := congrArg Prod.fst hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h1 (ne_of_lt (hJr i j h))
    · exact absurd h1.symm (ne_of_lt (hJr j i h))
  have hIcard : (Finset.univ.image (fun i : Fin L => (row i, col i))).card = L := by
    rw [Finset.card_image_of_injective _ hinjI, Finset.card_univ, Fintype.card_fin]
  have hJcard : (Finset.univ.image (fun j : Fin D => (row2 j, col2 j))).card = D := by
    rw [Finset.card_image_of_injective _ hinjJ, Finset.card_univ, Fintype.card_fin]
  have hdisj' : Disjoint (Finset.univ.image (fun i : Fin L => (row i, col i)))
      (Finset.univ.image (fun j : Fin D => (row2 j, col2 j))) := by
    rw [Finset.disjoint_left]
    intro p hpI hpJ
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hpI
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hpJ
    exact hdisj i j (hi.trans hj.symm)
  have hfilter : ChainSet row col row2 col2 B =
      Finset.univ.image (fun i : Fin L => (row i, col i)) ∪
      Finset.univ.image (fun j : Fin D => (row2 j, col2 j)) := by
    ext z
    rw [mem_ChainSet_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl ⟨h.choose, h.choose_spec⟩
      · exact Or.inr ⟨h.choose, h.choose_spec⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨hi ▸ hI_mem i, Or.inl ⟨i, hi⟩⟩
      · exact ⟨hj ▸ hJ_mem j, Or.inr ⟨j, hj⟩⟩
  have hchainCard : (ChainSet row col row2 col2 B).card = L + D := by
    rw [hfilter, Finset.card_union_of_disjoint hdisj', hIcard, hJcard]
  have hunion : ChainSet row col row2 col2 B ∪ OffChain row col row2 col2 B = B := by
    ext z
    rw [Finset.mem_union, mem_ChainSet_iff, mem_OffChain_iff]
    tauto
  have hdisjCO : Disjoint (ChainSet row col row2 col2 B) (OffChain row col row2 col2 B) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [mem_ChainSet_iff] at h1
    rw [mem_OffChain_iff] at h2
    exact h2.2 h1.2
  have hoffcard : (OffChain row col row2 col2 B).card =
      B.card - (ChainSet row col row2 col2 B).card := by
    have h := Finset.card_union_of_disjoint hdisjCO
    rw [hunion] at h
    omega
  have hsub : ChainSet row col row2 col2 B ⊆ B := by
    intro z hz
    rw [mem_ChainSet_iff] at hz
    exact hz.1
  have hle : (ChainSet row col row2 col2 B).card ≤ B.card := Finset.card_le_card hsub
  omega

/-- The candidate cover has at most one cell per off-chain black cell.  The map sends each cell
of `CSet` to the off-chain cell that designated it; distinct cells cannot share a designated
cell, because a fixed black cell has at most one `V`-flag and at most one `H`-flag. -/
lemma card_CSet_le :
    (CSet u v row col row2 col2 B).card ≤ (OffChain row col row2 col2 B).card := by
  classical
  have hex : ∀ w ∈ CSet u v row col row2 col2 B,
      ∃ z ∈ OffChain row col row2 col2 B,
        (Forced u v row col row2 col2 B z ∧ IsVFlag u w z) ∨
        (¬ Forced u v row col row2 col2 B z ∧ IsHFlag v w z) := by
    intro w hw
    rwa [mem_CSet_iff] at hw
  let f : Point n → Point n := fun w =>
    if h : w ∈ CSet u v row col row2 col2 B then Classical.choose (hex w h) else w
  have hf_mem : ∀ w ∈ CSet u v row col row2 col2 B,
      f w ∈ OffChain row col row2 col2 B := by
    intro w hw
    simp only [f, dif_pos hw]
    exact (Classical.choose_spec (hex w hw)).1
  have hf_inj : ∀ w ∈ CSet u v row col row2 col2 B, ∀ w' ∈ CSet u v row col row2 col2 B,
      f w = f w' → w = w' := by
    intro w hw w' hw' heq
    have hs := Classical.choose_spec (hex w hw)
    have hs' := Classical.choose_spec (hex w' hw')
    have hz : Classical.choose (hex w hw) = Classical.choose (hex w' hw') := by
      simpa only [f, dif_pos hw, dif_pos hw'] using heq
    rw [← hz] at hs'
    rcases hs.2 with ⟨hfz, hv⟩ | ⟨hnfz, hh⟩
    · rcases hs'.2 with ⟨hfz', hv'⟩ | ⟨hnfz', hh'⟩
      · exact IsVFlag.unique_cell hv hv'
      · exact absurd hfz hnfz'
    · rcases hs'.2 with ⟨hfz', hv'⟩ | ⟨hnfz', hh'⟩
      · exact absurd hfz' hnfz
      · exact IsHFlag.unique_cell hh hh'
  exact Finset.card_le_card_of_injOn f (fun w hw => hf_mem w hw) hf_inj

/-- Every coin cell lies in the candidate cover: a cell that is both a `V`-flag and an `H`-flag is
the common diagonal neighbour of two black cells, at least one of which is off-chain. -/
lemma CoinSet_subset_CSet
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hIc : ∀ i j : Fin L, i < j → col i < col j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJc : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    CoinSet B u v ⊆ CSet u v row col row2 col2 B := by
  classical
  intro w hw
  rw [mem_CoinSet_iff] at hw
  obtain ⟨⟨x, hxB, hxV⟩, ⟨y, hyB, hyH⟩⟩ := hw
  rw [isVFlag_iff] at hxV
  rw [isHFlag_iff] at hyH
  have hrel : Rel u v x y := by
    rcases hxV with ⟨hx2, hxu, hx1⟩ | ⟨hx2, hxu, hx1⟩ <;>
      rcases hyH with ⟨hy1, hyv, hy2⟩ | ⟨hy1, hyv, hy2⟩
    · -- above / left
      have hx2v : x.2.val = w.2.val := by rw [hx2]
      have hy1v : y.1.val = w.1.val := by rw [hy1]
      exact Or.inl ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, by omega, by omega⟩
    · -- above / right
      have hx2v : x.2.val = w.2.val := by rw [hx2]
      have hy1v : y.1.val = w.1.val := by rw [hy1]
      exact Or.inr (Or.inl ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, by omega, by omega⟩)
    · -- below / left
      have hx2v : x.2.val = w.2.val := by rw [hx2]
      have hy1v : y.1.val = w.1.val := by rw [hy1]
      exact Or.inr (Or.inr (Or.inl ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, by omega, by omega⟩))
    · -- below / right
      have hx2v : x.2.val = w.2.val := by rw [hx2]
      have hy1v : y.1.val = w.1.val := by rw [hy1]
      exact Or.inr (Or.inr (Or.inr ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, by omega, by omega⟩))
  by_cases hxc : OnChain row col row2 col2 x
  · -- `y` is the off-chain source
    have hyc : ¬ OnChain row col row2 col2 y := by
      intro hyc
      exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc hrel hxc hyc
    have hnfy : ¬ Forced u v row col row2 col2 B y := by
      rintro ⟨c, hcB, hcc, hrel'⟩
      exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc (Rel.trans hrel hrel') hxc hcc
    rw [mem_CSet_iff]
    exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩, Or.inr ⟨hnfy, (isHFlag_iff).2 hyH⟩⟩
  · by_cases hfx : Forced u v row col row2 col2 B x
    · -- `x` is the off-chain source and is forced
      rw [mem_CSet_iff]
      exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩, Or.inl ⟨hfx, (isVFlag_iff).2 hxV⟩⟩
    · -- `x` is not forced, so neither is `y`
      have hnfy : ¬ Forced u v row col row2 col2 B y := by
        rintro ⟨c, hcB, hcc, hrel'⟩
        exact hfx ⟨c, hcB, hcc, Rel.trans hrel hrel'⟩
      have hyc : ¬ OnChain row col row2 col2 y := by
        intro hyc
        exact hfx ⟨y, hyB, hyc, hrel⟩
      rw [mem_CSet_iff]
      exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩, Or.inr ⟨hnfy, (isHFlag_iff).2 hyH⟩⟩

/-- The cover `W` consists of star cells. -/
lemma WSet_subset_S0
    {S0 : Finset (Point n)}
    (hS0 : ∀ z : Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨
      (∃ x ∈ B, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
        (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨
      (∃ x ∈ B, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
        (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) :
    WSet u v row col row2 col2 B ⊆ S0 := by
  intro w hw
  rw [mem_WSet_iff] at hw
  obtain ⟨hwC, -⟩ := hw
  rw [mem_CSet_iff] at hwC
  obtain ⟨z, hzoff, hz | hz⟩ := hwC
  · obtain ⟨hzB, -⟩ := (mem_OffChain_iff).1 hzoff
    exact (hS0 w).2 (Or.inr (Or.inl ⟨z, hzB, hz.2⟩))
  · obtain ⟨hzB, -⟩ := (mem_OffChain_iff).1 hzoff
    exact (hS0 w).2 (Or.inr (Or.inr ⟨z, hzB, hz.2⟩))


/-- The coin set of the frozen statement is `CoinSet`. -/
lemma coin_filter_eq (B : Finset (Point n)) (u v : ℕ) :
    (Finset.univ.filter (fun z : Point n =>
      (∃ x ∈ B, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
        (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∧
      (∃ x ∈ B, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
        (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) = CoinSet B u v := by
  ext z
  simp only [CoinSet, IsCoin, IsVFlag, IsHFlag, Finset.mem_filter, Finset.mem_univ, true_and]
  simp

/-- The frozen statement of `Submission.FoolingSlackMore.rigid_top_dec_cover` (o198). -/
theorem main : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D < n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → ∃ W : Finset (Imo2025P6.Point n), W ⊆ S0 ∧ W.card + (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∧ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card ≤ n + 1 - L - D - 1 ∧ ((∀ x ∈ all_black, ∀ y ∈ all_black, y.1.val < x.1.val ∧ x.2.val < y.2.val ∧ x.1.val < u ∧ y.2.val < v → (x.1.val = y.1.val + 1 ∧ y.2.val = x.2.val + 1) ∨ (∃ b ∈ all_black, y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧ x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1) ∨ (∀ z : Imo2025P6.Point n, z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val → z ∈ W) ∨ (∀ z : Imo2025P6.Point n, z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val → z ∈ W))) ∧ ((∀ x ∈ all_black, ∀ y ∈ all_black, y.1.val < x.1.val ∧ y.2.val < x.2.val ∧ x.1.val < u ∧ v ≤ y.2.val → (x.1.val = y.1.val + 1 ∧ x.2.val = y.2.val + 1) ∨ (∃ b ∈ all_black, y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧ y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val) ∨ (∀ z : Imo2025P6.Point n, z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val → z ∈ W) ∨ (∀ z : Imo2025P6.Point n, z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val → z ∈ W))) ∧ ((∀ x ∈ all_black, ∀ y ∈ all_black, x.1.val < y.1.val ∧ x.2.val < y.2.val ∧ u ≤ x.1.val ∧ y.2.val < v → (x.1.val + 1 = y.1.val ∧ x.2.val + 1 = y.2.val) ∨ (∃ b ∈ all_black, x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧ x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1) ∨ (∀ z : Imo2025P6.Point n, x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val → z ∈ W) ∨ (∀ z : Imo2025P6.Point n, z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val → z ∈ W))) ∧ ((∀ x ∈ all_black, ∀ y ∈ all_black, x.1.val < y.1.val ∧ y.2.val < x.2.val ∧ u ≤ x.1.val ∧ v ≤ y.2.val → (x.1.val + 1 = y.1.val ∧ y.2.val + 1 = x.2.val) ∨ (∃ b ∈ all_black, x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧ y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val) ∨ (∀ z : Imo2025P6.Point n, x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val → z ∈ W) ∨ (∀ z : Imo2025P6.Point n, z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val → z ∈ W))) := by
  intro n inst hn all_black hBcard hrow hcol L D row col row2 col2
    hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hImax hJmax hslack hdisj
    u v hu1 hun hv1 hvn hcutI hcutJ S0 hS0
  refine ⟨WSet u v row col row2 col2 all_black, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact WSet_subset_S0 hS0
  · rw [coin_filter_eq]
    have hoff := card_offChain (L := L) (D := D) (row := row) (col := col) (row2 := row2)
      (col2 := col2) (B := all_black) hI_mem hJ_mem hI_row hJ_row hdisj hBcard
    have hCle := card_CSet_le (L := L) (D := D) (row := row) (col := col) (row2 := row2)
      (col2 := col2) (B := all_black) (u := u) (v := v)
    have hsub := CoinSet_subset_CSet (L := L) (D := D) (row := row) (col := col) (row2 := row2)
      (col2 := col2) (B := all_black) hcutI hcutJ hI_row hI_col hJ_row hJ_col
    have hsplit : (WSet u v row col row2 col2 all_black).card + (CoinSet all_black u v).card
        = (CSet u v row col row2 col2 all_black).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega
  · rintro x hxB y hyB ⟨hyx, hxy, hxu, hyv⟩
    exact cover_NW hrow hcol hcutI hcutJ hI_row hI_col hJ_row hJ_col hxB hyB hyx hxy hxu hyv
  · rintro x hxB y hyB ⟨hyx, hxy, hxu, hyv⟩
    exact cover_NE hrow hcol hcutI hcutJ hI_row hI_col hJ_row hJ_col hxB hyB hyx hxy hxu hyv
  · rintro x hxB y hyB ⟨hyx, hxy, hxu, hyv⟩
    exact cover_SW hrow hcol hcutI hcutJ hI_row hI_col hJ_row hJ_col hxB hyB hyx hxy hxu hyv
  · rintro x hxB y hyB ⟨hyx, hxy, hxu, hyv⟩
    exact cover_SE hrow hcol hcutI hcutJ hI_row hI_col hJ_row hJ_col hxB hyB hyx hxy hxu hyv

end Submission.Obl.FoolingSlackMore__rigid_top_dec_cover
