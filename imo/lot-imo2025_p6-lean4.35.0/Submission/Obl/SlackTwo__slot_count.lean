import Mathlib
import ChallengeDeps
import Submission.Obl.SlackTwo__slot_count.Basic
set_option linter.unusedVariables false

open Imo2025P6 Submission.Obl.SlackTwo__slot_count

/-!
# `Submission.SlackTwo.slot_count`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SlackTwo__slot_count`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SlackTwo__slot_count/`
belong to this obligation.
-/

theorem Submission.SlackTwo.slot_count : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (x0 : Imo2025P6.Point n), x0 ∈ all_black → (¬ (∃ i : Fin L, (row i, col i) = x0)) → (¬ (∃ j : Fin D, (row2 j, col2 j) = x0)) → (∀ y ∈ all_black, (¬ (∃ i : Fin L, (row i, col i) = y)) → (¬ (∃ j : Fin D, (row2 j, col2 j) = y)) → y = x0) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → S0.card = 2 * n - 4 → ∃ (y z : Imo2025P6.Point n), y ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y)) ∧ (((y.2 = z.2 ∧ ((y.1.val < u ∧ z.1.val + 1 = y.1.val) ∨ (u ≤ y.1.val ∧ y.1.val + 1 = z.1.val))) ∧ (x0.1 = z.1 ∧ ((x0.2.val < v ∧ z.2.val + 1 = x0.2.val) ∨ (v ≤ x0.2.val ∧ x0.2.val + 1 = z.2.val)))) ∨ ((y.1 = z.1 ∧ ((y.2.val < v ∧ z.2.val + 1 = y.2.val) ∨ (v ≤ y.2.val ∧ y.2.val + 1 = z.2.val))) ∧ (x0.2 = z.2 ∧ ((x0.1.val < u ∧ z.1.val + 1 = x0.1.val) ∨ (u ≤ x0.1.val ∧ x0.1.val + 1 = z.1.val))))) := by
  intro n hnz hn B hcard hinjrowv hinjcolv L D row col row2 col2
    hmemI hrow hcol hmemJ hrow2 hcol2 hLmax hDmax hLDle hLD hdisj
    u v hu1 hun hv1 hvn hcutI hcutJ x0 hx0B hx0I hx0J hx0uniq S0 hS0 hS0card
  classical
  have hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q := fun p hp q hq h =>
    hinjrowv p hp q hq (congrArg Fin.val h)
  have hinjcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q := fun p hp q hq h =>
    hinjcolv p hp q hq (congrArg Fin.val h)
  -- the centre cell of the cut
  let c : Point n := (⟨u - 1, by omega⟩, ⟨v - 1, by omega⟩)
  have hc1 : c.1.val = u - 1 := rfl
  have hc2 : c.2.val = v - 1 := rfl
  have hcentre : ∀ z : Point n, IsCentre u v z ↔ z = c := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      apply Prod.ext
      · apply Fin.ext
        show z.1.val = u - 1
        omega
      · apply Fin.ext
        show z.2.val = v - 1
        omega
    · rintro rfl
      exact ⟨by show u - 1 + 1 = u; omega, by show v - 1 + 1 = v; omega⟩
  -- the slot set is the centre together with the two flag sets
  have hS0eq : S0 = insert c (VF u B ∪ HF v B) := by
    ext z
    rw [Finset.mem_insert, Finset.mem_union, hS0 z]
    change (IsCentre u v z ∨ (∃ x ∈ B, IsVFlag u x z) ∨ (∃ x ∈ B, IsHFlag v x z)) ↔
      (z = c ∨ z ∈ VF u B ∨ z ∈ HF v B)
    rw [hcentre z, mem_VF_iff_isVFlag hu1 hun, mem_HF_iff_isHFlag hv1 hvn]
  have hcnotVF : c ∉ VF u B := by
    rw [mem_VF_iff_isVFlag hu1 hun]
    rintro ⟨x, -, hx2, hV⟩
    rcases hV with ⟨hlt, heq⟩ | ⟨hge, heq⟩ <;> omega
  have hcnotHF : c ∉ HF v B := by
    rw [mem_HF_iff_isHFlag hv1 hvn]
    rintro ⟨x, -, hx1, hH⟩
    rcases hH with ⟨hlt, heq⟩ | ⟨hge, heq⟩ <;> omega
  have hcnot : c ∉ VF u B ∪ HF v B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hcnotVF h
    · exact hcnotHF h
  have hS0card' : S0.card = (VF u B ∪ HF v B).card + 1 := by
    rw [hS0eq, Finset.card_insert_of_notMem hcnot]
  -- cardinality of the two flag sets
  have hVFc : (VF u B).card + (badRows B).card = n := VF_card hcard hinjcol
  have hHFc : (HF v B).card + (badCols B).card = n := HF_card hcard hinjrow
  have ha2 : (badRows B).card ≤ 2 := badRows_card_le_two hinjrowv
  have hb2 : (badCols B).card ≤ 2 := badCols_card_le_two hinjcolv
  have hVFeq : (VF u B).card = n - (badRows B).card := by omega
  have hHFeq : (HF v B).card = n - (badCols B).card := by omega
  have hunion : (VF u B ∪ HF v B).card =
      (VF u B).card + (HF v B).card - (VF u B ∩ HF v B).card := Finset.card_union _ _
  have hk_le : (VF u B ∩ HF v B).card ≤ (VF u B).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hk_le2 : (VF u B ∩ HF v B).card ≤ (HF v B).card :=
    Finset.card_le_card Finset.inter_subset_right
  -- the key count: `a + b + c = 5`
  have hkey : (badRows B).card + (badCols B).card + (VF u B ∩ HF v B).card = 5 := by
    omega
  have hkpos : 0 < (VF u B ∩ HF v B).card := by omega
  -- a collision cell
  obtain ⟨z, hzmem⟩ := Finset.card_pos.mp hkpos
  rw [Finset.mem_inter] at hzmem
  obtain ⟨hzVF, hzHF⟩ := hzmem
  rw [mem_VF_iff_isVFlag hu1 hun] at hzVF
  rw [mem_HF_iff_isHFlag hv1 hvn] at hzHF
  obtain ⟨x, hxB, hxz⟩ := hzVF
  obtain ⟨y, hyB, hyz⟩ := hzHF
  have hnotboth : ¬ (OnChains row col row2 col2 x ∧ OnChains row col row2 col2 y) := by
    rintro ⟨hxc, hyc⟩
    exact no_vh_collision hrow hcol hrow2 hcol2 hcutI hcutJ hxc hyc hxz hyz
  have chain_of_ne_x0 : ∀ y : Point n, y ∈ B → y ≠ x0 → OnChains row col row2 col2 y := by
    intro y hyB hyne
    by_contra hc
    exact hyne (hx0uniq y hyB (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h)))
  have hx0or : x = x0 ∨ y = x0 := by
    by_contra h
    exact hnotboth ⟨chain_of_ne_x0 x hxB (fun hx => h (Or.inl hx)),
      chain_of_ne_x0 y hyB (fun hy => h (Or.inr hy))⟩
  rcases hx0or with hx | hy
  · -- the vertical source is the free cell
    have hyne : y ≠ x0 := by
      intro hyeq
      exact not_vh_same_source (hx ▸ hxz) (hyeq ▸ hyz)
    have hychain : OnChains row col row2 col2 y := chain_of_ne_x0 y hyB hyne
    exact ⟨y, z, hyB, hychain, Or.inr ⟨hyz, hx ▸ hxz⟩⟩
  · -- the horizontal source is the free cell
    have hxne : x ≠ x0 := by
      intro hxeq
      exact not_vh_same_source (hxeq ▸ hxz) (hy ▸ hyz)
    have hxchain : OnChains row col row2 col2 x := chain_of_ne_x0 x hxB hxne
    exact ⟨x, z, hxB, hxchain, Or.inl ⟨hxz, hy ▸ hyz⟩⟩

