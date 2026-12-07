import Mathlib
import ChallengeDeps
import Submission.Obl.FreeSlack__slot.Witness
set_option linter.unusedVariables false

/-!
# `Submission.FreeSlack.slot`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FreeSlack__slot`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FreeSlack__slot/`
belong to this obligation.
-/

theorem Submission.FreeSlack.slot : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) → (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ B) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ B) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → ∀ (x : Imo2025P6.Point n), x ∈ B → (∀ i : Fin L, (row i, col i) ≠ x) → (∀ i : Fin D, (row2 i, col2 i) ≠ x) → ∃ (k : Fin n) (cst : Fin n) (S : Finset (Imo2025P6.Point n)), (k, cst) ∈ B ∧ (k, cst) ∈ (Finset.univ : Finset (Fin L)).image (fun i => (row i, col i)) ∧ (k, cst) ∈ (Finset.univ : Finset (Fin D)).image (fun i => (row2 i, col2 i)) ∧ (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨ (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val)))) ∧ (∀ z ∈ S, z ∉ B) ∧ ((∃ w : Imo2025P6.Point n, (w.1 ≠ k ∧ ∃ q : Fin n, ((w.1.val < k.val ∧ q.val = w.1.val + 1) ∨ (k.val < w.1.val ∧ q.val + 1 = w.1.val)) ∧ (q, w.2) ∈ B) ∧ (w.1 ≠ k ∧ ∃ c : Fin n, (w.1, c) ∈ B ∧ ((w.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = w.2.val ∧ cst.val < c.val)))) → S.card = 2 * n - 3) ∧ (((¬ (∃ w : Imo2025P6.Point n, (w.1 ≠ k ∧ ∃ q : Fin n, ((w.1.val < k.val ∧ q.val = w.1.val + 1) ∨ (k.val < w.1.val ∧ q.val + 1 = w.1.val)) ∧ (q, w.2) ∈ B) ∧ (w.1 ≠ k ∧ ∃ c : Fin n, (w.1, c) ∈ B ∧ ((w.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = w.2.val ∧ cst.val < c.val))))) → S.card = 2 * n - 2)) := by
  intro n _ hn B hcard hinjrowv hinjcolv L D row col row2 col2 hmemI hrow hcol hmemJ
    hrow2 hcol2 hLmax hDmax hLD x hxB hxI hxJ
  classical
  have hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q := by
    intro p hp q hq h
    exact hinjrowv p hp q hq (congrArg Fin.val h)
  have hinjcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q := by
    intro p hp q hq h
    exact hinjcolv p hp q hq (congrArg Fin.val h)
  let S0 : Submission.Obl.FreeSlack__slot.Setup n :=
    { B := B, hcard := hcard, hinjrow := hinjrow, hinjcol := hinjcol,
      L := L, D := D, row := row, col := col, row2 := row2, col2 := col2,
      hmemI := hmemI, hrow := hrow, hcol := hcol, hmemJ := hmemJ,
      hrow2 := hrow2, hcol2 := hcol2, hLD := hLD,
      x := x, hxB := hxB, hxI := hxI, hxJ := hxJ }
  obtain ⟨p, hp⟩ := S0.exists_meet
  have hp' : p ∈ S0.I ∩ S0.J := by
    rw [hp]
    exact Finset.mem_singleton.mpr rfl
  have hpI : p ∈ S0.I := (Finset.mem_inter.mp hp').1
  have hpJ : p ∈ S0.J := (Finset.mem_inter.mp hp').2
  let k : Fin n := p.1
  let cst : Fin n := p.2
  have hpk : p = (k, cst) := Prod.ext rfl rfl
  have hkI : (k, cst) ∈ S0.I := by
    rw [hpk] at hpI
    exact hpI
  have hkJ : (k, cst) ∈ S0.J := by
    rw [hpk] at hpJ
    exact hpJ
  have hkB : (k, cst) ∈ B := S0.I_subset hkI
  have hσk : S0.sigma k = cst := Submission.Obl.FreeSlack__slot.sigma_k_eq hkI
  have hrxk : S0.rx ≠ k := Submission.Obl.FreeSlack__slot.rx_ne hkI
  refine ⟨k, cst, Finset.univ.filter (Submission.Obl.FreeSlack__slot.slotPred B k cst),
    hkB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hIeq : S0.I = (Finset.univ : Finset (Fin L)).image (fun i => (row i, col i)) :=
      rfl
    rw [hIeq] at hkI
    exact hkI
  · have hJeq : S0.J = (Finset.univ : Finset (Fin D)).image (fun i => (row2 i, col2 i)) :=
      rfl
    rw [hJeq] at hkJ
    exact hkJ
  · intro z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Submission.Obl.FreeSlack__slot.slotPred]
  · intro z hz
    exact Submission.Obl.FreeSlack__slot.slotPred_not_mem_B (S := S0) hkB (by simpa using hz)
  · intro hw
    have hcard := Submission.Obl.FreeSlack__slot.S_card (S := S0) hn hkI hkJ
    rw [Submission.Obl.FreeSlack__slot.inter_card_eq] at hcard
    have hw' : ∃ r : Fin n, Submission.Obl.FreeSlack__slot.coinRow S0.sigma k cst r :=
      (Submission.Obl.FreeSlack__slot.exists_witness_iff hkI hσk).mp hw
    have hpos : 1 ≤ (Finset.univ.filter
        (Submission.Obl.FreeSlack__slot.coinRow S0.sigma k cst)).card := by
      obtain ⟨r, hr⟩ := hw'
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hle := Submission.Obl.FreeSlack__slot.coinRow_filter_card_le_one hkI hkJ hσk hrxk
    have heq : (Finset.univ.filter
        (Submission.Obl.FreeSlack__slot.coinRow S0.sigma k cst)).card = 1 := by omega
    rw [heq] at hcard
    omega
  · intro hw
    have hcard := Submission.Obl.FreeSlack__slot.S_card (S := S0) hn hkI hkJ
    rw [Submission.Obl.FreeSlack__slot.inter_card_eq] at hcard
    have hw' : ¬ ∃ r : Fin n, Submission.Obl.FreeSlack__slot.coinRow S0.sigma k cst r := by
      intro h
      exact hw ((Submission.Obl.FreeSlack__slot.exists_witness_iff hkI hσk).mpr h)
    have hzero : (Finset.univ.filter
        (Submission.Obl.FreeSlack__slot.coinRow S0.sigma k cst)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr
      exact hw' ⟨r, hr⟩
    rw [hzero] at hcard
    omega
