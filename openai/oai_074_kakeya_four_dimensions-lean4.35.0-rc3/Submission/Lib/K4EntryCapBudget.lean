/- Original-reference budgets for finite candidate entry tables.
Adapted from: here:o064
Session x0447, commit b8dc3013,
Submission/Obl/k4_terminal_charts_from_scalar_mesh_row_fit/EntryCapBudget.lean.
The two finite index definitions are from its own NativeEntryPartition.lean,
whose bounded box shape was adapted from this LOT tree o210/x0719,
Entries.lean, commit366dbc27 (from o194/x0672 and o173/x0581).
All cap-sum and cardinality proofs below are x0447's own Mathlib proofs. -/

import Mathlib

namespace Submission.Lib.K4EntryCapBudget

abbrev Codes (K : ℕ) := (Fin 2 → Fin (2 * K + 2)) × Bool × Bool
abbrev Pieces (s K : ℕ) := Fin (2 ^ s) × Codes K

/-- Per-packet cap budgets sum against the original reference weights. The
geometric entry table is charged once, independently of the candidate count. -/
theorem entry_cap_sum_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (old : α → β) (weight cap reference : β → ℝ) {D : ℝ}
    (hw : ∀ b, 0 ≤ weight b) (hD : 0 ≤ D)
    (hreference : (∑ b, weight b * reference b) ≤ 1)
    (hpacket : ∀ b, ((Finset.univ.filter (fun a => old a = b)).card : ℝ) * cap b ≤ D * reference b)
    (s K : ℕ) :
    (∑ e : α × Pieces s K, weight (old e.1) * cap (old e.1)) ≤
      (Fintype.card (Pieces s K) : ℝ) * D := by
  classical
  have hsum : (∑ a, weight (old a) * cap (old a)) =
      ∑ b, weight b * (((Finset.univ.filter (fun a => old a = b)).card : ℝ) * cap b) := by
    calc
      _ = ∑ b, ∑ a, if old a = b then weight b * cap b else 0 := by
        rw [Finset.sum_comm]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have hbudget : (∑ a, weight (old a) * cap (old a)) ≤ D := by
    rw [hsum]
    calc
      _ ≤ ∑ b, weight b * (D * reference b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpacket b) (hw b)
      _ = D * ∑ b, weight b * reference b := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left hreference hD
      _ = D := mul_one _
  calc
    _ = (Fintype.card (Pieces s K) : ℝ) * ∑ a, weight (old a) * cap (old a) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)

/-- The actual bounded midpoint-box table has cubic subdivision cost and only
quadratic geometric-slack cost. Both derivative signs are included. -/
theorem entry_geometric_card_bound {κ : ℝ} (hκ : 1 ≤ κ) (s : ℕ) :
    (Fintype.card (Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊) : ℝ) ≤
      144 * κ ^ 2 * ((2 : ℝ) ^ s) ^ 3 := by
  have hs : 1 ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hκ0 : 0 ≤ κ := by linarith
  have hprod : 1 ≤ κ * (2 : ℝ) ^ s := by nlinarith
  have hceil : (⌈κ * (2 : ℝ) ^ s⌉₊ : ℝ) < κ * (2 : ℝ) ^ s + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hbox : 2 * (⌈κ * (2 : ℝ) ^ s⌉₊ : ℝ) + 2 ≤ 6 * κ * (2 : ℝ) ^ s := by linarith
  have heq (K : ℕ) : (Fintype.card (Pieces s K) : ℝ) =
      4 * (2 : ℝ) ^ s * (2 * K + 2) ^ 2 := by
    simp only [Pieces, Codes, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [heq]
  calc
    _ ≤ 4 * (2 : ℝ) ^ s * (6 * κ * (2 : ℝ) ^ s) ^ 2 := by gcongr
    _ = _ := by ring

/-- Original-reference cancellation removes the number of candidates and old
packets from the global cap sum. Its only costs are subdivision and small slacks. -/
theorem original_entry_cap_power_budget
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (old : α → β) (weight cap reference : β → ℝ) {N κ σ a loss : ℝ}
    (hN : 1 ≤ N) (hκ : 1 ≤ κ) (hκN : κ ≤ N ^ σ)
    (hw : ∀ b, 0 ≤ weight b) (hreference : (∑ b, weight b * reference b) ≤ 1)
    (hpacket : ∀ b, ((Finset.univ.filter (fun x => old x = b)).card : ℝ) * cap b ≤
      (32 * κ * N ^ loss) * reference b)
    (s : ℕ) (hs : (2 : ℝ) ^ s ≤ N ^ a) :
    (∑ e : α × Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊, weight (old e.1) * cap (old e.1)) ≤
      4608 * N ^ (3 * σ + 3 * a + loss) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hκ0 : 0 ≤ κ := by linarith
  have hD : 0 ≤ 32 * κ * N ^ loss := by positivity
  calc
    _ ≤ (Fintype.card (Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊) : ℝ) * (32 * κ * N ^ loss) :=
      entry_cap_sum_le old weight cap reference hw hD hreference hpacket _ _
    _ ≤ (144 * κ ^ 2 * ((2 : ℝ) ^ s) ^ 3) * (32 * κ * N ^ loss) :=
      mul_le_mul_of_nonneg_right (entry_geometric_card_bound hκ s) hD
    _ = 4608 * κ ^ 3 * ((2 : ℝ) ^ s) ^ 3 * N ^ loss := by ring
    _ ≤ 4608 * (N ^ σ) ^ 3 * (N ^ a) ^ 3 * N ^ loss := by gcongr
    _ = 4608 * (N ^ (σ * 3) * N ^ (a * 3) * N ^ loss) := by
      rw [← Real.rpow_mul_natCast hNpos.le σ 3, ← Real.rpow_mul_natCast hNpos.le a 3]
      ring
    _ = _ := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 2 <;> ring

/-- The exact extended-real cap sum of active entries, as used in the final
matching-error budget. Inactive defaults are not charged. -/
theorem original_active_entry_cap_power_budget
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (old : α → β) (weight cap reference : β → ℝ) {N κ σ a loss : ℝ}
    (hN : 1 ≤ N) (hκ : 1 ≤ κ) (hκN : κ ≤ N ^ σ)
    (hw : ∀ b, 0 ≤ weight b) (hcap : ∀ b, 0 ≤ cap b)
    (hreference : (∑ b, weight b * reference b) ≤ 1)
    (hpacket : ∀ b, ((Finset.univ.filter (fun x => old x = b)).card : ℝ) * cap b ≤
      (32 * κ * N ^ loss) * reference b)
    (s : ℕ) (hs : (2 : ℝ) ^ s ≤ N ^ a)
    (active : (α × Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊) → Prop) [DecidablePred active]
    (H : (α × Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊) → ℝ)
    (hH : ∀ e, active e → H e ≤ weight (old e.1) * cap (old e.1)) :
    (∑ e, if active e then ENNReal.ofReal (H e) else 0) ≤
      ENNReal.ofReal (4608 * N ^ (3 * σ + 3 * a + loss)) := by
  have hbudget := original_entry_cap_power_budget old weight cap reference
    hN hκ hκN hw hreference hpacket s hs
  calc
    _ ≤ ∑ e : α × Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊,
        ENNReal.ofReal (weight (old e.1) * cap (old e.1)) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : active e
      · simp only [if_pos he]
        exact ENNReal.ofReal_le_ofReal (hH e he)
      · simp only [if_neg he]
        exact bot_le
    _ = ENNReal.ofReal (∑ e : α × Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊,
        weight (old e.1) * cap (old e.1)) :=
      (ENNReal.ofReal_sum_of_nonneg
        (fun (e : α × Pieces s ⌈κ * (2 : ℝ) ^ s⌉₊) _ => mul_nonneg (hw _) (hcap _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget

end Submission.Lib.K4EntryCapBudget
