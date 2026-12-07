import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.ub.cross_disjoint`

Every saturated tile `S_{k,j}` is disjoint from every border tile `L_t`, `T_t`,
`R_t`, `D_t`.

The proof is a case split on the four border families.  In each case the
membership inequalities of a common cell, together with the coordinate ranges
of the two tiles, form a linear arithmetic system with no solution; `omega`
closes it.
-/

theorem Submission.ub.cross_disjoint : ∀ (B : Finset (Imo2025P6.Point 2025)) (S D : Finset (Imo2025P6.Matilda 2025 B)), (∀ m : Imo2025P6.Matilda 2025 B, m ∈ S ↔ ∃ k j : Fin 44, m.x_min = 45 * k.val + j.val + 1 ∧ m.x_max = 45 * k.val + j.val + 45 ∧ m.y_min = 45 * (j.val + 1) - 1 - k.val ∧ m.y_max = 45 * (j.val + 2) - 2 - k.val) → (∀ m : Imo2025P6.Matilda 2025 B, m ∈ D ↔ ∃ t : Fin 44, (m.x_min = 45 * t.val ∧ m.x_max = 45 * t.val + 44 ∧ m.y_min = 0 ∧ m.y_max = 43 - t.val) ∨ (m.x_min = t.val ∧ m.x_max = t.val ∧ m.y_min = 45 * (t.val + 1) ∧ m.y_max = 2024) ∨ (m.x_min = 45 * (t.val + 1) ∧ m.x_max = 45 * (t.val + 2) - 1 ∧ m.y_min = 2024 - t.val ∧ m.y_max = 2024) ∨ (m.x_min = 1981 + t.val ∧ m.x_max = 1981 + t.val ∧ m.y_min = 0 ∧ m.y_max = 45 * (t.val + 1) - 1)) → ∀ m1 ∈ S, ∀ m2 ∈ D, ∀ p : Imo2025P6.Point 2025, m1.mem p → m2.mem p → False := by
  intro B S D hS hD m1 hm1 m2 hm2 p hp1 hp2
  obtain ⟨k, j, hx1, hx2, hy1, hy2⟩ := (hS m1).mp hm1
  obtain ⟨t, ht | ht | ht | ht⟩ := (hD m2).mp hm2
  · -- `L_t`: rows of the saturated tile start past `45 * t + 44`
    obtain ⟨hx3, hx4, hy3, hy4⟩ := ht
    simp only [Imo2025P6.Matilda.mem] at hp1 hp2
    obtain ⟨ha1, hb1, hc1, hd1⟩ := hp1
    obtain ⟨ha2, hb2, hc2, hd2⟩ := hp2
    omega
  · -- `T_t`: a saturated tile cannot reach column `t` with rows `>= 45 * (t + 1)`
    obtain ⟨hx3, hx4, hy3, hy4⟩ := ht
    simp only [Imo2025P6.Matilda.mem] at hp1 hp2
    obtain ⟨ha1, hb1, hc1, hd1⟩ := hp1
    obtain ⟨ha2, hb2, hc2, hd2⟩ := hp2
    omega
  · -- `R_t`: the only candidate row block is `43`, and its columns stop short
    obtain ⟨hx3, hx4, hy3, hy4⟩ := ht
    simp only [Imo2025P6.Matilda.mem] at hp1 hp2
    obtain ⟨ha1, hb1, hc1, hd1⟩ := hp1
    obtain ⟨ha2, hb2, hc2, hd2⟩ := hp2
    omega
  · -- `D_t`: it would need a row block `>= 44`
    obtain ⟨hx3, hx4, hy3, hy4⟩ := ht
    simp only [Imo2025P6.Matilda.mem] at hp1 hp2
    obtain ⟨ha1, hb1, hc1, hd1⟩ := hp1
    obtain ⟨ha2, hb2, hc2, hd2⟩ := hp2
    omega
