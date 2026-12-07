import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.ub.saturated_disjoint`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.ub__saturated_disjoint`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/ub__saturated_disjoint/`
belong to this obligation.
-/

namespace Submission.Obl.ub__saturated_disjoint

/-- Arithmetic core of pairwise disjointness of saturated tiles.

The tile `S_{k,j}` has row interval `[45k+j+1, 45k+j+45]` and column
interval `[45(j+1)-1-k, 45(j+2)-2-k]`.  If the row intervals of `(k1,j1)`
and `(k2,j2)` intersect and their column intervals intersect as well, then
`(k1,j1) = (k2,j2)`.  Indeed setting `a = 45k+j` and `b = 45j-k`, the two
intersections say `|a1-a2| <= 44` and `|b1-b2| <= 44`; writing
`Δk = k1-k2`, `Δj = j1-j2`, this gives `|45Δk+Δj| <= 44` and
`|45Δj-Δk| <= 44`, which with `|Δk|,|Δj| <= 43` forces `Δk = Δj = 0`. -/
theorem eq_of_intervals (k1 j1 k2 j2 : ℕ)
    (hk1 : k1 < 44) (hj1 : j1 < 44) (hk2 : k2 < 44) (hj2 : j2 < 44)
    (hxa : 45 * k1 + j1 ≤ 45 * k2 + j2 + 44)
    (hxb : 45 * k2 + j2 ≤ 45 * k1 + j1 + 44)
    (hya : 45 * (j1 + 1) - 1 - k1 ≤ 45 * (j2 + 2) - 2 - k2)
    (hyb : 45 * (j2 + 1) - 1 - k2 ≤ 45 * (j1 + 2) - 2 - k1) :
    k1 = k2 ∧ j1 = j2 := by
  omega

end Submission.Obl.ub__saturated_disjoint

theorem Submission.ub.saturated_disjoint : ∀ (B : Finset (Imo2025P6.Point 2025)) (S : Finset (Imo2025P6.Matilda 2025 B)), (∀ m : Imo2025P6.Matilda 2025 B, m ∈ S ↔ ∃ k j : Fin 44, m.x_min = 45 * k.val + j.val + 1 ∧ m.x_max = 45 * k.val + j.val + 45 ∧ m.y_min = 45 * (j.val + 1) - 1 - k.val ∧ m.y_max = 45 * (j.val + 2) - 2 - k.val) → ∀ m1 ∈ S, ∀ m2 ∈ S, m1 ≠ m2 → ∀ p : Imo2025P6.Point 2025, m1.mem p → m2.mem p → False := by
  intro B S hS m1 hm1 m2 hm2 hne p hp1 hp2
  obtain ⟨k1, j1, hx1, hx1', hy1, hy1'⟩ := (hS m1).mp hm1
  obtain ⟨k2, j2, hx2, hx2', hy2, hy2'⟩ := (hS m2).mp hm2
  simp only [Imo2025P6.Matilda.mem] at hp1 hp2
  obtain ⟨h1a, h1b, h1c, h1d⟩ := hp1
  obtain ⟨h2a, h2b, h2c, h2d⟩ := hp2
  rw [hx1] at h1a
  rw [hx1'] at h1b
  rw [hy1] at h1c
  rw [hy1'] at h1d
  rw [hx2] at h2a
  rw [hx2'] at h2b
  rw [hy2] at h2c
  rw [hy2'] at h2d
  have hxa : 45 * k1.val + j1.val ≤ 45 * k2.val + j2.val + 44 := by omega
  have hxb : 45 * k2.val + j2.val ≤ 45 * k1.val + j1.val + 44 := by omega
  have hya : 45 * (j1.val + 1) - 1 - k1.val ≤ 45 * (j2.val + 2) - 2 - k2.val := by omega
  have hyb : 45 * (j2.val + 1) - 1 - k2.val ≤ 45 * (j1.val + 2) - 2 - k1.val := by omega
  obtain ⟨hk, hj⟩ := Submission.Obl.ub__saturated_disjoint.eq_of_intervals
    k1.val j1.val k2.val j2.val k1.isLt j1.isLt k2.isLt j2.isLt hxa hxb hya hyb
  apply hne
  have e1 : m1.x_min = m2.x_min := by rw [hx1, hx2, hk, hj]
  have e2 : m1.x_max = m2.x_max := by rw [hx1', hx2', hk, hj]
  have e3 : m1.y_min = m2.y_min := by rw [hy1, hy2, hk, hj]
  have e4 : m1.y_max = m2.y_max := by rw [hy1', hy2', hk, hj]
  cases m1
  cases m2
  simp only at e1 e2 e3 e4
  subst e1
  subst e2
  subst e3
  subst e4
  simp
