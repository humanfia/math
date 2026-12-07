import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.ub.black_cells`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.ub__black_cells`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/ub__black_cells/`
belong to this obligation.
-/

namespace Submission.Obl.ub__black_cells

/-- The closed form of the column of the black cell in row `r`:
`c_r = (45 * r + 44) % 2026 = 45 * (r % 45) + 44 - r / 45`.

Writing `r = 45 * k + j` with `k, j < 45` (which holds for every `r < 2025 = 45^2`),
we have `45 * r + 44 = 2026 * k + (45 * j + 44 - k)` with `0 ≤ 45 * j + 44 - k ≤ 2024`,
so the residue modulo `2026` is the parenthesized term. -/
def blackCol (r : Fin 2025) : Fin 2025 :=
  ⟨45 * (r.val % 45) + 44 - r.val / 45, by
    have h1 : r.val % 45 < 45 := Nat.mod_lt _ (by norm_num)
    have h2 : r.val / 45 < 45 := Nat.div_lt_of_lt_mul (by simp)
    omega⟩

/-- The closed form is the promised modular expression. -/
theorem mod_formula (a : ℕ) (ha : a < 2025) :
    (45 * a + 44) % 2026 = 45 * (a % 45) + 44 - a / 45 := by
  have h1 : a % 45 < 45 := Nat.mod_lt _ (by norm_num)
  have h2 : a / 45 < 45 := Nat.div_lt_of_lt_mul (by simpa using ha)
  have hdiv : 45 * (a / 45) + a % 45 = a := Nat.div_add_mod a 45
  have hsub : a / 45 ≤ 45 * (a % 45) + 44 := by omega
  have hlt : 45 * (a % 45) + 44 - a / 45 < 2026 := by omega
  have key : 45 * a + 44 = (45 * (a % 45) + 44 - a / 45) + (a / 45) * 2026 := by omega
  rw [key, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- `blackCol r` is indeed `(45 * r + 44) mod 2026`. -/
theorem blackCol_val (r : Fin 2025) :
    (blackCol r).val = (45 * r.val + 44) % 2026 :=
  (mod_formula r.val r.isLt).symm

/-- Distinct rows have distinct columns. -/
theorem blackCol_injective : Function.Injective blackCol := by
  intro r s h
  have hval : 45 * (r.val % 45) + 44 - r.val / 45 =
      45 * (s.val % 45) + 44 - s.val / 45 := by
    have := congrArg Fin.val h
    simpa [blackCol] using this
  have hr1 : r.val % 45 < 45 := Nat.mod_lt _ (by norm_num)
  have hr2 : r.val / 45 < 45 := Nat.div_lt_of_lt_mul (by simp)
  have hs1 : s.val % 45 < 45 := Nat.mod_lt _ (by norm_num)
  have hs2 : s.val / 45 < 45 := Nat.div_lt_of_lt_mul (by simp)
  have hr : 45 * (r.val / 45) + r.val % 45 = r.val := Nat.div_add_mod r.val 45
  have hs : 45 * (s.val / 45) + s.val % 45 = s.val := Nat.div_add_mod s.val 45
  apply Fin.ext
  omega

end Submission.Obl.ub__black_cells

open Submission.Obl.ub__black_cells in
theorem Submission.ub.black_cells : ∃ (B : Finset (Imo2025P6.Point 2025)), B.card = 2025 ∧ (∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) ∧ (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) ∧ (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) := by
  let B : Finset (Imo2025P6.Point 2025) :=
    Finset.univ.image (fun r : Fin 2025 => (r, blackCol r))
  have hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ ∃ r : Fin 2025, (r, blackCol r) = p := by
    intro p
    simp [B]
  have hinj : Function.Injective (fun r : Fin 2025 => (r, blackCol r)) := by
    intro r s h
    simpa using congrArg Prod.fst h
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change (Finset.univ.image (fun r : Fin 2025 => (r, blackCol r))).card = 2025
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro p
    rw [hB p]
    constructor
    · rintro ⟨r, hr⟩
      rw [← hr]
      exact blackCol_val r
    · intro hp
      refine ⟨p.1, ?_⟩
      have h2 : blackCol p.1 = p.2 := by
        apply Fin.ext
        rw [blackCol_val]
        exact hp.symm
      exact Prod.ext rfl h2
  · intro p hp q hq hpq
    rw [hB] at hp hq
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    rw [← hr, ← hs] at hpq ⊢
    have hrs : r = s := Fin.ext (by simpa using hpq)
    rw [hrs]
  · intro p hp q hq hpq
    rw [hB] at hp hq
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    rw [← hr, ← hs] at hpq ⊢
    rw [blackCol_injective (Fin.ext hpq)]
