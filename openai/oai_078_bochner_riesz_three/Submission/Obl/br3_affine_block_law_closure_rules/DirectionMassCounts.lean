import Submission.Obl.br3_affine_block_law_closure_rules.ParameterDirections
import Submission.Obl.br3_affine_block_law_closure_rules.MassCounts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

theorem parameterPair_left_pos {a k : Fin D.M} (h : 0 < D.parameterPair a k) : 0 < D.ν a := by
  rw [← D.parameterPair_first a]
  exact h.trans_le (single_le_sum (fun k _ => D.parameterPair_nonneg a k) (mem_univ k))

theorem parameterPair_right_pos {a k : Fin D.M} (h : 0 < D.parameterPair a k) : 0 < D.ν k :=
  D.parameterPair_left_pos (by rwa [D.parameterPair_symm])

theorem direction_child_count (hρ : 0 < ρ) (b c : ℕ) (hbc : b ≤ c)
    (k : Fin D.M) (hk : 0 < D.ν k) (S : Finset (Fin D.M)) {f₀ f₁ η : ℝ}
    (hlo : ∀ a ∈ S, ρ ^ (f₁ + η) * D.ν k ≤ D.directionMass c k a)
    (hhi : ∀ a ∈ S, D.directionMass b k a ≤ ρ ^ (f₀ - η) * D.ν k) :
    ((S.image (D.directionCode c k)).card : ℝ) ≤
      ((S.image (D.directionCode b k)).card : ℝ) * ρ ^ (-(f₁ - f₀ + 2 * η)) := by
  have hnest : ∀ a a', D.directionCode c k a = D.directionCode c k a' →
      D.directionCode b k a = D.directionCode b k a' := by
    intro a a' h
    exact ProjectiveDirection.prefix_nested hbc _ _ h
  have h := nested_mass_count (D.parameterPair k) (D.parameterPair_nonneg k)
    (D.directionCode b k) (D.directionCode c k) hnest S
    (mul_pos (Real.rpow_pos_of_pos hρ _) hk)
    (mul_nonneg (Real.rpow_nonneg hρ.le _) hk.le) hlo hhi
  have heq : (ρ ^ (f₀ - η) * D.ν k) / (ρ ^ (f₁ + η) * D.ν k) =
      ρ ^ (-(f₁ - f₀ + 2 * η)) := by
    rw [mul_div_mul_right _ _ hk.ne', ← Real.rpow_sub hρ]
    congr 1
    ring
  rwa [heq] at h

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
