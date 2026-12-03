import Submission.Obl.br3_affine_block_law_closure_rules.LocalPairGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.DirectionMassCounts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace LocalPairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ} {b : ℕ}
    (L : LocalPairChart D q b sep)

/-- The fine image count uses the increment of the original full-pin
profile, with only the coarse geometric count charged separately. -/
theorem fine_count (hρ : 0 < ρ) (hq : ∀ a k, 0 ≤ q a k)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k)
    (hsep : 0 < sep) (hsep1 : sep ≤ 1) (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep)
    (c : ℕ) (hbc : b ≤ c) (p : Fin D.M → Fin D.M → ℝ)
    (hsupp : ∀ a k, 0 < p a k → 0 < L.law a k) {f₀ f₁ η : ℝ}
    (hbin₀ : ∀ a k, 0 < q a k → D.directionMass b k a ≤ ρ ^ (f₀ - η) * D.ν k)
    (hbin₁ : ∀ a k, 0 < q a k → ρ ^ (f₁ + η) * D.ν k ≤ D.directionMass c k a)
    (k : Fin D.M) :
    (((univ.filter (fun a => 0 < p a k)).image (D.directionCode c k)).card : ℝ) ≤
      (32 / sep + 4) * ρ ^ (-(f₁ - f₀ + 2 * η)) := by
  classical
  let S := univ.filter (fun a => 0 < p a k)
  have hS (a : Fin D.M) (ha : a ∈ S) : 0 < L.law a k :=
    hsupp a k (mem_filter.mp ha).2
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hq₀ := (L.law_support hq (hS a₀ ha₀)).2.2
    have hp₀ : 0 < D.parameterPair a₀ k :=
      pos_of_mul_pos_right (hq₀.trans_le (hdom a₀ k)) hC
    have hk := D.parameterPair_right_pos hp₀
    have hcount := D.direction_child_count hρ b c hbc k hk S
      (fun a ha => hbin₁ a k (L.law_support hq (hS a ha)).2.2)
      (fun a ha => hbin₀ a k (L.law_support hq (hS a ha)).2.2)
    exact hcount.trans (mul_le_mul_of_nonneg_right
      (L.coarse_count hq hsep hsep1 hsmall k S hS) (Real.rpow_nonneg hρ.le _))
  · have hz : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    change ((S.image _).card : ℝ) ≤ _
    simp only [hz, image_empty, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hρ.le _)

end LocalPairChart

end Submission.Obl.br3_affine_block_law_closure_rules
