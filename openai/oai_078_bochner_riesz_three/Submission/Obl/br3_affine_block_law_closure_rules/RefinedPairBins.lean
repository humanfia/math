import Submission.Obl.br3_affine_block_law_closure_rules.PairCoordinates
import Submission.Obl.br3_affine_block_law_closure_rules.RefinedMiddle

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem refined_scalar_card {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    {ρ : ℝ} (hρ : 0 < ρ) (F : Ω → C) (v : Ω → ℝ)
    (hosc : ∀ a b, F a = F b → |v a - v b| ≤ 2 * ρ) (c : C) :
    (((univ.filter (fun a => F a = c)).image (fun a => (F a, ⌊v a / ρ⌋))).card : ℝ) ≤ 8 := by
  classical
  let S := univ.filter (fun a => F a = c)
  by_cases hS : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hS
    have heq : S.image (fun a => (F a, ⌊v a / ρ⌋)) =
        (S.image (fun a => ⌊v a / ρ⌋)).image (fun k => (c, k)) := by
      rw [image_image]
      apply image_congr
      intro a ha
      change (F a, ⌊v a / ρ⌋) = (c, ⌊v a / ρ⌋)
      rw [(mem_filter.mp ha).2]
    rw [heq]
    apply (show (((S.image (fun a => ⌊v a / ρ⌋)).image (fun k => (c, k))).card : ℝ) ≤
      (S.image (fun a => ⌊v a / ρ⌋)).card by exact_mod_cast card_image_le).trans
    have h := card_floor_image_le S v hρ (lo := v a₀ - 2 * ρ) (hi := v a₀ + 2 * ρ) (by
      intro a ha
      have hh := abs_le.mp (hosc a a₀ ((mem_filter.mp ha).2.trans (mem_filter.mp ha₀).2.symm))
      constructor <;> linarith) (by linarith)
    apply h.trans
    have he : (v a₀ + 2 * ρ - (v a₀ - 2 * ρ)) / ρ = 4 := by field_simp; ring
    rw [he]
    norm_num
  · have hz : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    change ((S.image _).card : ℝ) ≤ _
    rw [hz, image_empty, card_empty]
    norm_num

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

noncomputable def pairLabel (_P : PairDirectionData D ε) (b : D.PairIndex) (i : Fin 2) : Fin D.M :=
  if i = 0 then (D.pairAt b).1 else (D.pairAt b).2

noncomputable def refinedMiddle (b : D.PairIndex) (i : Fin 2) (a : Fin D.N) : (Fin 4 → ℤ) × ℤ :=
  (D.groupBins (P.pairLabel b i) a 1, ⌊P.normalCoord b a / ρ⌋)

theorem tangent_close_of_group (hρ : 0 < ρ) {k : Fin D.M} {a b : Fin D.N}
    (h : D.groupBins k a 1 = D.groupBins k b 1) :
    |P.tangentU k a - P.tangentU k b| ≤ ρ ∧ |P.tangentV k a - P.tangentV k b| ≤ ρ := by
  have h₁ := (GroupedBlockLaw.close_of_floor_eq hρ ((D.groupBins_eq_iff k a b 1).mp h 1 rfl)).le
  have h₂ := (GroupedBlockLaw.close_of_floor_eq hρ ((D.groupBins_eq_iff k a b 1).mp h 2 rfl)).le
  cases hV : P.vertical
  · simpa [tangentU, tangentV, frameX, frameY, hV] using And.intro h₁ h₂
  · simpa [tangentU, tangentV, frameX, frameY, hV] using And.intro h₂ h₁

theorem normal_oscillation (hρ : 0 < ρ) {b : D.PairIndex} (hb : 0 < P.pairMass b)
    (i : Fin 2) (a c : Fin D.N)
    (h : D.groupBins (P.pairLabel b i) a 1 = D.groupBins (P.pairLabel b i) c 1) :
    |P.normalCoord b a - P.normalCoord b c| ≤ 2 * ρ := by
  have hs := P.slope_bound (D.pairAt b).1 (D.pairAt b).2
  obtain ⟨hU, hV⟩ := P.tangent_close_of_group hρ h
  have heq : P.normalCoord b a - P.normalCoord b c =
      (P.tangentV (P.pairLabel b i) a - P.tangentV (P.pairLabel b i) c) -
      P.pairSlope b * (P.tangentU (P.pairLabel b i) a - P.tangentU (P.pairLabel b i) c) := by
    fin_cases i
    · norm_num [pairLabel, normalCoord]
      ring
    · rw [P.normal_invariant hρ hb a, P.normal_invariant hρ hb c]
      norm_num [pairLabel]
      ring
  rw [heq]
  have hp : |P.pairSlope b * (P.tangentU (P.pairLabel b i) a - P.tangentU (P.pairLabel b i) c)| ≤ ρ := by
    rw [abs_mul]
    exact (mul_le_mul hs hU (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (abs_sub _ _).trans (by linarith)

theorem refinedMiddle_card (hρ : 0 < ρ) {b : D.PairIndex} (hb : 0 < P.pairMass b)
    (i : Fin 2) (c : Fin 4 → ℤ) :
    (((univ.filter (fun a => D.groupBins (P.pairLabel b i) a 1 = c)).image
      (P.refinedMiddle b i)).card : ℝ) ≤ 8 :=
  refined_scalar_card hρ _ _ (P.normal_oscillation hρ hb i) c

theorem long_oscillation (hρ : 0 < ρ) {b : D.PairIndex} {a c : Fin D.N}
    (h : D.groupBins (D.pairAt b).2 a 1 = D.groupBins (D.pairAt b).2 c 1) :
    |P.longCoord b a - P.longCoord b c| ≤ 2 * ρ := by
  obtain ⟨hU, hV⟩ := P.tangent_close_of_group hρ h
  have hs := P.slope_bound (D.pairAt b).1 (D.pairAt b).2
  have heq : P.longCoord b a - P.longCoord b c =
      (P.tangentU (D.pairAt b).2 a - P.tangentU (D.pairAt b).2 c) +
      P.pairSlope b * (P.tangentV (D.pairAt b).2 a - P.tangentV (D.pairAt b).2 c) := by
    dsimp [longCoord]; ring
  rw [heq]
  have hp : |P.pairSlope b * (P.tangentV (D.pairAt b).2 a - P.tangentV (D.pairAt b).2 c)| ≤ ρ := by
    rw [abs_mul]
    exact (mul_le_mul hs hV (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (abs_add_le _ _).trans (by linarith)

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
