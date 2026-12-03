import Submission.Obl.br3_affine_block_law_closure_rules.ThirdSlope
import Submission.Obl.br3_affine_block_law_closure_rules.RefinedPairBins

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem third_projection_error {ρ a c d Z Zr L Lr N N₀ X X₀ Z' T : ℝ}
    (hρ : 0 ≤ ρ) (ha : |a| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (hZ : |Zr - Z| ≤ ρ) (hL : |Lr - L| ≤ 2 * ρ) (hN : |N - N₀| ≤ ρ)
    (hX : |X - X₀| ≤ ρ) (hT : |Z' - T| ≤ ρ)
    (heq : Z - a * L = Z' - c * N - d * X) :
    |Zr / 2 - a * (Lr / 2) - (T - c * N₀ - d * X₀) / 2| ≤ 4 * ρ := by
  have he : Zr / 2 - a * (Lr / 2) - (T - c * N₀ - d * X₀) / 2 =
      ((Zr - Z) - a * (Lr - L) + (Z' - T) - c * (N - N₀) - d * (X - X₀)) / 2 := by
    linear_combination (1 / 2 : ℝ) * heq
  have hbL : |a * (Lr - L)| ≤ 2 * ρ := by
    rw [abs_mul]; exact (mul_le_mul ha hL (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbN : |c * (N - N₀)| ≤ ρ := by
    rw [abs_mul]; exact (mul_le_mul hc hN (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbX : |d * (X - X₀)| ≤ ρ := by
    rw [abs_mul]; exact (mul_le_mul hd hX (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht₁ := abs_sub (Zr - Z) (a * (Lr - L))
  have ht₂ := abs_add_le ((Zr - Z) - a * (Lr - L)) (Z' - T)
  have ht₃ := abs_sub ((Zr - Z) - a * (Lr - L) + (Z' - T)) (c * (N - N₀))
  have ht₄ := abs_sub ((Zr - Z) - a * (Lr - L) + (Z' - T) - c * (N - N₀)) (d * (X - X₀))
  rw [he, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [hZ, hT, hbL, hbN, hbX, ht₁, ht₂, ht₃, ht₄, hρ]

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

theorem third_cover (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {b : D.PairIndex} (hb : 0 < P.pairMass b)
    (a₀ : Fin D.N) (p : (Fin D.N × Fin D.N) → Fin D.M → ℝ)
    (hwitness : ∀ r l, 0 < p r l → ∃ a, 0 < D.π a l ∧
      D.groupBins (D.pairAt b).2 a 0 = D.groupBins (D.pairAt b).2 a₀ 0 ∧
      ⌊P.normalCoord b a / ρ⌋ = ⌊P.normalCoord b a₀ / ρ⌋ ∧
      P.refinedMiddle b 1 a = P.refinedMiddle b 1 r.1 ∧
      D.groupBins (D.pairAt b).2 a 2 = D.groupBins (D.pairAt b).2 r.2 2)
    (l : Fin D.M) :
    ∃ S : Finset ℝ, S.card ≤ ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ ∧
      ∀ r, 0 < p r l → ∃ c ∈ S,
        |D.o r.2 (D.pairAt b).2 3 / 2 - P.thirdSlope b l * (P.longCoord b r.1 / 2) - c| ≤ 4 * ρ := by
  classical
  by_cases hl : 0 < D.ν l
  · let B := (univ.filter (fun a => 0 < D.π a l)).image (fun a => ⌊D.o a l 3 / ρ⌋)
    let f := fun t : ℤ => (ρ * (t : ℝ) - P.thirdNormalCoeff b l * P.normalCoord b a₀ -
      P.thirdCrossCoeff b l * D.o a₀ (D.pairAt b).2 0) / 2
    refine ⟨B.image f, card_image_le.trans (Nat.le_floor (D.z_support l hl ρ le_rfl hρ1)), ?_⟩
    intro r hr
    obtain ⟨a, hal, hXbin, hNbin, hUbin, hZbin⟩ := hwitness r l hr
    have hUbin' : D.groupBins (D.pairAt b).2 a 1 = D.groupBins (D.pairAt b).2 r.1 1 := by
      simpa [refinedMiddle, pairLabel] using congrArg Prod.fst hUbin
    have hL : |P.longCoord b r.1 - P.longCoord b a| ≤ 2 * ρ := by
      simpa only [abs_sub_comm] using P.long_oscillation hρ hUbin'
    have hZ : |D.o r.2 (D.pairAt b).2 3 - D.o a (D.pairAt b).2 3| ≤ ρ := by
      simpa only [abs_sub_comm] using (GroupedBlockLaw.close_of_floor_eq hρ
        ((D.groupBins_eq_iff _ a r.2 2).mp hZbin 3 rfl)).le
    have hX := (GroupedBlockLaw.close_of_floor_eq hρ
      ((D.groupBins_eq_iff _ a a₀ 0).mp hXbin 0 rfl)).le
    have hN := (GroupedBlockLaw.close_of_floor_eq hρ hNbin).le
    have hT : |D.o a l 3 - ρ * (⌊D.o a l 3 / ρ⌋ : ℝ)| ≤ ρ := by
      simpa only [TiedBlockLaw.gridCoord, abs_sub_comm] using D.gridCoord_close hρ l 3 a
    obtain ⟨hs, hn, hx⟩ := P.third_coeff_bounds b l
    refine ⟨f ⌊D.o a l 3 / ρ⌋,
      mem_image_of_mem f (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, hal⟩)), ?_⟩
    exact third_projection_error hρ.le hs hn hx hZ hL hN hX hT (P.third_shear hρ hb a l)
  · refine ⟨∅, by simp, ?_⟩
    intro r hr
    obtain ⟨a, hal, _⟩ := hwitness r l hr
    exact (hl (D.label_pos hal)).elim

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
