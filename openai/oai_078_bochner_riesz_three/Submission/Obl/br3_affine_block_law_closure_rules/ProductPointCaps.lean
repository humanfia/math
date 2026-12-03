import Submission.Obl.br3_affine_block_law_closure_rules.LongConditional
import Submission.Obl.br3_affine_block_law_closure_rules.ConditionalFiber

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

theorem conditional_long_half_cap (hρ : 0 < ρ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {b : D.PairIndex} (hb : 0 < P.pairMass b) (hk : 0 < D.ν (D.pairAt b).1)
    (m : Fin D.N → ℝ) (hm : ∀ a, 0 ≤ m a) {C : ℝ} (hC : 0 ≤ C)
    (hprod : TripleBound m (fun a => D.groupBins (D.pairAt b).1 a 0) (P.refinedMiddle b 0)
      (fun a => D.groupBins (D.pairAt b).1 a 2)
      (fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 0))
      (fiberIn m univ (P.refinedMiddle b 0))
      (fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 2)) C)
    (a₀ : Fin D.N) (hM : 0 < fiberIn m univ (fun a => ⌊P.normalCoord b a / ρ⌋) ⌊P.normalCoord b a₀ / ρ⌋)
    (t R : ℝ) (hR : ρ ≤ R) :
    ∑ a ∈ univ.filter (fun a => |P.longCoord b a / 2 - t| ≤ R),
      conditionalPopulation m (fun a => ⌊P.normalCoord b a / ρ⌋) ⌊P.normalCoord b a₀ / ρ⌋ a ≤
        (4 * C * ρ ^ (-κ) * ρ ^ (-(ε * x))) * (2 * R) ^ x := by
  classical
  have hset : univ.filter (fun a => |P.longCoord b a / 2 - t| ≤ R) =
      univ.filter (fun a => |P.longCoord b a - 2 * t| ≤ 2 * R) := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    rw [show P.longCoord b a / 2 - t = (P.longCoord b a - 2 * t) / 2 by ring, abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    congr 1 <;> ring
  rw [hset, conditionalPopulation_sum, fiber_filter_eq_event]
  apply (div_le_iff₀ hM).mpr
  have hh := P.long_conditional_cap hρ hx hx1 hb hk m hm hC hprod
    ⌊P.normalCoord b a₀ / ρ⌋ (2 * t) (2 * R) (by linarith [hρ.trans_le hR])
  simpa only [mem_filter, mem_univ, true_and, mul_assoc] using hh

theorem product_point_cap (hρ : 0 < ρ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {b : D.PairIndex} (hb : 0 < P.pairMass b)
    (hk₀ : 0 < D.ν (D.pairAt b).1) (hk₁ : 0 < D.ν (D.pairAt b).2)
    (m : Fin D.N → ℝ) (hm : ∀ a, 0 ≤ m a) {C : ℝ} (hC : 0 ≤ C)
    (hprod : TripleBound m (fun a => D.groupBins (D.pairAt b).1 a 0) (P.refinedMiddle b 0)
      (fun a => D.groupBins (D.pairAt b).1 a 2)
      (fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 0))
      (fiberIn m univ (P.refinedMiddle b 0))
      (fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 2)) C)
    (a₀ : Fin D.N) (hM : 0 < fiberIn m univ (fun a => ⌊P.normalCoord b a / ρ⌋) ⌊P.normalCoord b a₀ / ρ⌋)
    (t₁ t₂ R : ℝ) (hR : ρ ≤ R) :
    ∑ r ∈ univ.filter (fun r : Fin D.N × Fin D.N => |P.longCoord b r.1 / 2 - t₁| ≤ R ∧
      |D.o r.2 (D.pairAt b).2 3 / 2 - t₂| ≤ R),
      conditionalPopulation m (fun a => ⌊P.normalCoord b a / ρ⌋) ⌊P.normalCoord b a₀ / ρ⌋ r.1 *
        D.frameLaw (D.pairAt b).2 r.2 ≤
      (16 * C * ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-(ε * x))) * R ^ (x + z) := by
  classical
  let μL := conditionalPopulation m (fun a => ⌊P.normalCoord b a / ρ⌋) ⌊P.normalCoord b a₀ / ρ⌋
  let S₀ := univ.filter (fun a => |P.longCoord b a / 2 - t₁| ≤ R)
  let S₁ := univ.filter (fun a => |D.o a (D.pairAt b).2 3 / 2 - t₂| ≤ R)
  have hset : univ.filter (fun r : Fin D.N × Fin D.N => |P.longCoord b r.1 / 2 - t₁| ≤ R ∧
      |D.o r.2 (D.pairAt b).2 3 / 2 - t₂| ≤ R) = S₀ ×ˢ S₁ := by ext r; simp [S₀, S₁]
  rw [hset, sum_product]
  simp only [← mul_sum, ← sum_mul]
  have hL := P.conditional_long_half_cap hρ hx hx1 hb hk₀ m hm hC hprod a₀ hM t₁ R hR
  have hZ : ∑ a ∈ S₁, D.frameLaw (D.pairAt b).2 a ≤ ρ ^ (-κ) * (2 * R) ^ z := by
    have hset : S₁ = univ.filter (fun a => |D.o a (D.pairAt b).2 3 - 2 * t₂| ≤ 2 * R) := by
      ext a
      simp only [S₁, mem_filter, mem_univ, true_and]
      rw [show D.o a (D.pairAt b).2 3 / 2 - t₂ = (D.o a (D.pairAt b).2 3 - 2 * t₂) / 2 by ring, abs_div]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      congr 1 <;> ring
    rw [hset]
    exact D.frame_z_cap _ hk₁ (2 * t₂) (2 * R) (by linarith [hρ.trans_le hR])
  have hR0 := hρ.trans_le hR
  have hh := mul_le_mul hL hZ (sum_nonneg (fun a _ => D.frameLaw_nonneg _ a))
    (by positivity : 0 ≤ (4 * C * ρ ^ (-κ) * ρ ^ (-(ε * x))) * (2 * R) ^ x)
  apply hh.trans
  rw [show (4 * C * ρ ^ (-κ) * ρ ^ (-(ε * x))) * (2 * R) ^ x * (ρ ^ (-κ) * (2 * R) ^ z) =
      (4 * C * ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-(ε * x))) * ((2 * R) ^ x * (2 * R) ^ z) by ring,
      ← Real.rpow_add (by positivity : 0 < 2 * R),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le]
  have htwo : (2 : ℝ) ^ (x + z) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show x + z ≤ 2 by linarith)
    norm_num at hh ⊢
    exact hh
  have hmul := mul_le_mul_of_nonneg_left htwo
    (by positivity : 0 ≤ (4 * C * ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-(ε * x))) * R ^ (x + z))
  convert hmul using 1 <;> ring

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
