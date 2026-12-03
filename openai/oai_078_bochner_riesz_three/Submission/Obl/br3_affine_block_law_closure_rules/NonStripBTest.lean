import Submission.Obl.br3_affine_block_law_closure_rules.PairMiddleCore
import Submission.Obl.br3_affine_block_law_closure_rules.ProductSlice
import Submission.Obl.br3_affine_block_law_closure_rules.ProductPointCaps
import Submission.Obl.br3_affine_block_law_closure_rules.ThirdCover
import Submission.Obl.br3_affine_block_law_closure_rules.GraphFiniteTest

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace PairDirectionData

variable {x q z s σ ρ ε γ : ℝ} {J : ℕ} {D : TiedBlockLaw x q z s σ ρ ε}
    {P : PairDirectionData D ε}

/-- The final finite three-label test, with source dimension `x+z` and
the original free-Z image support. -/
theorem ScalarTrimData.long_z_test (T : ScalarTrimData P γ J)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ)
    {δ ξ : ℝ} (hδ : ρ ≤ δ) (herror : 4 * ρ ≤ δ)
    (hpairLoss : (32 * P.K * ρ ^ (-ε) * ρ ^ (-ε)) *
      (512 * P.K * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) ≤ δ ^ (-ξ))
    (hpointLoss : 16 * (512 * P.K * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) *
      ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-(ε * x)) ≤ δ ^ (-ξ))
    (hlabelLoss : 256 * ρ ^ (-(γ + s / J)) ≤ δ ^ (-ξ))
    (hcountLoss : ρ ^ (-ε) * ρ ^ (-z) ≤ δ ^ (-(z + ξ))) :
    FiniteTest δ ξ (x + z) s z := by
  classical
  obtain ⟨R⟩ := ScalarTrimData.fixed_pair P hρ T
  obtain ⟨f, hf, hf1, hfprod⟩ := R.middle_core hρ
  let p := fun a l => R.law a l * f a
  let m := fun a => ∑ l, p a l
  have hp (a : Fin D.N) (l : Fin D.M) : 0 ≤ p a l := mul_nonneg (R.nonneg a l) (hf a).1
  have hm (a : Fin D.N) : 0 ≤ m a := sum_nonneg (fun l _ => hp a l)
  have hrow (a : Fin D.N) : m a = (∑ l, R.law a l) * f a := by dsimp [m, p]; rw [sum_mul]
  have hp1 : ∑ a, ∑ l, p a l = 1 := by
    change ∑ a, m a = 1
    simp_rw [hrow]
    exact hf1
  let C := 512 * P.K * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)
  let K := 32 * P.K * ρ ^ (-ε) * ρ ^ (-ε)
  have hPK := P.K_pos
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hprod (i : Fin 2) : TripleBound m
      (fun a => D.groupBins (P.pairLabel R.b i) a 0) (P.refinedMiddle R.b i)
      (fun a => D.groupBins (P.pairLabel R.b i) a 2)
      (fiberIn (D.frameLaw (P.pairLabel R.b i)) univ (fun a => D.groupBins (P.pairLabel R.b i) a 0))
      (fiberIn m univ (P.refinedMiddle R.b i))
      (fiberIn (D.frameLaw (P.pairLabel R.b i)) univ (fun a => D.groupBins (P.pairLabel R.b i) a 2)) C := by
    rw [show m = (fun a => (∑ l, R.law a l) * f a) from funext hrow]
    exact hfprod i
  have hpair (a : Fin D.N) (l : Fin D.M) : p a l ≤ K * m a * R.ν l := by
    have hh := mul_le_mul_of_nonneg_right (R.pair a l) (hf a).1
    rw [hrow]
    convert hh using 1 <;> ring
  let μX := D.frameLaw (D.pairAt R.b).2
  let F := fun a => D.groupBins (D.pairAt R.b).2 a 0
  let G := P.refinedMiddle R.b 1
  let H := fun a => D.groupBins (D.pairAt R.b).2 a 2
  let N := fun a => ⌊P.normalCoord R.b a / ρ⌋
  have hprod₁ : TripleBound m F G H (fiberIn μX univ F) (fiberIn m univ G) (fiberIn μX univ H) C := by
    simpa [pairLabel] using hprod 1
  obtain ⟨a₀, ha₀, hM, π, hπ, hπ1, hπpair, hwitness⟩ := exists_product_slice p hp hp1
    μX μX (D.frameLaw_nonneg _) (D.frameLaw_nonneg _) (D.frameLaw_total _ R.label₁_pos)
    F G H N (fun a b h => congrArg Prod.snd h) R.ν R.ν_nonneg hK.le hC.le hpair hprod₁
  let μL := conditionalPopulation m N (N a₀)
  let μ := fun r : Fin D.N × Fin D.N => μL r.1 * μX r.2
  have hμL (a : Fin D.N) : 0 ≤ μL a := conditionalPopulation_nonneg m hm N (N a₀) a
  have hμL1 : ∑ a, μL a = 1 := conditionalPopulation_total m N (N a₀) hM
  have hμ (r : Fin D.N × Fin D.N) : 0 ≤ μ r := mul_nonneg (hμL r.1) (D.frameLaw_nonneg _ _)
  have hμ1 : ∑ r, μ r = 1 := by
    simp only [μ, Fintype.sum_prod_type, ← mul_sum]
    rw [D.frameLaw_total _ R.label₁_pos]
    simp only [mul_one]
    exact hμL1
  apply finiteTest_of_graph (hρ.trans_le hδ) (mul_pos hK hC) hpairLoss
    π hπ hπ1 μ R.ν hμ R.ν_nonneg hμ1 R.ν_total hπpair
    (fun r => P.longCoord R.b r.1 / 2) (fun r => D.o r.2 (D.pairAt R.b).2 3 / 2)
    (P.thirdSlope R.b) ?_ (fun l => (P.third_coeff_bounds R.b l).1) ?_ ?_
    ⌊ρ ^ (-ε) * ρ ^ (-z)⌋₊ ?_ ?_
  · intro r
    have hL := (P.long_normal_bound R.b r.1).2
    have hZ := D.abs_o_le_half r.2 (D.pairAt R.b).2 3
    rw [abs_div, abs_div]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> linarith
  · intro t₁ t₂ r hr hr1
    have hprod₀ := hprod 0
    have hprod₀' : TripleBound m (fun a => D.groupBins (D.pairAt R.b).1 a 0) (P.refinedMiddle R.b 0)
        (fun a => D.groupBins (D.pairAt R.b).1 a 2)
        (fiberIn (D.frameLaw (D.pairAt R.b).1) univ (fun a => D.groupBins (D.pairAt R.b).1 a 0))
        (fiberIn m univ (P.refinedMiddle R.b 0))
        (fiberIn (D.frameLaw (D.pairAt R.b).1) univ (fun a => D.groupBins (D.pairAt R.b).1 a 2)) C := by
      simpa [pairLabel] using hprod₀
    exact (P.product_point_cap hρ hx hx1 hz hz1 R.pair_pos R.label₀_pos R.label₁_pos
      m hm hC.le hprod₀' a₀ hM t₁ t₂ r (hδ.trans hr)).trans
      (mul_le_mul_of_nonneg_right hpointLoss (Real.rpow_nonneg ((hρ.le.trans hδ).trans hr) (x + z)))
  · intro t r hr hr1
    exact (R.third_slope_cap hρ (hρhalf.trans (by norm_num)) hs hs1 hγ t r (hδ.trans hr) hr1).trans
      (mul_le_mul_of_nonneg_right hlabelLoss (Real.rpow_nonneg ((hρ.le.trans hδ).trans hr) s))
  · exact (Nat.floor_le (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _))).trans hcountLoss
  · intro l
    have hwitness' (r : Fin D.N × Fin D.N) (l : Fin D.M) (hr : 0 < π r l) :
        ∃ a, 0 < D.π a l ∧
          D.groupBins (D.pairAt R.b).2 a 0 = D.groupBins (D.pairAt R.b).2 a₀ 0 ∧
          ⌊P.normalCoord R.b a / ρ⌋ = ⌊P.normalCoord R.b a₀ / ρ⌋ ∧
          P.refinedMiddle R.b 1 a = P.refinedMiddle R.b 1 r.1 ∧
          D.groupBins (D.pairAt R.b).2 a 2 = D.groupBins (D.pairAt R.b).2 r.2 2 := by
      obtain ⟨a, ha, hF, hN, hG, hH⟩ := hwitness r l hr
      have hraw : 0 < R.law a l := pos_of_mul_pos_left ha (hf a).1
      exact ⟨a, (R.support a l hraw).2.2, hF, hN, hG, hH⟩
    obtain ⟨S, hS, hcover⟩ := P.third_cover hρ (hρhalf.trans (by norm_num)) R.pair_pos a₀ π hwitness' l
    exact ⟨S, hS, fun r hr => by
      obtain ⟨c, hc, hrc⟩ := hcover r hr
      exact ⟨c, hc, hrc.trans herror⟩⟩

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
