import Submission.Obl.br3_affine_block_law_closure_rules.PairCoordinates
import Submission.Obl.br3_affine_block_law_closure_rules.FixedPair

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem affine_scalar_cap {Ω : Type*} [Fintype Ω] {ρ s C A v₀ : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (hA : 1 ≤ A) (hA2 : A ≤ 2)
    (ν v : Ω → ℝ) (hν : ∀ a, 0 ≤ ν a) (hν1 : ∑ a, ν a = 1)
    (hcap : ∀ t R, ρ ≤ R → R ≤ 1 →
      ∑ a ∈ univ.filter (fun a => |v a - t| ≤ R), ν a ≤ C * R ^ s)
    (t R : ℝ) (hR : ρ ≤ R) (hR1 : R ≤ 1) :
    ∑ a ∈ univ.filter (fun a => |-(v a - v₀) / A - t| ≤ R), ν a ≤ (2 * C) * R ^ s := by
  classical
  have hR0 := hρ.trans_le hR
  have hA0 : 0 < A := by linarith
  by_cases hsmall : 2 * R ≤ 1
  · have hsub : univ.filter (fun a => |-(v a - v₀) / A - t| ≤ R) ⊆
        univ.filter (fun a => |v a - (v₀ - A * t)| ≤ 2 * R) := by
      intro a ha
      have hh := (mem_filter.mp ha).2
      have he : v a - (v₀ - A * t) = -A * (-(v a - v₀) / A - t) := by field_simp; ring
      apply mem_filter.mpr ⟨mem_univ a, ?_⟩
      rw [he, abs_mul, abs_neg, abs_of_pos hA0]
      exact mul_le_mul hA2 hh (abs_nonneg _) (by norm_num)
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hν a)).trans
    apply (hcap (v₀ - A * t) (2 * R) (by linarith) hsmall).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le]
    have htwo : (2 : ℝ) ^ s ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
    have hh := mul_le_mul_of_nonneg_left htwo (by linarith : 0 ≤ C)
    nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hR0.le s)]
  · have hm : (∑ a ∈ univ.filter (fun a => |-(v a - v₀) / A - t| ≤ R), ν a) ≤ 1 := by
      rw [← hν1]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hν a)
    have hpow : R ≤ R ^ s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hR0 hR1 hs1
    have hn := Real.rpow_nonneg hR0.le s
    have hh := mul_le_mul_of_nonneg_right hC hn
    nlinarith

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

theorem pair_denom_bound (b : D.PairIndex) : 1 ≤ 1 + P.pairSlope b ^ 2 ∧ 1 + P.pairSlope b ^ 2 ≤ 2 := by
  have hs : |P.pairSlope b| ≤ 1 := P.slope_bound _ _
  exact ⟨by nlinarith [sq_nonneg (P.pairSlope b)], by nlinarith [(sq_le_one_iff_abs_le_one _).mpr hs]⟩

noncomputable def thirdNormalCoeff (b : D.PairIndex) (l : Fin D.M) : ℝ :=
  (frameX P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2) -
    P.pairSlope b * frameY P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2)) /
      (1 + P.pairSlope b ^ 2)

noncomputable def thirdCrossCoeff (_P : PairDirectionData D ε) (b : D.PairIndex) (l : Fin D.M) : ℝ :=
  (D.g l - D.g (D.pairAt b).2) * (D.e l - D.e (D.pairAt b).2)

theorem third_coeff_bounds (b : D.PairIndex) (l : Fin D.M) :
    |P.thirdSlope b l| ≤ 1 ∧ |P.thirdNormalCoeff b l| ≤ 1 ∧ |P.thirdCrossCoeff b l| ≤ 1 := by
  have hs : |P.pairSlope b| ≤ 1 := P.slope_bound _ _
  have hg : |D.g l - D.g (D.pairAt b).2| ≤ 1 / 2 := by
    exact (abs_sub _ _).trans (by linarith [(D.parameter_bound l).1, (D.parameter_bound (D.pairAt b).2).1])
  have he : |D.e l - D.e (D.pairAt b).2| ≤ 1 / 2 := by
    exact (abs_sub _ _).trans (by linarith [(D.parameter_bound l).2, (D.parameter_bound (D.pairAt b).2).2])
  have hU : |frameX P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2)| ≤ 1 / 2 := by
    cases hV : P.vertical
    · simpa [frameX, hV] using hg
    · simpa [frameX, hV] using he
  have hV : |frameY P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2)| ≤ 1 / 2 := by
    cases hV : P.vertical <;> first | simpa [frameY, hV] using he | simpa [frameY, hV] using hg
  have hden : 0 < 1 + P.pairSlope b ^ 2 := by nlinarith [sq_nonneg (P.pairSlope b)]
  have hscalar : P.thirdScalar l b - P.thirdScalar (D.pairAt b).2 b =
      frameY P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2) +
      P.pairSlope b * frameX P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2) := by
    cases hV : P.vertical <;> simp [thirdScalar, frameX, frameY, hV] <;> ring
  have hprodU : |P.pairSlope b * frameX P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2)| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hs hU (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hprodV : |P.pairSlope b * frameY P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2)| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hs hV (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨?_, ?_, ?_⟩
  · rw [thirdSlope, abs_div, abs_neg, abs_of_pos hden, div_le_one hden, hscalar]
    exact (abs_add_le _ _).trans (by nlinarith [sq_nonneg (P.pairSlope b)])
  · rw [thirdNormalCoeff, abs_div, abs_of_pos hden, div_le_one hden]
    exact (abs_sub _ _).trans (by nlinarith [sq_nonneg (P.pairSlope b)])
  · rw [thirdCrossCoeff, abs_mul]
    nlinarith [abs_nonneg (D.g l - D.g (D.pairAt b).2), abs_nonneg (D.e l - D.e (D.pairAt b).2)]

end PairDirectionData

namespace PairDirectionData

theorem FixedPairData.third_slope_cap {x q z s σ ρ ε γ : ℝ} {J : ℕ}
    {D : TiedBlockLaw x q z s σ ρ ε} {P : PairDirectionData D ε}
    (R : FixedPairData P γ J) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ)
    (t r : ℝ) (hr : ρ ≤ r) (hr1 : r ≤ 1) :
    ∑ l ∈ univ.filter (fun l => |P.thirdSlope R.b l - t| ≤ r), R.ν l ≤
      (256 * ρ ^ (-(γ + s / J))) * r ^ s := by
  have hβ : 0 ≤ γ + s / J := by positivity
  have hpow : 1 ≤ ρ ^ (-(γ + s / J)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hC : 1 ≤ 128 * ρ ^ (-(γ + s / J)) := by linarith
  have hd := P.pair_denom_bound R.b
  have hh := affine_scalar_cap (v₀ := P.thirdScalar (D.pairAt R.b).2 R.b) hρ hs hs1 hC hd.1 hd.2 R.ν
    (fun l => P.thirdScalar l R.b) R.ν_nonneg R.ν_total R.scalar_cap t r hr hr1
  convert hh using 1 <;> first | rfl | ring

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
