import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.HessianRemainder

/-! Coercive evolution of the Hessian square. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

theorem powers_le_one_add_cube {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 1 + x ^ 3 ∧ x ^ 2 ≤ 1 + x ^ 3 := by
  by_cases h1 : x ≤ 1
  · have h2 : x ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ x ^ 3 := by positivity
    constructor <;> linarith
  · have h1' : 1 ≤ x := le_of_not_ge h1
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1' (sq_nonneg x)
    have h4 := mul_le_mul_of_nonneg_left h2 hx
    constructor <;> nlinarith

theorem hessian_product_absorption {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y q r : ℝ,
      0 ≤ x → 0 ≤ q → 0 ≤ r → x ^ 2 ≤ 4 * q → y ^ 2 ≤ 8 * r →
      8 * C * x * (1 + x ^ 2 + y) ≤ B * (1 + q * Real.sqrt q) + c * r := by
  let A := 8 * C
  let ε := c / 8
  let K := A + A ^ 2 / (4 * ε)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hAK : A ≤ K := by
    have h : 0 ≤ A ^ 2 / (4 * ε) := by positivity
    dsimp [K]
    linarith
  refine ⟨16 * K, by positivity, ?_⟩
  intro x y q r hx hq hr hxq hyr
  let v := Real.sqrt q
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = q := Real.sq_sqrt hq
  have hxv : x ≤ 2 * v := by nlinarith
  have hxv2 : x ^ 2 ≤ 4 * v ^ 2 := by nlinarith
  have hxv3 : x ^ 3 ≤ 8 * v ^ 3 := by
    have h := pow_le_pow_left₀ hx hxv 3
    nlinarith
  have hy : ε * y ^ 2 ≤ c * r := by
    have h := mul_le_mul_of_nonneg_left hyr hε.le
    dsimp [ε] at h ⊢
    nlinarith
  have hxy := young_product A x y hε
  have hpoly : A * x * (1 + x ^ 2 + y) ≤
      K * (x + x ^ 2 + x ^ 3) + ε * y ^ 2 := by
    have hxA := mul_le_mul_of_nonneg_right hAK hx
    have hx3A := mul_le_mul_of_nonneg_right hAK (show 0 ≤ x ^ 3 by positivity)
    dsimp [K] at *
    nlinarith [mul_nonneg hA (sq_nonneg x)]
  have hvlow := powers_le_one_add_cube hv
  have hbound : x + x ^ 2 + x ^ 3 ≤ 16 * (1 + v ^ 3) := by nlinarith
  have hb := mul_le_mul_of_nonneg_left hbound hK
  have hfinal : v ^ 3 = q * Real.sqrt q := by dsimp [v] at *; nlinarith
  rw [hfinal] at hb
  dsimp [A] at hpoly
  nlinarith

/-- The Hessian-square evolution has a cubic source term but retains uniform
negative control of the third derivatives. -/
theorem hessian_jet_damping {L B μ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hμ : 0 < μ) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Set ℝ) (Ω : Set R2), IsOpen J → IsOpen Ω →
      ∀ a b K, CoefOK Ω a b K → ∀ u : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω) →
      ∀ t ∈ J, (∀ y ∈ Ω, deriv (fun s => u s y) t = Ff k a b K (u t) y) →
      ∀ z ∈ Ω, CoefBd a b K z 2 B → (∀ j ≤ 1, nD j (u t) z ≤ L) →
      (∀ v : Fin 2 → ℝ, μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) →
      deriv (fun s => hs2 2 (u s) z) t -
          Real.exp (-2 * u t z) * principalL a (hs2 2 (u t)) z ≤
        C * (1 + hs2 2 (u t) z * Real.sqrt (hs2 2 (u t) z)) -
          Real.exp (-2 * L) * μ * hs2 3 (u t) z := by
  obtain ⟨R, hR, hr⟩ := second_remainder_bound hL hB k
  obtain ⟨C, hC, hc⟩ := hessian_product_absorption hR (mul_pos (Real.exp_pos (-2 * L)) hμ)
  refine ⟨C, hC, ?_⟩
  intro J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd hlow hell
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hexp : Real.exp (-2 * L) ≤ Real.exp (-2 * u t z) := by
    apply Real.exp_le_exp.mpr
    have h := hlow 0 (by omega)
    rw [nD_zero] at h
    linarith [le_abs_self (u t z)]
  have hRem (wd : Fin 2 → Fin 2) :
      |dw wd (fun y => deriv (fun s => u s y) t) z -
        Real.exp (-2 * u t z) * principalL a (dw wd (u t)) z| ≤
          R * (1 + nD 2 (u t) z ^ 2 + nD 3 (u t) z) := by
    have he : (fun y => deriv (fun s => u s y) t) =ᶠ[𝓝 z] Ff k a b K (u t) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using hflow y hy
    have hed : dw wd (fun y => deriv (fun s => u s y) t) z = dw wd (Ff k a b K (u t)) z := by
      unfold dw
      rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [hed]
    exact hr Ω hΩ a b K hcoef (u t) hs z hz hbd hlow wd
  have hsum : 2 * (∑ wd : Fin 2 → Fin 2, dw wd (u t) z *
      (dw wd (fun y => deriv (fun s => u s y) t) z -
        Real.exp (-2 * u t z) * principalL a (dw wd (u t)) z)) ≤
      8 * R * nD 2 (u t) z * (1 + nD 2 (u t) z ^ 2 + nD 3 (u t) z) := by
    calc
      _ ≤ 2 * ∑ _wd : Fin 2 → Fin 2,
          nD 2 (u t) z * (R * (1 + nD 2 (u t) z ^ 2 + nD 3 (u t) z)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro wd _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (abs_dw_le_nD wd _ _) (hRem wd) (abs_nonneg _) (nD_nonneg _ _ _))
      _ = _ := by simp; ring
  have hnq : nD 2 (u t) z ^ 2 ≤ 4 * hs2 2 (u t) z := by
    convert! norm_sq_le_hs2 2 (u t) z using 1 <;> norm_num
  have hnr : nD 3 (u t) z ^ 2 ≤ 8 * hs2 3 (u t) z := by
    convert! norm_sq_le_hs2 3 (u t) z using 1 <;> norm_num
  have hprod := hc (nD 2 (u t) z) (nD 3 (u t) z)
    (hs2 2 (u t) z) (hs2 3 (u t) z)
    (nD_nonneg _ _ _) (hs2_nonneg _ _ _) (hs2_nonneg _ _ _) hnq hnr
  have hg := principalG_hs2_lower hΩ hs hz 2 a hell
  have hdiff := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 2 * Real.exp (-2 * u t z) by positivity)
  have hlow := mul_le_mul_of_nonneg_right hexp
    (mul_nonneg hμ.le (hs2_nonneg 3 (u t) z))
  rw [hs2_evolution hJ hΩ hu ht hz 2 a (Real.exp (-2 * u t z))]
  nlinarith

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
