import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.BernsteinAlgebra
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.BootstrapAlgebra

/-! Coercivity and absorption for the weighted first derivative estimate. -/

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

/-- The coercive inequality works for a noncommuting frame: only the symmetric
Hessian enters the retained negative term, and the residual is one gradient pairing. -/
theorem bernstein_coercive_nonsymmetric (x y h00 h01 h10 h11 v v0 p g : ℝ)
    (hv0 : 0 < v0) (hvlo : v0 ≤ v) (hvhi : v ≤ 1) (hp : 0 ≤ p)
    (hg : g = 2 * p *
      (x * (h00 * x + ((h01 + h10) / 2) * y + ((v - 2) / 2) * (x ^ 2 + y ^ 2) * x) +
        y * (((h01 + h10) / 2) * x + h11 * y + ((v - 2) / 2) * (x ^ 2 + y ^ 2) * y))) :
    p * (-2 * (h00 ^ 2 + h01 ^ 2 + h10 ^ 2 + h11 ^ 2) -
        4 * (x ^ 2 + y ^ 2) * (h00 + h11) + (4 - 4 * v) * (x ^ 2 + y ^ 2) ^ 2) ≤
      -p * (v0 ^ 2 / (4 * (12 + v0 ^ 2))) *
        (h00 ^ 2 + 2 * ((h01 + h10) / 2) ^ 2 + h11 ^ 2) -
      p * (v0 ^ 2 / 4) * (x ^ 2 + y ^ 2) ^ 2 + 4 * |g| := by
  have h := mul_le_mul_of_nonneg_left
    (bernstein_coercive_hessian x y h00 ((h01 + h10) / 2) h11 v v0 hv0 hvlo hvhi) hp
  have hsym : 0 ≤ p * (h01 - h10) ^ 2 := mul_nonneg hp (sq_nonneg _)
  have hgabs := congrArg abs hg
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hp] at hgabs
  nlinarith only [h, hsym, hgabs]

/-- All lower-degree gradient errors and the mixed Hessian error can be
absorbed into the two coercive negative terms. -/
theorem absorb_gradient_errors {C cH cq : ℝ} (hC : 0 ≤ C) (hH : 0 < cH) (hq : 0 < cq) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q H : ℝ, 0 ≤ q → 0 ≤ H →
      C * (1 + q + q * Real.sqrt q + Real.sqrt q * Real.sqrt H) ≤
        B + cH * H + cq * q ^ 2 := by
  let A := 3 * C + C ^ 2 / (4 * cH)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨B, hB, habs⟩ := absorb_cubic hA hq
  refine ⟨B, hB, ?_⟩
  intro q H hq0 hH0
  let x := Real.sqrt q
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = q := Real.sq_sqrt hq0
  have hy2 : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH0
  have hy := young_product C x (Real.sqrt H) hH
  rw [hy2, hx2] at hy
  have hlow := powers_le_one_add_cube hx
  have hqlo : q ≤ 1 + x ^ 3 := by simpa only [hx2] using hlow.2
  have hmC := mul_le_mul_of_nonneg_left hqlo hC
  have hmD := mul_le_mul_of_nonneg_left hqlo
    (show 0 ≤ C ^ 2 / (4 * cH) by positivity)
  have hc := habs x hx
  have hx3 : x ^ 3 = q * x := by rw [pow_succ, hx2]
  have hx4 : x ^ 4 = q ^ 2 := by nlinarith only [sq_nonneg (x ^ 2 - q), hx2]
  rw [hx4] at hc
  dsimp only [A] at hc
  change C * (1 + q + q * x + x * Real.sqrt H) ≤ B + cH * H + cq * q ^ 2
  rw [hx3] at hmC hmD hc
  nlinarith only [hy, hmC, hmD, hc, hC, mul_nonneg hC (mul_nonneg hq0 hx)]

/-- A rough lower-order error estimate suffices for quadratic damping of the
weighted gradient square, with the one explicit gradient-pairing drift. -/
theorem gradient_damping_from_rough_evolution {a₀ p₀ A P C v₀ : ℝ}
    (ha₀ : 0 < a₀) (hp₀ : 0 < p₀) (hA : 0 ≤ A) (hP : 0 < P)
    (hC : 0 ≤ C) (hv₀ : 0 < v₀) :
    ∃ B d D : ℝ, 0 ≤ B ∧ 0 < d ∧ 0 ≤ D ∧
      ∀ x y h00 h01 h10 h11 v a p g ev : ℝ,
        a₀ ≤ a → a ≤ A → p₀ ≤ p → p ≤ P → v₀ ≤ v → v ≤ 1 →
        let q := x ^ 2 + y ^ 2
        let H := h00 ^ 2 + 2 * ((h01 + h10) / 2) ^ 2 + h11 ^ 2
        g = 2 * p *
          (x * (h00 * x + ((h01 + h10) / 2) * y + ((v - 2) / 2) * q * x) +
            y * (((h01 + h10) / 2) * x + h11 * y + ((v - 2) / 2) * q * y)) →
        ev ≤ a * p * (-2 * (h00 ^ 2 + h01 ^ 2 + h10 ^ 2 + h11 ^ 2) -
            4 * q * (h00 + h11) + (4 - 4 * v) * q ^ 2) +
          C * (1 + q + q * Real.sqrt q + Real.sqrt q * Real.sqrt H) + 4 * a * |g| →
        ev ≤ B - d * (p * q) ^ 2 + D * |g| := by
  let θ := v₀ ^ 2 / (4 * (12 + v₀ ^ 2))
  let cH := a₀ * p₀ * θ
  let cq := a₀ * p₀ * (v₀ ^ 2 / 4)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hcH : 0 < cH := by dsimp [cH]; positivity
  have hcq : 0 < cq := by dsimp [cq]; positivity
  obtain ⟨B, hB, herr⟩ := absorb_gradient_errors hC hcH (half_pos hcq)
  let d := cq / (2 * P ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdP : d * P ^ 2 = cq / 2 := by dsimp [d]; field_simp
  refine ⟨B, d, 8 * A, hB, hd, by positivity, ?_⟩
  intro x y h00 h01 h10 h11 v a p g ev ha haA hp hpP hv hv1 q H hg hevol
  have ha0 : 0 ≤ a := ha₀.le.trans ha
  have hp0 : 0 ≤ p := hp₀.le.trans hp
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hm := mul_le_mul_of_nonneg_left
    (bernstein_coercive_nonsymmetric x y h00 h01 h10 h11 v v₀ p g hv₀ hv hv1 hp0 hg) ha0
  have hap : a₀ * p₀ ≤ a * p := mul_le_mul ha hp hp₀.le ha0
  have hHmul := mul_le_mul_of_nonneg_right hap (show 0 ≤ θ * H by positivity)
  have hqmul := mul_le_mul_of_nonneg_right hap
    (show 0 ≤ (v₀ ^ 2 / 4) * q ^ 2 by positivity)
  have hgup := mul_le_mul_of_nonneg_right haA (show 0 ≤ 8 * |g| by positivity)
  have he := herr q H hq0 hH0
  have hp2 : p ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hp0 hpP 2
  have hr2 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ d * q ^ 2 by positivity)
  have hids : d * P ^ 2 * q ^ 2 = cq / 2 * q ^ 2 := congrArg (fun x : ℝ => x * q ^ 2) hdP
  change a * (p * (-2 * (h00 ^ 2 + h01 ^ 2 + h10 ^ 2 + h11 ^ 2) -
      4 * q * (h00 + h11) + (4 - 4 * v) * q ^ 2)) ≤
    a * (-p * θ * H - p * (v₀ ^ 2 / 4) * q ^ 2 + 4 * |g|) at hm
  dsimp only [cH, cq] at he hids
  nlinarith only [hevol, hm, hHmul, hqmul, hgup, he, hr2, hids]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
