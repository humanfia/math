import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Lib.K4ChartLifting.Normalize

/-!
# Shear invariance and a regular ball of the hidden quadratic branch

The 4D shear `w = w̃ + ℓ(z)`, with `ℓ` affine, maps lines to lines and quadratic tests to
quadratic tests. It replaces the hidden equation `a w² + b w + g = 0` by
`a w̃² + shearB w̃ + shearG = 0`.

* `clearedRow_shear`: the cleared rows are shear invariant, for affine `b` and `ℓ`.
* `branch_shear`: the branch moves by `-ℓ`.
* `tangentShear`: the shear by the tangent plane of the branch at a regular event `(zc, ξc)`.
  After it, the hidden-linear coefficient is affine with gradient `D disc(zc)/(2 uc)`, and the
  constant coefficient has a critical point at `zc`.
* `regular_ball`: near `zc`, the sheared branch has a discriminant floor, a non-small
  denominator, and is bounded by the sheared constant coefficient. Only a Lipschitz bound of
  the discriminant enters, never a bound for `b` or `g` themselves.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-! ### Directional derivative calculus -/

theorem Dd_add (d : Fin 3 → ℝ) (P Q : MvPolynomial (Fin 3) ℝ) :
    Dd d (P + Q) = Dd d P + Dd d Q := by
  simp only [polynomialDirectionalDerivative, map_add, mul_add, Finset.sum_add_distrib]

theorem Dd_sub (d : Fin 3 → ℝ) (P Q : MvPolynomial (Fin 3) ℝ) :
    Dd d (P - Q) = Dd d P - Dd d Q := by
  simp only [polynomialDirectionalDerivative, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem Dd_C (d : Fin 3 → ℝ) (c : ℝ) : Dd d (C c : MvPolynomial (Fin 3) ℝ) = 0 := by
  simp [polynomialDirectionalDerivative]

theorem Dd_mul (d : Fin 3 → ℝ) (P Q : MvPolynomial (Fin 3) ℝ) :
    Dd d (P * Q) = Dd d P * Q + P * Dd d Q := by
  unfold polynomialDirectionalDerivative
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul]
  ring

/-! ### Shear invariance -/

/-- **The cleared rows are shear invariant.** -/
theorem clearedRow_shear (a : ℝ) (b g ℓ : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (hℓ : ℓ.totalDegree ≤ 1) (d : Fin 3 → ℝ) :
    clearedRow a (shearB a b ℓ) (shearG a b g ℓ) d = clearedRow a b g d := by
  have hbb : Dd d (Dd d b) = 0 := dirDeriv_dirDeriv_affine b hb d
  have hℓℓ : Dd d (Dd d ℓ) = 0 := dirDeriv_dirDeriv_affine ℓ hℓ d
  have h2a : (C (2 * a) : MvPolynomial (Fin 3) ℝ) = 2 * C a := by rw [C_mul, map_ofNat C]
  simp only [clearedRow, shearB, shearG, pow_two, Dd_add, Dd_mul, Dd_C, hbb, hℓℓ,
    zero_mul, mul_zero, add_zero, zero_add]
  rw [h2a]
  ring

/-- **The branch moves with the shear.** Both denominators must be nonzero. -/
theorem branch_shear (a : ℝ) (b g ℓ : MvPolynomial (Fin 3) ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (z : Fin 3 → ℝ) (hD : 0 ≤ eval z (disc a b g))
    (hden : eval z b + σ * Real.sqrt (eval z (disc a b g)) ≠ 0)
    (hden' : eval z (shearB a b ℓ) + σ * Real.sqrt (eval z (disc a b g)) ≠ 0) :
    branch a (shearB a b ℓ) (shearG a b g ℓ) σ z = branch a b g σ z - eval z ℓ := by
  obtain ⟨-, h2⟩ := branch_root a b g σ hσ z hD hden
  have hw : branch a b g σ z * (eval z b + σ * Real.sqrt (eval z (disc a b g))) =
      -2 * eval z g := by
    unfold branch
    exact div_mul_cancel₀ _ hden
  rw [show branch a (shearB a b ℓ) (shearG a b g ℓ) σ z =
      -2 * eval z (shearG a b g ℓ) / (eval z (shearB a b ℓ) +
        σ * Real.sqrt (eval z (disc a (shearB a b ℓ) (shearG a b g ℓ)))) from rfl]
  rw [disc_shear, div_eq_iff hden']
  simp only [shearB, shearG, eval_add, eval_mul, eval_C, eval_pow]
  linear_combination (-1 : ℝ) * hw - eval z ℓ * h2

/-! ### The tangent shear at a regular event -/

/-- The slope of the tangent plane of the branch through `(zc, ξc)`, by implicit
differentiation; `uc = 2 a ξc + b(zc)` is the hidden derivative there. -/
def tangentSlope (b g : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ξc uc : ℝ) (i : Fin 3) : ℝ :=
  -(eval zc (pderiv i b) * ξc + eval zc (pderiv i g)) / uc

/-- The tangent shear: the affine function with value `ξc` at `zc` and slope `tangentSlope`. -/
def tangentShear (b g : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ξc uc : ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  C ξc + ∑ i : Fin 3, C (tangentSlope b g zc ξc uc i) * (X i - C (zc i))

variable (b g : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ξc uc : ℝ)

theorem tangentShear_totalDegree : (tangentShear b g zc ξc uc).totalDegree ≤ 1 := by
  unfold tangentShear
  apply Submission.Lib.K4ChartLifting.deg1_add (Submission.Lib.K4ChartLifting.deg1_C _)
  apply totalDegree_finsetSum_le
  intro i _
  exact Submission.Lib.K4ChartLifting.deg1_C_mul _
    (Submission.Lib.K4ChartLifting.deg1_sub (Submission.Lib.K4ChartLifting.deg1_X _)
      (Submission.Lib.K4ChartLifting.deg1_C _))

theorem eval_tangentShear (z : Fin 3 → ℝ) :
    eval z (tangentShear b g zc ξc uc) =
      ξc + ∑ i : Fin 3, tangentSlope b g zc ξc uc i * (z i - zc i) := by
  simp [tangentShear, map_sum]

theorem eval_tangentShear_center : eval zc (tangentShear b g zc ξc uc) = ξc := by
  rw [eval_tangentShear]
  simp

theorem pderiv_tangentShear (j : Fin 3) :
    pderiv j (tangentShear b g zc ξc uc) = C (tangentSlope b g zc ξc uc j) := by
  unfold tangentShear
  rw [map_add, pderiv_C, zero_add, map_sum]
  simp only [pderiv_C_mul, map_sub, pderiv_C, sub_zero, pderiv_X]
  fin_cases j <;> simp [Fin.sum_univ_three, Pi.single_apply]

theorem eval_pderiv_disc (a : ℝ) (i : Fin 3) (z : Fin 3 → ℝ) :
    eval z (pderiv i (disc a b g)) =
      2 * eval z b * eval z (pderiv i b) - 4 * a * eval z (pderiv i g) := by
  simp only [disc, pow_two, map_sub, pderiv_mul, pderiv_C, eval_sub, eval_add, eval_mul,
    eval_C, eval_zero, zero_mul, zero_add]
  ring

variable (a : ℝ)

/-- At `zc` the sheared hidden-linear coefficient is the hidden derivative `uc`. -/
theorem eval_shearB_tangent_center (huc : uc = 2 * a * ξc + eval zc b) :
    eval zc (shearB a b (tangentShear b g zc ξc uc)) = uc := by
  simp only [shearB, eval_add, eval_mul, eval_C, eval_tangentShear_center]
  rw [huc]
  ring

/-- At `zc` the sheared constant coefficient is the residual of the event. -/
theorem eval_shearG_tangent_center :
    eval zc (shearG a b g (tangentShear b g zc ξc uc)) =
      a * ξc ^ 2 + eval zc b * ξc + eval zc g := by
  simp only [shearG, eval_add, eval_mul, eval_C, eval_pow, eval_tangentShear_center]
  ring

/-- The sheared constant coefficient is critical at `zc`. -/
theorem pderiv_shearG_tangent_center (huc : uc = 2 * a * ξc + eval zc b) (huc0 : uc ≠ 0)
    (j : Fin 3) : eval zc (pderiv j (shearG a b g (tangentShear b g zc ξc uc))) = 0 := by
  simp only [shearG, pow_two, map_add, pderiv_mul, pderiv_C, pderiv_tangentShear,
    eval_add, eval_mul, eval_C, eval_zero, zero_mul, zero_add, eval_tangentShear_center]
  unfold tangentSlope
  field_simp
  rw [huc]
  ring

/-- **The sheared hidden-linear coefficient is affine with gradient `D disc(zc)/(2 uc)`.** -/
theorem eval_shearB_tangent (hb : b.totalDegree ≤ 1) (huc : uc = 2 * a * ξc + eval zc b)
    (huc0 : uc ≠ 0) (z : Fin 3 → ℝ) :
    eval z (shearB a b (tangentShear b g zc ξc uc)) =
      uc + ∑ i : Fin 3, eval zc (pderiv i (disc a b g)) * (z i - zc i) / (2 * uc) := by
  have hz : (fun i => zc i + 1 * (z i - zc i)) = z := by
    funext i
    ring
  have haff := eval_affine_line b hb zc (fun i => z i - zc i) 1
  rw [hz] at haff
  have hDd : eval zc (Dd (fun i => z i - zc i) b) =
      ∑ i : Fin 3, (z i - zc i) * eval zc (pderiv i b) := by
    simp [polynomialDirectionalDerivative, map_sum]
  simp only [shearB, eval_add, eval_mul, eval_C, eval_tangentShear, haff, hDd, one_mul,
    eval_pderiv_disc]
  simp only [Fin.sum_univ_three]
  unfold tangentSlope
  field_simp
  rw [huc]
  ring

/-! ### The regular ball -/

/-- **A regular ball in sheared coordinates.** At a regular event `(zc, ξc)` with hidden
derivative `uc` (`|uc| ≥ m`) and small residual `κc`, shear by the tangent plane. On the
`ℓ¹`-ball of radius `ρ` about `zc` the discriminant stays above `m²/2`, the branch with the
sign `σ` of `uc` has denominator at least `m`, and the branch is bounded by twice the sheared
constant coefficient over `m`. The radius is limited only by a Lipschitz bound `Ld` of the
discriminant and by its gradient at `zc`. -/
theorem regular_ball (hb : b.totalDegree ≤ 1) (κc σ m ρ Ld : ℝ)
    (huc : uc = 2 * a * ξc + eval zc b) (hκc : κc = a * ξc ^ 2 + eval zc b * ξc + eval zc g)
    (hσ : σ = 1 ∨ σ = -1) (hσuc : 0 < σ * uc) (hm : 0 < m) (hum : m ≤ |uc|)
    (hκ : 4 * |a| * |κc| ≤ m ^ 2 / 4)
    (hLip : ∀ z : Fin 3 → ℝ, ∑ i : Fin 3, |z i - zc i| ≤ ρ →
      |eval z (disc a b g) - eval zc (disc a b g)| ≤ Ld * ρ)
    (hρ1 : Ld * ρ ≤ m ^ 2 / 4)
    (hρ2 : (∑ i : Fin 3, |eval zc (pderiv i (disc a b g))|) * ρ ≤ m ^ 2)
    (z : Fin 3 → ℝ) (hz : ∑ i : Fin 3, |z i - zc i| ≤ ρ) :
    m ^ 2 / 2 ≤ eval z (disc a (shearB a b (tangentShear b g zc ξc uc))
        (shearG a b g (tangentShear b g zc ξc uc))) ∧
      m ≤ |eval z (shearB a b (tangentShear b g zc ξc uc)) +
        σ * Real.sqrt (eval z (disc a (shearB a b (tangentShear b g zc ξc uc))
          (shearG a b g (tangentShear b g zc ξc uc))))| ∧
      |branch a (shearB a b (tangentShear b g zc ξc uc))
          (shearG a b g (tangentShear b g zc ξc uc)) σ z| ≤
        2 * |eval z (shearG a b g (tangentShear b g zc ξc uc))| / m := by
  set ℓ := tangentShear b g zc ξc uc with hℓdef
  have huc0 : uc ≠ 0 := by
    intro h
    rw [h, mul_zero] at hσuc
    exact lt_irrefl _ hσuc
  rw [disc_shear]
  -- the discriminant floor
  have hcenter : eval zc (disc a b g) = uc ^ 2 - 4 * a * κc := by
    rw [eval_disc, huc, hκc]
    ring
  have huc2 : m ^ 2 ≤ uc ^ 2 := by
    have := pow_le_pow_left₀ hm.le hum 2
    rwa [sq_abs] at this
  have h4 : 4 * a * κc ≤ m ^ 2 / 4 := by
    have : |4 * a * κc| ≤ m ^ 2 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact hκ
    exact (le_abs_self _).trans this
  have hLz := hLip z hz
  have hfloor : m ^ 2 / 2 ≤ eval z (disc a b g) := by
    have := (abs_le.mp hLz).1
    linarith
  refine ⟨hfloor, ?_⟩
  -- the denominator
  have hD0 : 0 ≤ eval z (disc a b g) := by
    have : 0 ≤ m ^ 2 / 2 := by positivity
    linarith
  have hsq : m / 2 ≤ Real.sqrt (eval z (disc a b g)) := by
    rw [show m / 2 = Real.sqrt ((m / 2) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hcoord : ∀ i : Fin 3, |z i - zc i| ≤ ρ := by
    intro i
    refine le_trans ?_ hz
    exact Finset.single_le_sum (f := fun i => |z i - zc i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hcoord 0)
  have hBdev : |eval z (shearB a b ℓ) - uc| ≤ m / 2 := by
    rw [hℓdef, eval_shearB_tangent b g zc ξc uc a hb huc huc0 z, add_sub_cancel_left]
    have hsum : |∑ i : Fin 3, eval zc (pderiv i (disc a b g)) * (z i - zc i) / (2 * uc)| ≤
        (∑ i : Fin 3, |eval zc (pderiv i (disc a b g))|) * ρ / (2 * |uc|) := by
      rw [← Finset.sum_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
    refine hsum.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hρ2, hum, hm]
  have hsign : σ * uc = |uc| := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hσuc ⊢
      exact (abs_of_pos hσuc).symm
    · have : uc < 0 := by linarith
      rw [abs_of_neg this]
      ring
  have hσ2 : σ ^ 2 = 1 := sign_sq hσ
  have hmain : |uc + σ * Real.sqrt (eval z (disc a b g))| =
      |uc| + Real.sqrt (eval z (disc a b g)) := by
    have hrw : uc + σ * Real.sqrt (eval z (disc a b g)) =
        σ * (σ * uc + Real.sqrt (eval z (disc a b g))) := by
      linear_combination (-uc) * hσ2
    rw [hrw, abs_mul, abs_sign hσ, one_mul, hsign,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ |uc| + Real.sqrt (eval z (disc a b g)))]
  have hden : m ≤ |eval z (shearB a b ℓ) + σ * Real.sqrt (eval z (disc a b g))| := by
    have htri : |uc + σ * Real.sqrt (eval z (disc a b g))| ≤
        |eval z (shearB a b ℓ) + σ * Real.sqrt (eval z (disc a b g))| +
          |eval z (shearB a b ℓ) - uc| := by
      have := abs_sub (eval z (shearB a b ℓ) + σ * Real.sqrt (eval z (disc a b g)))
        (eval z (shearB a b ℓ) - uc)
      have heq : eval z (shearB a b ℓ) + σ * Real.sqrt (eval z (disc a b g)) -
          (eval z (shearB a b ℓ) - uc) = uc + σ * Real.sqrt (eval z (disc a b g)) := by ring
      rwa [heq] at this
    rw [hmain] at htri
    linarith
  refine ⟨hden, ?_⟩
  -- the branch bound
  have hden0 : 0 < |eval z (shearB a b ℓ) + σ * Real.sqrt (eval z (disc a b g))| :=
    lt_of_lt_of_le hm hden
  unfold branch
  rw [disc_shear, abs_div, abs_mul, abs_neg, abs_two]
  exact div_le_div_of_nonneg_left (by positivity) hm hden

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
