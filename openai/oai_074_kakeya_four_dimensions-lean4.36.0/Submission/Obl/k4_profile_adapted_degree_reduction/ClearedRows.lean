import Submission.Lib.K4CubicTests.PolynomialTaylor
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4ScalarCoreTools.Simulation.PolynomialVariation
import Submission.Obl.k4_stable_native_signal_oscillation.BasePolynomials

/-!
# Cleared Hessian rows of a hidden quadratic branch

Write a hidden-quadratic equation as `a w² + b(z) w + c₀(z) = 0`, with `b` affine and `c₀` a
polynomial in the base `z`. Its branch `w = φ(z)` has, along a base line of direction `d`,
`(2 a φ + b)³ φ'' = clearedRow a b c₀ d`. This file proves the polynomial side:

* `cleared_line_algebra`: the exact algebraic identity. Along a 4D line `t ↦ (z(t), x(t))` with
  `E(t) := a x² + b x + c₀`, the cleared row equals
  `-u² E'' + 2 u u' E' - 2 u'² E + 4 a E E'' - 2 a E'²`, where `u = b + 2 a x`.
* `abs_clearedRow_le`: hence the row is small along every line whose equation residual `E` is
  a nearly constant polynomial of bounded degree. No division by `a`, and no square root.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-- The cleared second directional derivative of the branch of `a w² + b w + c₀ = 0`. -/
def clearedRow (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  -(b ^ 2 * Dd d (Dd d c₀)) - 2 * c₀ * (Dd d b) ^ 2 + 2 * b * Dd d b * Dd d c₀ +
    C (2 * a) * (2 * c₀ * Dd d (Dd d c₀) - (Dd d c₀) ^ 2)

/-- The algebraic identity behind the cleared rows: substitute
`c₀ = E - a x² - b x` and its first two derivatives along the line. -/
theorem cleared_line_algebra (a x x₁ b b₁ E E₁ E₂ : ℝ) :
    -(b ^ 2 * (E₂ - 2 * a * x₁ ^ 2 - 2 * b₁ * x₁)) -
        2 * (E - a * x ^ 2 - b * x) * b₁ ^ 2 +
        2 * b * b₁ * (E₁ - 2 * a * x * x₁ - b₁ * x - b * x₁) +
        2 * a * (2 * (E - a * x ^ 2 - b * x) * (E₂ - 2 * a * x₁ ^ 2 - 2 * b₁ * x₁) -
          (E₁ - 2 * a * x * x₁ - b₁ * x - b * x₁) ^ 2) =
      -((b + 2 * a * x) ^ 2 * E₂) + 2 * (b + 2 * a * x) * (b₁ + 2 * a * x₁) * E₁ -
        2 * (b₁ + 2 * a * x₁) ^ 2 * E + 4 * a * E * E₂ - 2 * a * E₁ ^ 2 := by
  ring

/-- The derivative of a line restriction is the restriction of the directional derivative. -/
theorem derivative_lineRestrR {σ : Type*} [Fintype σ] (Q : MvPolynomial σ ℝ) (v w : σ → ℝ) :
    Polynomial.derivative (lineRestrR Q v w) = lineRestrR (Dd w Q) v w := by
  apply Polynomial.funext
  intro t
  have h1 := (lineRestrR Q v w).hasDerivAt t
  have h2 := hasDerivAt_eval_polynomial_line Q v w t
  have hfun : (fun x => (lineRestrR Q v w).eval x) = fun s => eval (fun i => v i + s * w i) Q := by
    funext s
    exact eval_lineRestrR Q v w s
  rw [hfun] at h1
  rw [h1.unique h2, eval_lineRestrR]

/-- An affine polynomial has a constant directional derivative. -/
theorem dirDeriv_affine_const {σ : Type*} [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℝ)
    (hQ : Q.totalDegree ≤ 1) (w : σ → ℝ) (x y : σ → ℝ) :
    eval x (Dd w Q) = eval y (Dd w Q) := by
  have hdeg : (Dd w Q).totalDegree ≤ 0 := by
    unfold polynomialDirectionalDerivative
    apply (totalDegree_finsetSum_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have := Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le Q i
    omega
  have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)
  rw [hC]
  simp

/-- The second directional derivative of an affine polynomial vanishes. -/
theorem dirDeriv_dirDeriv_affine {σ : Type*} [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℝ)
    (hQ : Q.totalDegree ≤ 1) (w : σ → ℝ) : Dd w (Dd w Q) = 0 := by
  have hdeg : (Dd w Q).totalDegree ≤ 0 := by
    unfold polynomialDirectionalDerivative
    apply (totalDegree_finsetSum_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have := Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le Q i
    omega
  have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)
  rw [hC]
  simp [polynomialDirectionalDerivative]

/-- **The cleared row along a line.** Let `t ↦ (z₀ + t d, x₀ + t x₁)` be a line, and let
`E(t) = a x(t)² + b(z(t)) x(t) + c₀(z(t))` be the equation residual along it. Then the cleared
row at `z(t)` is the residual combination, with `u(t) = b(z(t)) + 2 a x(t)` and
`u' = b'(z) [d] + 2 a x₁`. -/
theorem eval_clearedRow_line (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (z₀ d : Fin 3 → ℝ) (x₀ x₁ t : ℝ) :
    let Ep : Polynomial ℝ := lineRestrR c₀ z₀ d +
      Polynomial.C a * (Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁) ^ 2 +
      lineRestrR b z₀ d * (Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁)
    let u : ℝ := eval (fun i => z₀ i + t * d i) b + 2 * a * (x₀ + t * x₁)
    let u₁ : ℝ := eval z₀ (Dd d b) + 2 * a * x₁
    eval (fun i => z₀ i + t * d i) (clearedRow a b c₀ d) =
      -(u ^ 2 * (Polynomial.derivative (Polynomial.derivative Ep)).eval t) +
        2 * u * u₁ * (Polynomial.derivative Ep).eval t - 2 * u₁ ^ 2 * Ep.eval t +
        4 * a * Ep.eval t * (Polynomial.derivative (Polynomial.derivative Ep)).eval t -
        2 * a * ((Polynomial.derivative Ep).eval t) ^ 2 := by
  intro Ep u u₁
  have hbconst : eval (fun i => z₀ i + t * d i) (Dd d b) = eval z₀ (Dd d b) :=
    dirDeriv_affine_const b hb d _ _
  have hbb : Dd d (Dd d b) = 0 := dirDeriv_dirDeriv_affine b hb d
  -- the residual and its derivatives
  have hE0 : Ep.eval t = eval (fun i => z₀ i + t * d i) c₀ +
      a * (x₀ + t * x₁) ^ 2 + eval (fun i => z₀ i + t * d i) b * (x₀ + t * x₁) := by
    simp only [Ep, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, eval_lineRestrR]
    try ring
  have hE1 : (Polynomial.derivative Ep).eval t =
      eval (fun i => z₀ i + t * d i) (Dd d c₀) + 2 * a * (x₀ + t * x₁) * x₁ +
        eval z₀ (Dd d b) * (x₀ + t * x₁) + eval (fun i => z₀ i + t * d i) b * x₁ := by
    simp only [Ep, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
      derivative_lineRestrR, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, eval_lineRestrR, Polynomial.eval_natCast,
      Polynomial.eval_zero, Polynomial.eval_one, hbconst, Polynomial.derivative_one]
    try push_cast
    try ring
  have hE2 : (Polynomial.derivative (Polynomial.derivative Ep)).eval t =
      eval (fun i => z₀ i + t * d i) (Dd d (Dd d c₀)) + 2 * a * x₁ ^ 2 +
        2 * eval z₀ (Dd d b) * x₁ := by
    simp only [Ep, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
      derivative_lineRestrR, hbb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, eval_lineRestrR, Polynomial.eval_natCast,
      Polynomial.eval_zero, Polynomial.eval_one, Polynomial.derivative_add,
      Polynomial.derivative_zero, map_zero, hbconst, Polynomial.derivative_one]
    try push_cast
    try ring
  rw [hE0, hE1, hE2]
  simp only [clearedRow, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, hbconst,
    map_ofNat]
  dsimp only [u, u₁]
  have h := cleared_line_algebra a (x₀ + t * x₁) x₁ (eval (fun i => z₀ i + t * d i) b)
    (eval z₀ (Dd d b))
    (eval (fun i => z₀ i + t * d i) c₀ + a * (x₀ + t * x₁) ^ 2 +
      eval (fun i => z₀ i + t * d i) b * (x₀ + t * x₁))
    (eval (fun i => z₀ i + t * d i) (Dd d c₀) + 2 * a * (x₀ + t * x₁) * x₁ +
      eval z₀ (Dd d b) * (x₀ + t * x₁) + eval (fun i => z₀ i + t * d i) b * x₁)
    (eval (fun i => z₀ i + t * d i) (Dd d (Dd d c₀)) + 2 * a * x₁ ^ 2 +
      2 * eval z₀ (Dd d b) * x₁)
  linear_combination h

/-- An affine polynomial along a line is affine in the line parameter. -/
theorem eval_affine_line (b : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (z₀ d : Fin 3 → ℝ) (s : ℝ) :
    eval (fun i => z₀ i + s * d i) b = eval z₀ b + s * eval z₀ (Dd d b) := by
  let p := lineRestrR b z₀ d
  have hp : p.natDegree ≤ 1 := (natDegree_lineRestrR_le b z₀ d).trans hb
  have hrep := Polynomial.eq_X_add_C_of_natDegree_le_one hp
  have hder : Polynomial.derivative p = lineRestrR (Dd d b) z₀ d := derivative_lineRestrR b z₀ d
  have hc1 : p.coeff 1 = eval z₀ (Dd d b) := by
    have h0 := congrArg (Polynomial.eval 0) hder
    rw [hrep] at h0
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, eval_lineRestrR,
      zero_mul, add_zero, mul_one, zero_add] at h0
    simpa using h0
  have hc0 : p.coeff 0 = eval z₀ b := by
    have h0 : p.eval 0 = eval z₀ b := by
      change (lineRestrR b z₀ d).eval 0 = _
      rw [eval_lineRestrR]
      simp
    rw [hrep] at h0
    simpa using h0
  have h := eval_lineRestrR b z₀ d s
  rw [← h]
  change p.eval s = _
  rw [hrep]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [hc0, hc1]
  ring

/-- The explicit bound of the cleared rows, with the degree-only Markov constant `Cm`. -/
def rowBound (Cm U a₀ ε w : ℝ) : ℝ :=
  U ^ 2 * (Cm * (Cm * ε)) + 4 * U ^ 2 * (Cm * ε) + 8 * U ^ 2 * (ε + w) +
    4 * a₀ * (ε + w) * (Cm * (Cm * ε)) + 2 * a₀ * (Cm * ε) ^ 2

set_option maxHeartbeats 800000 in
/-- **Quantitative cleared rows.** If the equation residual along the line is within `ε` of
a constant `κ₀` with `|κ₀| ≤ w`, the hidden derivative is at most `U`, and `|a| ≤ a₀`, then the
cleared row is at most `rowBound`. -/
theorem exists_clearedRow_bound (D : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ), b.totalDegree ≤ 1 →
      ∀ (z₀ d : Fin 3 → ℝ) (x₀ x₁ κ₀ ε w U a₀ : ℝ),
      (lineRestrR c₀ z₀ d +
        Polynomial.C a * (Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁) ^ 2 +
        lineRestrR b z₀ d * (Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁)).natDegree ≤ D →
      0 ≤ ε → |κ₀| ≤ w → |a| ≤ a₀ →
      (∀ s ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ i + s * d i) c₀ + a * (x₀ + s * x₁) ^ 2 +
        eval (fun i => z₀ i + s * d i) b * (x₀ + s * x₁) - κ₀| ≤ ε) →
      (∀ s ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ i + s * d i) b + 2 * a * (x₀ + s * x₁)| ≤ U) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun i => z₀ i + t * d i) (clearedRow a b c₀ d)| ≤ rowBound Cm U a₀ ε w := by
  obtain ⟨Cm, hCm, hmarkov⟩ :=
    Submission.Lib.K4ScalarCoreTools.Simulation.Switching.exists_uniform_polynomial_derivative_constant D
  refine ⟨Cm, hCm, ?_⟩
  intro a b c₀ hb z₀ d x₀ x₁ κ₀ ε w U a₀ hdeg hε hκ ha hres hu t ht
  set Ep : Polynomial ℝ := lineRestrR c₀ z₀ d +
      Polynomial.C a * (Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁) ^ 2 +
      lineRestrR b z₀ d * (Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁) with hEp
  have hEval (s : ℝ) : Ep.eval s = eval (fun i => z₀ i + s * d i) c₀ + a * (x₀ + s * x₁) ^ 2 +
      eval (fun i => z₀ i + s * d i) b * (x₀ + s * x₁) := by
    simp only [hEp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, eval_lineRestrR]
    try ring
  have hE0 : ∀ s ∈ Icc (0 : ℝ) 1, |(Ep - Polynomial.C κ₀).eval s| ≤ ε := by
    intro s hs
    rw [Polynomial.eval_sub, Polynomial.eval_C, hEval]
    exact hres s hs
  have hdeg0 : (Ep - Polynomial.C κ₀).natDegree ≤ D :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg (by simp))
  have hE1 : ∀ s ∈ Icc (0 : ℝ) 1, |(Polynomial.derivative Ep).eval s| ≤ Cm * ε := by
    intro s hs
    have h := hmarkov _ hdeg0 ε hε hE0 s hs
    simpa only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero] using h
  have hdeg1 : (Polynomial.derivative Ep).natDegree ≤ D :=
    (Polynomial.natDegree_derivative_le Ep).trans ((Nat.sub_le _ _).trans hdeg)
  have hE2 : ∀ s ∈ Icc (0 : ℝ) 1,
      |(Polynomial.derivative (Polynomial.derivative Ep)).eval s| ≤ Cm * (Cm * ε) :=
    fun s hs => hmarkov _ hdeg1 (Cm * ε) (by positivity) hE1 s hs
  have hEabs : |Ep.eval t| ≤ ε + w := by
    have h := hE0 t ht
    rw [Polynomial.eval_sub, Polynomial.eval_C] at h
    calc |Ep.eval t| = |(Ep.eval t - κ₀) + κ₀| := by ring_nf
      _ ≤ |Ep.eval t - κ₀| + |κ₀| := abs_add_le _ _
      _ ≤ ε + w := add_le_add h hκ
  have hu0 := hu 0 ⟨le_rfl, zero_le_one⟩
  have hu1 := hu 1 ⟨zero_le_one, le_rfl⟩
  have hut := hu t ht
  have hslope : eval z₀ (Dd d b) + 2 * a * x₁ =
      (eval (fun i => z₀ i + 1 * d i) b + 2 * a * (x₀ + 1 * x₁)) -
        (eval (fun i => z₀ i + 0 * d i) b + 2 * a * (x₀ + 0 * x₁)) := by
    rw [eval_affine_line b hb z₀ d 1, eval_affine_line b hb z₀ d 0]
    ring
  have hu₁ : |eval z₀ (Dd d b) + 2 * a * x₁| ≤ 2 * U := by
    rw [hslope]
    calc _ ≤ |eval (fun i => z₀ i + 1 * d i) b + 2 * a * (x₀ + 1 * x₁)| +
          |eval (fun i => z₀ i + 0 * d i) b + 2 * a * (x₀ + 0 * x₁)| := abs_sub _ _
      _ ≤ U + U := add_le_add hu1 hu0
      _ = 2 * U := by ring
  have hU : 0 ≤ U := (abs_nonneg _).trans hut
  have ha₀ : 0 ≤ a₀ := (abs_nonneg _).trans ha
  have hid := eval_clearedRow_line a b c₀ hb z₀ d x₀ x₁ t
  simp only [← hEp] at hid
  rw [hid]
  set u := eval (fun i => z₀ i + t * d i) b + 2 * a * (x₀ + t * x₁)
  set u₁ := eval z₀ (Dd d b) + 2 * a * x₁
  set E := Ep.eval t
  set E₁ := (Polynomial.derivative Ep).eval t
  set E₂ := (Polynomial.derivative (Polynomial.derivative Ep)).eval t
  have hE1t := hE1 t ht
  have hE2t := hE2 t ht
  have h1 : |-(u ^ 2 * E₂)| ≤ U ^ 2 * (Cm * (Cm * ε)) := by
    rw [abs_neg, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hut 2) hE2t (abs_nonneg _) (by positivity)
  have h2 : |2 * u * u₁ * E₁| ≤ 4 * U ^ 2 * (Cm * ε) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have k1 := mul_le_mul hut hu₁ (abs_nonneg _) hU
    have k2 := mul_le_mul k1 hE1t (abs_nonneg _) (by positivity)
    nlinarith
  have h3 : |2 * u₁ ^ 2 * E| ≤ 8 * U ^ 2 * (ε + w) := by
    rw [abs_mul, abs_mul, abs_pow, abs_two]
    have k1 := pow_le_pow_left₀ (abs_nonneg _) hu₁ 2
    have k2 := mul_le_mul k1 hEabs (abs_nonneg _) (by positivity)
    nlinarith
  have h4 : |4 * a * E * E₂| ≤ 4 * a₀ * (ε + w) * (Cm * (Cm * ε)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have k1 := mul_le_mul ha hEabs (abs_nonneg _) ha₀
    have hεw : 0 ≤ ε + w := (abs_nonneg _).trans hEabs
    have k2 := mul_le_mul k1 hE2t (abs_nonneg _) (mul_nonneg ha₀ hεw)
    nlinarith
  have h5 : |2 * a * E₁ ^ 2| ≤ 2 * a₀ * (Cm * ε) ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow, abs_two]
    have k1 := pow_le_pow_left₀ (abs_nonneg _) hE1t 2
    have k2 := mul_le_mul ha k1 (by positivity) ha₀
    nlinarith
  have tri : |-(u ^ 2 * E₂) + 2 * u * u₁ * E₁ - 2 * u₁ ^ 2 * E + 4 * a * E * E₂ -
      2 * a * E₁ ^ 2| ≤ |-(u ^ 2 * E₂)| + |2 * u * u₁ * E₁| + |2 * u₁ ^ 2 * E| +
        |4 * a * E * E₂| + |2 * a * E₁ ^ 2| := by
    have k1 := abs_sub (-(u ^ 2 * E₂) + 2 * u * u₁ * E₁ - 2 * u₁ ^ 2 * E + 4 * a * E * E₂)
      (2 * a * E₁ ^ 2)
    have k2 := abs_add_le (-(u ^ 2 * E₂) + 2 * u * u₁ * E₁ - 2 * u₁ ^ 2 * E) (4 * a * E * E₂)
    have k3 := abs_sub (-(u ^ 2 * E₂) + 2 * u * u₁ * E₁) (2 * u₁ ^ 2 * E)
    have k4 := abs_add_le (-(u ^ 2 * E₂)) (2 * u * u₁ * E₁)
    linarith
  unfold rowBound
  linarith

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
