import Submission.Obl.k4_profile_adapted_degree_reduction.ClearedRows

/-!
# The hidden quadratic branch along base lines

For `a w² + b(z) w + c₀(z) = 0` with `b` affine, the branch with hidden derivative of sign `σ`
is written in rationalized form, `w = -2 c₀ / (b + σ √(b² - 4 a c₀))`, valid also for `a = 0`.

* `branch_root`: it is a root, and `2 a w + b = σ √disc`.
* `hasDerivAt_branch_line`, `hasDerivAt_branchSlope_line`: along a base line `z₀ + t p` its
  first two derivatives are `branchSlope` and `branchCurv = clearedRow / (σ √disc)³`,
  identified by implicit differentiation.
* `branch_chord_bound`: a cleared-row bound and a discriminant floor keep the branch within an
  explicit distance of its chord on every unit segment (`chord_bound_of_second_deriv`).
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set Filter Topology
open Submission.Lib.K4CubicTests

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-- The discriminant `b² - 4 a c₀` of `a w² + b w + c₀ = 0`, a base polynomial. -/
def disc (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  b ^ 2 - C (4 * a) * c₀

/-- The branch of `a w² + b w + c₀ = 0` whose hidden derivative has sign `σ`, in rationalized
form. -/
def branch (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (σ : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  -2 * eval z c₀ / (eval z b + σ * Real.sqrt (eval z (disc a b c₀)))

/-- The slope of the branch along `p`, from implicit differentiation. -/
def branchSlope (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (σ : ℝ) (p z : Fin 3 → ℝ) : ℝ :=
  -(eval z (Dd p b) * branch a b c₀ σ z + eval z (Dd p c₀)) /
    (σ * Real.sqrt (eval z (disc a b c₀)))

/-- The curvature of the branch along `p`: the cleared row over the cube of the hidden
derivative `σ √disc`. -/
def branchCurv (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (σ : ℝ) (p z : Fin 3 → ℝ) : ℝ :=
  eval z (clearedRow a b c₀ p) / (σ * Real.sqrt (eval z (disc a b c₀))) ^ 3

theorem eval_disc (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    eval z (disc a b c₀) = eval z b ^ 2 - 4 * a * eval z c₀ := by
  simp [disc]

theorem sign_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem sign_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem abs_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The branch is a root, and its hidden derivative `2 a w + b` equals `σ √disc`. -/
theorem branch_root (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (z : Fin 3 → ℝ) (hD : 0 ≤ eval z (disc a b c₀))
    (hden : eval z b + σ * Real.sqrt (eval z (disc a b c₀)) ≠ 0) :
    a * branch a b c₀ σ z ^ 2 + eval z b * branch a b c₀ σ z + eval z c₀ = 0 ∧
      2 * a * branch a b c₀ σ z + eval z b = σ * Real.sqrt (eval z (disc a b c₀)) := by
  have hS2 : Real.sqrt (eval z (disc a b c₀)) ^ 2 = eval z b ^ 2 - 4 * a * eval z c₀ := by
    rw [Real.sq_sqrt hD, eval_disc]
  have hσ2 := sign_sq hσ
  have hw : branch a b c₀ σ z * (eval z b + σ * Real.sqrt (eval z (disc a b c₀))) =
      -2 * eval z c₀ := by
    unfold branch
    exact div_mul_cancel₀ _ hden
  have h2 : 2 * a * branch a b c₀ σ z + eval z b = σ * Real.sqrt (eval z (disc a b c₀)) := by
    have key : (2 * a * branch a b c₀ σ z + eval z b) *
        (eval z b + σ * Real.sqrt (eval z (disc a b c₀))) =
        σ * Real.sqrt (eval z (disc a b c₀)) *
          (eval z b + σ * Real.sqrt (eval z (disc a b c₀))) := by
      linear_combination (2 * a) * hw - hS2 - Real.sqrt (eval z (disc a b c₀)) ^ 2 * hσ2
    exact mul_right_cancel₀ hden key
  refine ⟨?_, h2⟩
  linear_combination (branch a b c₀ σ z / 2) * h2 + (1 / 2) * hw

/-- Near a regular point of a line, the discriminant stays positive and the rationalized
denominator stays nonzero. -/
theorem eventually_branch_regular (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (σ : ℝ)
    (z₀ p : Fin 3 → ℝ) (t : ℝ)
    (hD : 0 < eval (fun i => z₀ i + t * p i) (disc a b c₀))
    (hden : eval (fun i => z₀ i + t * p i) b +
      σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ≠ 0) :
    ∀ᶠ s in 𝓝 t, 0 < eval (fun i => z₀ i + s * p i) (disc a b c₀) ∧
      eval (fun i => z₀ i + s * p i) b +
        σ * Real.sqrt (eval (fun i => z₀ i + s * p i) (disc a b c₀)) ≠ 0 := by
  have hDc : ContinuousAt (fun s => eval (fun i => z₀ i + s * p i) (disc a b c₀)) t :=
    (hasDerivAt_eval_polynomial_line (disc a b c₀) z₀ p t).continuousAt
  have hBc : ContinuousAt (fun s => eval (fun i => z₀ i + s * p i) b) t :=
    (hasDerivAt_eval_polynomial_line b z₀ p t).continuousAt
  have hSc : ContinuousAt
      (fun s => Real.sqrt (eval (fun i => z₀ i + s * p i) (disc a b c₀))) t :=
    Real.continuous_sqrt.continuousAt.comp hDc
  have hdc : ContinuousAt (fun s => eval (fun i => z₀ i + s * p i) b +
      σ * Real.sqrt (eval (fun i => z₀ i + s * p i) (disc a b c₀))) t :=
    hBc.add (continuousAt_const.mul hSc)
  exact (hDc.eventually (lt_mem_nhds hD)).and (hdc.eventually_ne hden)

/-- **The slope of the branch along a line.** -/
theorem hasDerivAt_branch_line (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (z₀ p : Fin 3 → ℝ) (t : ℝ)
    (hD : 0 < eval (fun i => z₀ i + t * p i) (disc a b c₀))
    (hden : eval (fun i => z₀ i + t * p i) b +
      σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ≠ 0) :
    HasDerivAt (fun s => branch a b c₀ σ (fun i => z₀ i + s * p i))
      (branchSlope a b c₀ σ p (fun i => z₀ i + t * p i)) t := by
  have hC := hasDerivAt_eval_polynomial_line c₀ z₀ p t
  have hB := hasDerivAt_eval_polynomial_line b z₀ p t
  have hDisc := hasDerivAt_eval_polynomial_line (disc a b c₀) z₀ p t
  have hS := hDisc.sqrt hD.ne'
  have hDen := hB.fun_add (hS.const_mul σ)
  have hψ0 := (hC.const_mul (-2)).fun_div hDen hden
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun s => branch a b c₀ σ (fun i => z₀ i + s * p i)) d t :=
    ⟨_, hψ0⟩
  have hF := (((hd.fun_pow 2).const_mul a).fun_add (hB.fun_mul hd)).fun_add hC
  have hF' : HasDerivAt (fun s => a * branch a b c₀ σ (fun i => z₀ i + s * p i) ^ 2 +
      eval (fun i => z₀ i + s * p i) b * branch a b c₀ σ (fun i => z₀ i + s * p i) +
      eval (fun i => z₀ i + s * p i) c₀) _ t := hF
  have hF0 : HasDerivAt (fun s => a * branch a b c₀ σ (fun i => z₀ i + s * p i) ^ 2 +
      eval (fun i => z₀ i + s * p i) b * branch a b c₀ σ (fun i => z₀ i + s * p i) +
      eval (fun i => z₀ i + s * p i) c₀) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_branch_regular a b c₀ σ z₀ p t hD hden] with s hs
    exact (branch_root a b c₀ σ hσ _ hs.1.le hs.2).1
  have huniq := hF'.unique hF0
  have hroot := (branch_root a b c₀ σ hσ _ hD.le hden).2
  have hσS : σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ≠ 0 :=
    mul_ne_zero (sign_ne_zero hσ) (Real.sqrt_pos.mpr hD).ne'
  have hdval : d = branchSlope a b c₀ σ p (fun i => z₀ i + t * p i) := by
    unfold branchSlope
    rw [eq_div_iff hσS, ← hroot]
    norm_num at huniq
    linear_combination huniq
  rw [← hdval]
  exact hd

/-- **The curvature of the branch along a line**: the cleared row over the cube of the
hidden derivative. -/
theorem hasDerivAt_branchSlope_line (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z₀ p : Fin 3 → ℝ) (t : ℝ)
    (hD : 0 < eval (fun i => z₀ i + t * p i) (disc a b c₀))
    (hden : eval (fun i => z₀ i + t * p i) b +
      σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ≠ 0) :
    HasDerivAt (fun s => branchSlope a b c₀ σ p (fun i => z₀ i + s * p i))
      (branchCurv a b c₀ σ p (fun i => z₀ i + t * p i)) t := by
  have hψ := hasDerivAt_branch_line a b c₀ σ hσ z₀ p t hD hden
  have hB := hasDerivAt_eval_polynomial_line b z₀ p t
  have hB1 := hasDerivAt_eval_polynomial_line (Dd p b) z₀ p t
  have hC1 := hasDerivAt_eval_polynomial_line (Dd p c₀) z₀ p t
  have hbb : Dd p (Dd p b) = 0 := dirDeriv_dirDeriv_affine b hb p
  rw [hbb, map_zero] at hB1
  have hDisc := hasDerivAt_eval_polynomial_line (disc a b c₀) z₀ p t
  have hS := hDisc.sqrt hD.ne'
  have hσS : σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ≠ 0 :=
    mul_ne_zero (sign_ne_zero hσ) (Real.sqrt_pos.mpr hD).ne'
  have hψ1 := (((hB1.fun_mul hψ).fun_add hC1).fun_neg).fun_div (hS.const_mul σ) hσS
  obtain ⟨d₂, hd₂⟩ : ∃ d₂,
      HasDerivAt (fun s => branchSlope a b c₀ σ p (fun i => z₀ i + s * p i)) d₂ t :=
    ⟨_, hψ1⟩
  have hG := ((((hψ.const_mul (2 * a)).fun_add hB).fun_mul hd₂).fun_add
    (hB1.fun_mul hψ)).fun_add hC1
  have hG' : HasDerivAt (fun s =>
      (2 * a * branch a b c₀ σ (fun i => z₀ i + s * p i) + eval (fun i => z₀ i + s * p i) b) *
        branchSlope a b c₀ σ p (fun i => z₀ i + s * p i) +
      eval (fun i => z₀ i + s * p i) (Dd p b) * branch a b c₀ σ (fun i => z₀ i + s * p i) +
      eval (fun i => z₀ i + s * p i) (Dd p c₀)) _ t := hG
  have hG0 : HasDerivAt (fun s =>
      (2 * a * branch a b c₀ σ (fun i => z₀ i + s * p i) + eval (fun i => z₀ i + s * p i) b) *
        branchSlope a b c₀ σ p (fun i => z₀ i + s * p i) +
      eval (fun i => z₀ i + s * p i) (Dd p b) * branch a b c₀ σ (fun i => z₀ i + s * p i) +
      eval (fun i => z₀ i + s * p i) (Dd p c₀)) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_branch_regular a b c₀ σ z₀ p t hD hden] with s hs
    have hr := (branch_root a b c₀ σ hσ _ hs.1.le hs.2).2
    have hσSs : σ * Real.sqrt (eval (fun i => z₀ i + s * p i) (disc a b c₀)) ≠ 0 :=
      mul_ne_zero (sign_ne_zero hσ) (Real.sqrt_pos.mpr hs.1).ne'
    have hsl : branchSlope a b c₀ σ p (fun i => z₀ i + s * p i) *
        (σ * Real.sqrt (eval (fun i => z₀ i + s * p i) (disc a b c₀))) =
        -(eval (fun i => z₀ i + s * p i) (Dd p b) * branch a b c₀ σ (fun i => z₀ i + s * p i) +
          eval (fun i => z₀ i + s * p i) (Dd p c₀)) := by
      unfold branchSlope
      exact div_mul_cancel₀ _ hσSs
    rw [hr]
    linear_combination hsl
  have huniq := hG'.unique hG0
  -- the relations at `t`
  have hroot := branch_root a b c₀ σ hσ _ hD.le hden
  have hsl : branchSlope a b c₀ σ p (fun i => z₀ i + t * p i) *
      (σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀))) =
      -(eval (fun i => z₀ i + t * p i) (Dd p b) * branch a b c₀ σ (fun i => z₀ i + t * p i) +
        eval (fun i => z₀ i + t * p i) (Dd p c₀)) := by
    unfold branchSlope
    exact div_mul_cancel₀ _ hσS
  have hd₂val : d₂ = branchCurv a b c₀ σ p (fun i => z₀ i + t * p i) := by
    unfold branchCurv
    rw [eq_div_iff (pow_ne_zero 3 hσS), ← hroot.2]
    rw [← hroot.2] at hsl
    simp only [clearedRow, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, map_ofNat]
    set ψ := branch a b c₀ σ (fun i => z₀ i + t * p i)
    set ψ₁ := branchSlope a b c₀ σ p (fun i => z₀ i + t * p i)
    set B := eval (fun i => z₀ i + t * p i) b
    set B' := eval (fun i => z₀ i + t * p i) (Dd p b)
    set Cc := eval (fun i => z₀ i + t * p i) c₀
    set C' := eval (fun i => z₀ i + t * p i) (Dd p c₀)
    set C'' := eval (fun i => z₀ i + t * p i) (Dd p (Dd p c₀))
    have h1 := hroot.1
    linear_combination (2 * a * ψ + B) ^ 2 * huniq + (2 * B' ^ 2 - 4 * a * C'') * h1 +
      (-2 * a * (ψ₁ * (2 * a * ψ + B) + B' * ψ + C') + 4 * a * (B' * ψ + C') -
        2 * B' * (2 * a * ψ + B)) * hsl
  rw [← hd₂val]
  exact hd₂

/-- **Chord bound.** A function whose second derivative is bounded by `K` on the unit
interval stays within `K θ (1 - θ) / 2` of its chord. -/
theorem chord_bound_of_second_deriv (f f₁ f₂ : ℝ → ℝ) (K : ℝ)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, |f₂ t| ≤ K) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |f θ - ((1 - θ) * f 0 + θ * f 1)| ≤ K * (θ * (1 - θ)) / 2 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rcases eq_or_lt_of_le hθ0 with h0 | h0
  · subst h0
    simp
  rcases eq_or_lt_of_le hθ1 with h1 | h1
  · subst h1
    simp
  have hθ' : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  set c : ℝ := (f θ - ((1 - θ) * f 0 + θ * f 1)) / (θ * (1 - θ)) with hc
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f t - ((1 - t) * f 0 + t * f 1) - c * (t * (1 - t)))
        (f₁ t - (f 1 - f 0) - c * (1 - 2 * t)) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => (1 - t) * f 0 + t * f 1) (-1 * f 0 + 1 * f 1) t :=
      (((hasDerivAt_id' t).const_sub 1).mul_const (f 0)).fun_add
        ((hasDerivAt_id' t).mul_const (f 1))
    have hq : HasDerivAt (fun t : ℝ => c * (t * (1 - t))) (c * (1 * (1 - t) + t * -1)) t :=
      ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)).const_mul c
    have h := ((h₀ t ht).fun_sub hl).fun_sub hq
    convert h using 1
    ring
  have hφ₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f₁ t - (f 1 - f 0) - c * (1 - 2 * t)) (f₂ t + 2 * c) t := by
    intro t ht
    have hq : HasDerivAt (fun t : ℝ => c * (1 - 2 * t)) (c * -(2 * 1)) t :=
      (((hasDerivAt_id' t).const_mul 2).const_sub 1).const_mul c
    have h := ((h₁ t ht).sub_const (f 1 - f 0)).fun_sub hq
    convert h using 1
    ring
  have hval0 : f 0 - ((1 - 0) * f 0 + 0 * f 1) - c * (0 * (1 - 0)) = 0 := by ring
  have hval1 : f 1 - ((1 - 1) * f 0 + 1 * f 1) - c * (1 * (1 - 1)) = 0 := by ring
  have hvalθ : f θ - ((1 - θ) * f 0 + θ * f 1) - c * (θ * (1 - θ)) = 0 := by
    rw [hc]
    field_simp
    ring
  -- Rolle on `[0, θ]` and `[θ, 1]`
  obtain ⟨ξ₁, hξ₁, hφξ₁⟩ := exists_hasDerivAt_eq_zero h0
    (fun x hx => (hφ x ⟨hx.1, hx.2.trans h1.le⟩).continuousAt.continuousWithinAt)
    (hval0.trans hvalθ.symm) (fun x hx => hφ x ⟨hx.1.le, (hx.2.trans h1).le⟩)
  obtain ⟨ξ₂, hξ₂, hφξ₂⟩ := exists_hasDerivAt_eq_zero h1
    (fun x hx => (hφ x ⟨h0.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
    (hvalθ.trans hval1.symm) (fun x hx => hφ x ⟨(h0.trans hx.1).le, hx.2.le⟩)
  -- Rolle for the derivative on `[ξ₁, ξ₂]`
  have hξ : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  obtain ⟨ξ, hξm, hξ0⟩ := exists_hasDerivAt_eq_zero hξ
    (fun x hx => (hφ₁ x ⟨hξ₁.1.le.trans hx.1, hx.2.trans hξ₂.2.le⟩).continuousAt.continuousWithinAt)
    (hφξ₁.trans hφξ₂.symm)
    (fun x hx => hφ₁ x ⟨(hξ₁.1.trans hx.1).le, (hx.2.trans hξ₂.2).le⟩)
  have hξI : ξ ∈ Icc (0 : ℝ) 1 := ⟨(hξ₁.1.trans hξm.1).le, (hξm.2.trans hξ₂.2).le⟩
  have hK := h₂ ξ hξI
  have hcval : c = -(f₂ ξ) / 2 := by linarith
  have hg : f θ - ((1 - θ) * f 0 + θ * f 1) = c * (θ * (1 - θ)) := by linarith
  rw [hg, abs_mul, abs_of_pos hθ', hcval, abs_div, abs_neg, abs_two]
  have := mul_le_mul_of_nonneg_right hK hθ'.le
  linarith

/-- **The branch stays near its chord.** On a unit segment where the discriminant is at least
`m₀²`, the rationalized denominator is nonzero and the cleared row is at most `R₀`, the branch
is within `R₀ / m₀³ · θ (1 - θ) / 2` of its chord. -/
theorem branch_chord_bound (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z₀ p : Fin 3 → ℝ) {m₀ R₀ : ℝ} (hm₀ : 0 < m₀)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, m₀ ^ 2 ≤ eval (fun i => z₀ i + t * p i) (disc a b c₀))
    (hden : ∀ t ∈ Icc (0 : ℝ) 1, eval (fun i => z₀ i + t * p i) b +
      σ * Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ≠ 0)
    (hrow : ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (fun i => z₀ i + t * p i) (clearedRow a b c₀ p)| ≤ R₀)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |branch a b c₀ σ (fun i => z₀ i + θ * p i) -
        ((1 - θ) * branch a b c₀ σ z₀ + θ * branch a b c₀ σ (fun i => z₀ i + p i))| ≤
      R₀ / m₀ ^ 3 * (θ * (1 - θ)) / 2 := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < eval (fun i => z₀ i + t * p i) (disc a b c₀) :=
    fun t ht => (pow_pos hm₀ 2).trans_le (hD t ht)
  have hcurv : ∀ t ∈ Icc (0 : ℝ) 1,
      |branchCurv a b c₀ σ p (fun i => z₀ i + t * p i)| ≤ R₀ / m₀ ^ 3 := by
    intro t ht
    unfold branchCurv
    rw [abs_div, abs_pow, abs_mul, abs_sign hσ, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hS : m₀ ≤ Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) := by
      calc m₀ = Real.sqrt (m₀ ^ 2) := (Real.sqrt_sq hm₀.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (hD t ht)
    have hR : 0 ≤ R₀ := (abs_nonneg _).trans (hrow t ht)
    have hSpos : 0 < Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) :=
      hm₀.trans_le hS
    calc |eval (fun i => z₀ i + t * p i) (clearedRow a b c₀ p)| /
          Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ^ 3
        ≤ R₀ / Real.sqrt (eval (fun i => z₀ i + t * p i) (disc a b c₀)) ^ 3 :=
          div_le_div_of_nonneg_right (hrow t ht) (by positivity)
      _ ≤ R₀ / m₀ ^ 3 :=
          div_le_div_of_nonneg_left hR (by positivity) (pow_le_pow_left₀ hm₀.le hS 3)
  have h := chord_bound_of_second_deriv
    (fun s => branch a b c₀ σ (fun i => z₀ i + s * p i))
    (fun s => branchSlope a b c₀ σ p (fun i => z₀ i + s * p i))
    (fun s => branchCurv a b c₀ σ p (fun i => z₀ i + s * p i)) (R₀ / m₀ ^ 3)
    (fun t ht => hasDerivAt_branch_line a b c₀ σ hσ z₀ p t (hpos t ht) (hden t ht))
    (fun t ht => hasDerivAt_branchSlope_line a b c₀ hb σ hσ z₀ p t (hpos t ht) (hden t ht))
    hcurv θ hθ
  simpa only [zero_mul, add_zero, one_mul] using h

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
