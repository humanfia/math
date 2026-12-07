import Mathlib
import Submission.Obl.k4_quadratic_atlas_normalization.Interface

/-!
# Two- and three-point control of affine and quadratic functions along trajectories
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization (x)

theorem totalDegree_pderiv_le_pred (P : MvPolynomial (Fin 4) ℝ) (i : Fin 4) {d : ℕ}
    (hP : P.totalDegree ≤ d + 1) : (MvPolynomial.pderiv i P).totalDegree ≤ d := by
  classical
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  -- the monomial `m` of `pderiv i P` comes from the monomial `m + single i 1` of `P`
  have h1 : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
  have h2 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  omega

/-- Evaluating the substitution of univariate polynomials into a polynomial in four variables. -/
private theorem eval_aeval_poly (f : Fin 4 → Polynomial ℝ) (t : ℝ)
    (R : MvPolynomial (Fin 4) ℝ) :
    (MvPolynomial.aeval f R).eval t = MvPolynomial.eval (fun i => (f i).eval t) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Along a trajectory, a polynomial is a univariate polynomial in time of degree at most its
total degree (every coordinate of `x l t` is affine in `t`). -/
private theorem eval_x_poly (R : MvPolynomial (Fin 4) ℝ) (l : ℕ × (Fin 6 → ℝ)) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ R.totalDegree ∧
      ∀ t : ℝ, MvPolynomial.eval (x l t) R = Q.eval t := by
  let f : Fin 4 → Polynomial ℝ := ![Polynomial.X,
    Polynomial.C (l.2 0) + Polynomial.X * Polynomial.C (l.2 3),
    Polynomial.C (l.2 1) + Polynomial.X * Polynomial.C (l.2 4),
    Polynomial.C (l.2 2) + Polynomial.X * Polynomial.C (l.2 5)]
  have hf : ∀ i, (f i).natDegree ≤ 1 := by
    intro i
    fin_cases i <;> simp [f] <;> compute_degree
  refine ⟨MvPolynomial.aeval f R, ?_, ?_⟩
  · simpa using MvPolynomial.aeval_natDegree_le R le_rfl f hf
  · intro t
    have hx : x l t = fun i => (f i).eval t := by
      funext i
      fin_cases i <;> simp [f, x] <;> ring
    rw [hx, eval_aeval_poly]

theorem eval_x_quadratic (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 2)
    (l : ℕ × (Fin 6 → ℝ)) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ t : ℝ, MvPolynomial.eval (x l t) R = c₀ + c₁ * t + c₂ * t ^ 2 := by
  obtain ⟨Q, hQ, hev⟩ := eval_x_poly R l
  refine ⟨Q.coeff 0, Q.coeff 1, Q.coeff 2, fun t => ?_⟩
  rw [hev, Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

theorem eval_x_affine (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 1)
    (l : ℕ × (Fin 6 → ℝ)) :
    ∃ c₀ c₁ : ℝ, ∀ t : ℝ, MvPolynomial.eval (x l t) R = c₀ + c₁ * t := by
  obtain ⟨Q, hQ, hev⟩ := eval_x_poly R l
  refine ⟨Q.coeff 0, Q.coeff 1, fun t => ?_⟩
  rw [hev, Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ]

theorem quad_three_point {c₀ c₁ c₂ t₀ h e X : ℝ} (hh : 0 < h) (he : e = 1 ∨ e = -1)
    (h0 : |c₀ + c₁ * t₀ + c₂ * t₀ ^ 2| ≤ X)
    (h1 : |c₀ + c₁ * (t₀ + h * e) + c₂ * (t₀ + h * e) ^ 2| ≤ X)
    (h2 : |c₀ + c₁ * (t₀ + 2 * h * e) + c₂ * (t₀ + 2 * h * e) ^ 2| ≤ X) (t : ℝ) :
    |c₀ + c₁ * t + c₂ * t ^ 2| ≤ 3 * X * ((|t - t₀| + 2 * h) / h) ^ 2 := by
  set p0 := c₀ + c₁ * t₀ + c₂ * t₀ ^ 2 with hp0
  set p1 := c₀ + c₁ * (t₀ + h * e) + c₂ * (t₀ + h * e) ^ 2 with hp1
  set p2 := c₀ + c₁ * (t₀ + 2 * h * e) + c₂ * (t₀ + 2 * h * e) ^ 2 with hp2
  have hX : 0 ≤ X := (abs_nonneg _).trans h0
  have hae : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  -- Lagrange interpolation at `t₀`, `t₀ + h e`, `t₀ + 2 h e`, multiplied out by `2 h²`
  have key : 2 * h ^ 2 * (c₀ + c₁ * t + c₂ * t ^ 2) =
      p0 * ((t - (t₀ + h * e)) * (t - (t₀ + 2 * h * e)))
      - 2 * (p1 * ((t - t₀) * (t - (t₀ + 2 * h * e))))
      + p2 * ((t - t₀) * (t - (t₀ + h * e))) := by
    rcases he with rfl | rfl <;> (simp only [hp0, hp1, hp2]; ring)
  set D := |t - t₀| + 2 * h with hD
  have hD0 : |t - t₀| ≤ D := by rw [hD]; linarith
  have hD1 : |t - (t₀ + h * e)| ≤ D := by
    have : t - (t₀ + h * e) = (t - t₀) + (-(h * e)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, hae, abs_of_pos hh, hD]
    linarith
  have hD2 : |t - (t₀ + 2 * h * e)| ≤ D := by
    have : t - (t₀ + 2 * h * e) = (t - t₀) + (-(2 * h * e)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, hae, abs_mul, abs_of_pos hh, hD]
    norm_num
  have hDnn : 0 ≤ D := (abs_nonneg _).trans hD0
  have hbound : 2 * h ^ 2 * |c₀ + c₁ * t + c₂ * t ^ 2| ≤ 4 * X * D ^ 2 := by
    have h2h : (0 : ℝ) < 2 * h ^ 2 := by positivity
    rw [← abs_of_pos h2h, ← abs_mul, key]
    have e0 : |p0 * ((t - (t₀ + h * e)) * (t - (t₀ + 2 * h * e)))| ≤ X * (D * D) := by
      rw [abs_mul, abs_mul]
      gcongr
    have e1 : |2 * (p1 * ((t - t₀) * (t - (t₀ + 2 * h * e))))| ≤ 2 * (X * (D * D)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
    have e2 : |p2 * ((t - t₀) * (t - (t₀ + h * e)))| ≤ X * (D * D) := by
      rw [abs_mul, abs_mul]
      gcongr
    calc |p0 * ((t - (t₀ + h * e)) * (t - (t₀ + 2 * h * e)))
          - 2 * (p1 * ((t - t₀) * (t - (t₀ + 2 * h * e))))
          + p2 * ((t - t₀) * (t - (t₀ + h * e)))|
        ≤ |p0 * ((t - (t₀ + h * e)) * (t - (t₀ + 2 * h * e)))|
          + |2 * (p1 * ((t - t₀) * (t - (t₀ + 2 * h * e))))|
          + |p2 * ((t - t₀) * (t - (t₀ + h * e)))| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ X * (D * D) + 2 * (X * (D * D)) + X * (D * D) := by gcongr
      _ = 4 * X * D ^ 2 := by ring
  have hh2 : (0 : ℝ) < h ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hh2]
  nlinarith [abs_nonneg (c₀ + c₁ * t + c₂ * t ^ 2), sq_nonneg D, mul_nonneg hX (sq_nonneg D)]

theorem affine_two_point {c₀ c₁ t₀ h e X : ℝ} (hh : 0 < h) (he : e = 1 ∨ e = -1)
    (h0 : |c₀ + c₁ * t₀| ≤ X) (h1 : |c₀ + c₁ * (t₀ + h * e)| ≤ X) (t : ℝ) :
    |c₀ + c₁ * t| ≤ 2 * X * ((|t - t₀| + h) / h) := by
  set p0 := c₀ + c₁ * t₀ with hp0
  set p1 := c₀ + c₁ * (t₀ + h * e) with hp1
  have hX : 0 ≤ X := (abs_nonneg _).trans h0
  have hae : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  -- Lagrange interpolation at `t₀`, `t₀ + h e`, multiplied out by `h e`
  have key : h * e * (c₀ + c₁ * t) = p1 * (t - t₀) - p0 * (t - (t₀ + h * e)) := by
    simp only [hp0, hp1]; ring
  set D := |t - t₀| + h with hD
  have hD0 : |t - t₀| ≤ D := by rw [hD]; linarith
  have hD1 : |t - (t₀ + h * e)| ≤ D := by
    have : t - (t₀ + h * e) = (t - t₀) + (-(h * e)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, hae, abs_of_pos hh, hD]
    linarith
  have hbound : h * |c₀ + c₁ * t| ≤ 2 * X * D := by
    have : |h * e * (c₀ + c₁ * t)| = h * |c₀ + c₁ * t| := by
      rw [abs_mul, abs_mul, hae, abs_of_pos hh, mul_one]
    rw [← this, key]
    calc |p1 * (t - t₀) - p0 * (t - (t₀ + h * e))|
        ≤ |p1 * (t - t₀)| + |p0 * (t - (t₀ + h * e))| := abs_sub _ _
      _ ≤ X * D + X * D := by
          rw [abs_mul, abs_mul]
          gcongr
      _ = 2 * X * D := by ring
  rw [← mul_div_assoc, le_div_iff₀ hh]
  linarith

/-- A test of degree at most two, bounded at three equally spaced times along a trajectory,
is bounded at every time. -/
theorem traj_three_point (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 2)
    (l : ℕ × (Fin 6 → ℝ)) {t₀ h e X : ℝ} (hh : 0 < h) (he : e = 1 ∨ e = -1)
    (hs : ∀ i : Fin 3, |MvPolynomial.eval (x l (t₀ + (i : ℕ) * h * e)) R| ≤ X) (t : ℝ) :
    |MvPolynomial.eval (x l t) R| ≤ 3 * X * ((|t - t₀| + 2 * h) / h) ^ 2 := by
  obtain ⟨c₀, c₁, c₂, hc⟩ := eval_x_quadratic R hR l
  have h0 : |c₀ + c₁ * t₀ + c₂ * t₀ ^ 2| ≤ X := by
    have hs0 := hs 0
    rw [hc] at hs0
    have e0 : t₀ + (((0 : Fin 3) : ℕ) : ℝ) * h * e = t₀ := by simp
    rwa [e0] at hs0
  have h1 : |c₀ + c₁ * (t₀ + h * e) + c₂ * (t₀ + h * e) ^ 2| ≤ X := by
    have hs1 := hs 1
    rw [hc] at hs1
    have e1 : t₀ + (((1 : Fin 3) : ℕ) : ℝ) * h * e = t₀ + h * e := by simp
    rwa [e1] at hs1
  have h2 : |c₀ + c₁ * (t₀ + 2 * h * e) + c₂ * (t₀ + 2 * h * e) ^ 2| ≤ X := by
    have hs2 := hs 2
    rw [hc] at hs2
    have e2 : t₀ + (((2 : Fin 3) : ℕ) : ℝ) * h * e = t₀ + 2 * h * e := by simp
    rwa [e2] at hs2
  rw [hc]
  exact quad_three_point hh he h0 h1 h2 t

/-- A test of degree at most one, bounded at two times along a trajectory, is bounded at
every time. -/
theorem traj_two_point (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 1)
    (l : ℕ × (Fin 6 → ℝ)) {t₀ h e X : ℝ} (hh : 0 < h) (he : e = 1 ∨ e = -1)
    (hs : ∀ i : Fin 2, |MvPolynomial.eval (x l (t₀ + (i : ℕ) * h * e)) R| ≤ X) (t : ℝ) :
    |MvPolynomial.eval (x l t) R| ≤ 2 * X * ((|t - t₀| + h) / h) := by
  obtain ⟨c₀, c₁, hc⟩ := eval_x_affine R hR l
  have h0 : |c₀ + c₁ * t₀| ≤ X := by
    have hs0 := hs 0
    rw [hc] at hs0
    have e0 : t₀ + (((0 : Fin 2) : ℕ) : ℝ) * h * e = t₀ := by simp
    rwa [e0] at hs0
  have h1 : |c₀ + c₁ * (t₀ + h * e)| ≤ X := by
    have hs1 := hs 1
    rw [hc] at hs1
    have e1 : t₀ + (((1 : Fin 2) : ℕ) : ℝ) * h * e = t₀ + h * e := by simp
    rwa [e1] at hs1
  rw [hc]
  exact affine_two_point hh he h0 h1 t

end Submission.Obl.k4_matched_pair_representative_realization
