import Mathlib

open Filter Set
open scoped Topology

private lemma taylorWithinEval_eq_zero_of_eventuallyEq_zero
    {f : ℝ → ℝ} {s : Set ℝ} {x₀ x : ℝ}
    (hfg : f =ᶠ[𝓝[s] x₀] fun _ => (0 : ℝ)) (hx₀ : f x₀ = 0) :
    ∀ n : ℕ, taylorWithinEval f n s x₀ x = 0 := by
  intro n
  induction n with
  | zero =>
      rw [taylor_within_zero_eval, hx₀]
  | succ n ih =>
      rw [taylorWithinEval_succ, ih]
      have hder_eq :
          iteratedDerivWithin (n + 1) f s x₀ =
            iteratedDerivWithin (n + 1) (fun _ : ℝ => (0 : ℝ)) s x₀ :=
        hfg.iteratedDerivWithin_eq hx₀
      have hder : iteratedDerivWithin (n + 1) f s x₀ = 0 := by
        simpa [iteratedDerivWithin_const] using hder_eq
      simp [hder]

private lemma taylorWithinEval_nonneg_of_nonneg_derivs
    {f : ℝ → ℝ} {s : Set ℝ} {x₀ x : ℝ} (hx : x₀ ≤ x)
    (hder : ∀ k : ℕ, 0 ≤ iteratedDerivWithin k f s x₀) :
    ∀ n : ℕ, 0 ≤ taylorWithinEval f n s x₀ x := by
  intro n
  rw [taylor_within_apply]
  refine Finset.sum_nonneg fun k _ => ?_
  have hcoef : 0 ≤ (k.factorial : ℝ)⁻¹ * (x - x₀) ^ k := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (sub_nonneg.mpr hx) _)
  simpa [smul_eq_mul] using mul_nonneg hcoef (hder k)

private lemma taylor_last_term_le_of_nonneg_derivs
    {f : ℝ → ℝ} {s : Set ℝ} {x₀ x : ℝ} (hx : x₀ ≤ x)
    (hder : ∀ k : ℕ, 0 ≤ iteratedDerivWithin k f s x₀) (n : ℕ) :
    ((((n + 1).factorial : ℝ)⁻¹ * (x - x₀) ^ (n + 1)) *
        iteratedDerivWithin (n + 1) f s x₀) ≤
      taylorWithinEval f (n + 1) s x₀ x := by
  rw [taylorWithinEval_succ]
  have hprev := taylorWithinEval_nonneg_of_nonneg_derivs (f := f) (s := s) hx hder n
  have hle :
      ((((n + 1).factorial : ℝ)⁻¹ * (x - x₀) ^ (n + 1)) *
          iteratedDerivWithin (n + 1) f s x₀) ≤
        taylorWithinEval f n s x₀ x +
          ((((n + 1).factorial : ℝ)⁻¹ * (x - x₀) ^ (n + 1)) *
            iteratedDerivWithin (n + 1) f s x₀) :=
    le_add_of_nonneg_left hprev
  simpa [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, smul_eq_mul,
    mul_assoc, mul_left_comm, mul_comm] using hle

/--
Let $f: \mathbb{R} \to \mathbb{R}$ be an infinitely differentiable function satisfying $f(0) = 0$, $f(1)= 1$, and $f(x) \geq 0$ for all $x \in \mathbb{R}$. Show that there exist a positive integer $n$ and a real number $x$ such that $f^{(n)}(x) < 0$.
-/
theorem putnam_2018_a5
(f : ℝ → ℝ)
(h0 : f 0 = 0)
(h1 : f 1 = 1)
(hpos : ∀ x : ℝ, f x ≥ 0)
(hf : ContDiff ℝ ⊤ f)
: ∃ n > 0, ∃ x : ℝ, iteratedDeriv n f x < 0 :=
by
  by_contra hnone
  have hnonneg : ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 ≤ iteratedDeriv n f x := by
    intro n hn x
    exact le_of_not_gt fun hneg => hnone ⟨n, hn, x, hneg⟩

  have hmono_f : Monotone f := by
    refine monotone_of_deriv_nonneg (hf.differentiable (by simp)) ?_
    intro x
    simpa [iteratedDeriv_one] using hnonneg 1 (by norm_num) x

  have hzero_left : ∀ x : ℝ, x ≤ 0 → f x = 0 := by
    intro x hx
    have hx0 : f x ≤ f 0 := hmono_f hx
    rw [h0] at hx0
    exact le_antisymm hx0 (hpos x)

  have hneg_base : f (-1) = 0 := hzero_left (-1) (by norm_num)
  have hzero_near_neg :
      f =ᶠ[𝓝[Icc (-1 : ℝ) 1] (-1)] fun _ => (0 : ℝ) := by
    filter_upwards
      [nhdsWithin_le_nhds
        ((isOpen_Iio : IsOpen (Iio (0 : ℝ))).mem_nhds
          (by norm_num : (-1 : ℝ) < 0))]
      with y hy
    exact hzero_left y (le_of_lt hy)

  have htaylor_neg_zero :
      ∀ n : ℕ, taylorWithinEval f n (Icc (-1 : ℝ) 1) (-1) 1 = 0 :=
    taylorWithinEval_eq_zero_of_eventuallyEq_zero hzero_near_neg hneg_base

  have hmono_deriv : ∀ m : ℕ, Monotone (iteratedDeriv m f) := by
    intro m
    refine monotone_of_deriv_nonneg (hf.differentiable_iteratedDeriv m (by simp)) ?_
    intro x
    simpa [← iteratedDeriv_succ] using hnonneg (m + 1) (Nat.succ_pos m) x

  have hwithin_one :
      ∀ k : ℕ,
        iteratedDerivWithin k f (Icc (1 : ℝ) 5) 1 = iteratedDeriv k f 1 := by
    intro k
    exact iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 5))
      ((hf.contDiffAt : ContDiffAt ℝ ⊤ f 1).of_le (by simp))
      (by norm_num : (1 : ℝ) ∈ Icc (1 : ℝ) 5)

  have hder_one_nonneg :
      ∀ k : ℕ, 0 ≤ iteratedDerivWithin k f (Icc (1 : ℝ) 5) 1 := by
    intro k
    rw [hwithin_one k]
    cases k with
    | zero =>
        simp [iteratedDeriv_zero, h1]
    | succ k =>
        exact hnonneg (k + 1) (Nat.succ_pos k) 1

  have hpoly_le_five :
      ∀ m : ℕ, taylorWithinEval f m (Icc (1 : ℝ) 5) 1 5 ≤ f 5 := by
    intro m
    obtain ⟨c, hc, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := f) (x := 5) (x₀ := 1) (n := m)
        (by norm_num : (1 : ℝ) ≠ 5)
        ((hf.contDiffOn : ContDiffOn ℝ ⊤ f (uIcc (1 : ℝ) 5)).of_le (by simp))
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] at hrem
    rw [uIoo_of_lt (by norm_num : (1 : ℝ) < 5)] at hc
    have hrem_nonneg :
        0 ≤ iteratedDeriv (m + 1) f c * (5 - 1) ^ (m + 1) /
          ((m + 1).factorial : ℝ) := by
      exact div_nonneg
        (mul_nonneg (hnonneg (m + 1) (Nat.succ_pos m) c)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 - 1) _))
        (le_of_lt (by positivity))
    nlinarith

  have hterm_one_le_five :
      ∀ n : ℕ,
        ((((n + 1).factorial : ℝ)⁻¹ * (5 - 1) ^ (n + 1)) *
            iteratedDeriv (n + 1) f 1) ≤ f 5 := by
    intro n
    have hlast :=
      taylor_last_term_le_of_nonneg_derivs
        (f := f) (s := Icc (1 : ℝ) 5) (x₀ := 1) (x := 5)
        (by norm_num : (1 : ℝ) ≤ 5) hder_one_nonneg n
    have hlast' :
        ((((n + 1).factorial : ℝ)⁻¹ * (5 - 1) ^ (n + 1)) *
            iteratedDeriv (n + 1) f 1) ≤
          taylorWithinEval f (n + 1) (Icc (1 : ℝ) 5) 1 5 := by
      simpa [hwithin_one (n + 1)] using hlast
    exact hlast'.trans (hpoly_le_five (n + 1))

  have hbound :
      ∀ n : ℕ, f 1 ≤ f 5 * ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨c, hc, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := f) (x := 1) (x₀ := (-1)) (n := n)
        (by norm_num : (-1 : ℝ) ≠ 1)
        ((hf.contDiffOn : ContDiffOn ℝ ⊤ f (uIcc (-1 : ℝ) 1)).of_le (by simp))
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hrem
    rw [uIoo_of_lt (by norm_num : (-1 : ℝ) < 1)] at hc
    have hfirst_eq :
        f 1 =
          iteratedDeriv (n + 1) f c * (1 - (-1)) ^ (n + 1) /
            ((n + 1).factorial : ℝ) := by
      have ht0 := htaylor_neg_zero n
      nlinarith
    have hc_le_one : c ≤ 1 := le_of_lt hc.2
    have hDc_le : iteratedDeriv (n + 1) f c ≤ iteratedDeriv (n + 1) f 1 :=
      hmono_deriv (n + 1) hc_le_one
    have hfactor_nonneg :
        0 ≤ (1 - (-1 : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (-1 : ℝ)) _)
        (le_of_lt (by positivity))
    have hfirst_le :
        f 1 ≤
          iteratedDeriv (n + 1) f 1 * (1 - (-1)) ^ (n + 1) /
            ((n + 1).factorial : ℝ) := by
      rw [hfirst_eq]
      simpa [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_right hDc_le hfactor_nonneg
    have hscaled :=
      mul_le_mul_of_nonneg_right (hterm_one_le_five n)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) (n + 1))
    have hscale_eq :
        ((((n + 1).factorial : ℝ)⁻¹ * (5 - 1) ^ (n + 1)) *
              iteratedDeriv (n + 1) f 1) * ((1 / 2 : ℝ) ^ (n + 1)) =
          iteratedDeriv (n + 1) f 1 * (1 - (-1)) ^ (n + 1) /
            ((n + 1).factorial : ℝ) := by
      field_simp [div_eq_mul_inv]
      norm_num only [sub_neg_eq_add, sub_self, one_div, inv_eq_one_div]
      have hp : (4 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1)) = 2 ^ (n + 1) := by
        rw [← mul_pow]
        norm_num
      calc
        (4 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f 1 *
            ((1 / 2 : ℝ) ^ (n + 1)) =
            iteratedDeriv (n + 1) f 1 *
              ((4 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1))) := by ring
        _ = iteratedDeriv (n + 1) f 1 * 2 ^ (n + 1) := by rw [hp]
    calc
      f 1 ≤
          iteratedDeriv (n + 1) f 1 * (1 - (-1)) ^ (n + 1) /
            ((n + 1).factorial : ℝ) := hfirst_le
      _ = ((((n + 1).factorial : ℝ)⁻¹ * (5 - 1) ^ (n + 1)) *
              iteratedDeriv (n + 1) f 1) * ((1 / 2 : ℝ) ^ (n + 1)) := hscale_eq.symm
      _ ≤ f 5 * ((1 / 2 : ℝ) ^ (n + 1)) := hscaled

  have hgeom :
      Tendsto (fun n : ℕ => f 5 * ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
    have hpow :
        Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.mul hpow

  have hf1_le_zero : f 1 ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hgeom hbound
  nlinarith [h1, hf1_le_zero]
