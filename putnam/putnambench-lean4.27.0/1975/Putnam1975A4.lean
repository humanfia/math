import Mathlib

open Complex

noncomputable abbrev putnam_1975_a4_solution : ℕ → Polynomial ℤ :=
  fun m => ∑ j ∈ Finset.range ((m - 1) / 2), Polynomial.X ^ (2 * j + 1)

private lemma putnam_1975_a4_odd_sum_mul {θ : ℂ} {r : ℕ}
    (hpow : θ ^ (2 * r + 1) = -1) (hplus : 1 + θ ≠ 0) :
    (1 - θ) * (∑ j ∈ Finset.range r, θ ^ (2 * j + 1)) = 1 := by
  let G : ℂ := ∑ j ∈ Finset.range r, (θ ^ 2) ^ j
  have hsum : (∑ j ∈ Finset.range r, θ ^ (2 * j + 1)) = θ * G := by
    dsimp [G]
    calc
      (∑ j ∈ Finset.range r, θ ^ (2 * j + 1)) =
          ∑ j ∈ Finset.range r, θ * (θ ^ 2) ^ j := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        ring_nf
      _ = θ * ∑ j ∈ Finset.range r, (θ ^ 2) ^ j := by
        rw [Finset.mul_sum]
  have hgeom : G * (1 - θ ^ 2) = 1 - (θ ^ 2) ^ r := by
    simpa [G] using (geom_sum_mul_neg (θ ^ 2) r)
  apply (mul_left_inj' hplus).mp
  calc
    ((1 - θ) * (∑ j ∈ Finset.range r, θ ^ (2 * j + 1))) * (1 + θ)
        = ((1 - θ) * (θ * G)) * (1 + θ) := by rw [hsum]
    _ = θ * (G * (1 - θ ^ 2)) := by ring
    _ = θ * (1 - (θ ^ 2) ^ r) := by rw [hgeom]
    _ = θ - θ ^ (2 * r + 1) := by ring_nf
    _ = 1 * (1 + θ) := by rw [hpow]; ring
/--
Let $n = 2m$, where $m$ is an odd integer greater than 1. Let $\theta = e^{2\pi i/n}$. Expression $(1 - \theta)^{-1}$ explicitly as a polynomial in $\theta$ \[ a_k \theta^k  + a_{k-1}\theta^{k-1} + \dots + a_1\theta + a_0\], with integer coefficients $a_i$.
-/
theorem putnam_1975_a4
(m : ℕ)
(hm : Odd m ∧ m > 1)
(θ : ℂ)
(hθ : θ = cexp (2 * Real.pi * I / (2 * m)))
: 1/(1 - θ) = Polynomial.aeval θ (putnam_1975_a4_solution m) :=
by
  rcases hm.1 with ⟨r, hr⟩
  have hdiv : (m - 1) / 2 = r := by omega
  have htwom_ne : 2 * m ≠ 0 := by omega
  have hζ : IsPrimitiveRoot θ (2 * m) := by
    rw [hθ]
    convert Complex.isPrimitiveRoot_exp (2 * m) htwom_ne using 2
    norm_num
  have hm_ne : m ≠ 0 := by omega
  have hm_lt : m < 2 * m := by omega
  have hθm_ne_one : θ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm_ne hm_lt
  have hθm_sq : (θ ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = 2 * m by omega, hζ.pow_eq_one]
  have hθm : θ ^ m = -1 := (sq_eq_one_iff.mp hθm_sq).resolve_left hθm_ne_one
  have hpow_r : θ ^ (2 * r + 1) = -1 := by
    simpa [hr] using hθm
  have hθ_ne_neg_one : θ ≠ -1 := by
    intro hneg
    have hdiv2 : 2 * m ∣ 2 := hζ.dvd_of_pow_eq_one 2 (by simp [hneg])
    have hle : 2 * m ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv2
    omega
  have hplus : 1 + θ ≠ 0 := by
    intro hzero
    exact hθ_ne_neg_one (eq_neg_of_add_eq_zero_right hzero)
  have hden : 1 - θ ≠ 0 := by
    intro hzero
    have hθ_ne_one : θ ≠ 1 := hζ.ne_one (by omega)
    exact hθ_ne_one (sub_eq_zero.mp hzero).symm
  have hprod : (1 - θ) * (∑ j ∈ Finset.range r, θ ^ (2 * j + 1)) = 1 :=
    putnam_1975_a4_odd_sum_mul hpow_r hplus
  have haeval : Polynomial.aeval θ (putnam_1975_a4_solution m) =
      ∑ j ∈ Finset.range r, θ ^ (2 * j + 1) := by
    simp [putnam_1975_a4_solution, hdiv]
  rw [haeval, div_eq_iff hden, mul_comm]
  exact hprod.symm
