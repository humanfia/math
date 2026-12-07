import Mathlib

open Topology Filter Set

private lemma putnam_2000_b4_fixed_neg_half
    (f : ℝ → ℝ)
    (hf : ∀ x, f (2 * x ^ 2 - 1) = 2 * x * f x) :
    f (-1 / 2) = 0 := by
  have h := hf (-1 / 2)
  norm_num at h
  linarith

private lemma putnam_2000_b4_two_step
    (f : ℝ → ℝ)
    (hf : ∀ x, f (2 * x ^ 2 - 1) = 2 * x * f x)
    (t : ℝ) :
    f (Real.cos (4 * t)) =
      4 * Real.cos t * Real.cos (2 * t) * f (Real.cos t) := by
  have h1 : f (Real.cos (2 * t)) = 2 * Real.cos t * f (Real.cos t) := by
    simpa [Real.cos_two_mul, sq] using hf (Real.cos t)
  have h2 : f (Real.cos (4 * t)) =
      2 * Real.cos (2 * t) * f (Real.cos (2 * t)) := by
    calc
      f (Real.cos (4 * t)) = f (2 * Real.cos (2 * t) ^ 2 - 1) := by
        rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
      _ = 2 * Real.cos (2 * t) * f (Real.cos (2 * t)) := hf (Real.cos (2 * t))
  rw [h2, h1]
  ring

private lemma putnam_2000_b4_two_step_sine
    (f : ℝ → ℝ)
    (hf : ∀ x, f (2 * x ^ 2 - 1) = 2 * x * f x)
    {u v : ℝ}
    (huv : 4 * v = u + 2 * Real.pi)
    (hsinv : Real.sin v ≠ 0) :
    f (Real.cos u) = (Real.sin u / Real.sin v) * f (Real.cos v) := by
  have hsin4 :
      Real.sin (4 * v) = 4 * Real.sin v * Real.cos v * Real.cos (2 * v) := by
    calc
      Real.sin (4 * v) = Real.sin (2 * (2 * v)) := by ring_nf
      _ = 2 * Real.sin (2 * v) * Real.cos (2 * v) := by
        rw [Real.sin_two_mul]
      _ = 2 * (2 * Real.sin v * Real.cos v) * Real.cos (2 * v) := by
        rw [Real.sin_two_mul]
      _ = 4 * Real.sin v * Real.cos v * Real.cos (2 * v) := by ring
  have hsin_period : Real.sin (4 * v) = Real.sin u := by
    rw [huv, Real.sin_add_two_pi]
  have hcos_period : Real.cos (4 * v) = Real.cos u := by
    rw [huv, Real.cos_add_two_pi]
  have hcoef :
      4 * Real.cos v * Real.cos (2 * v) = Real.sin u / Real.sin v := by
    calc
      4 * Real.cos v * Real.cos (2 * v)
          = (4 * Real.sin v * Real.cos v * Real.cos (2 * v)) / Real.sin v := by
            field_simp [hsinv]
      _ = Real.sin (4 * v) / Real.sin v := by rw [hsin4]
      _ = Real.sin u / Real.sin v := by rw [hsin_period]
  calc
    f (Real.cos u) = f (Real.cos (4 * v)) := by rw [hcos_period]
    _ = 4 * Real.cos v * Real.cos (2 * v) * f (Real.cos v) :=
      putnam_2000_b4_two_step f hf v
    _ = (Real.sin u / Real.sin v) * f (Real.cos v) := by rw [hcoef]

private lemma putnam_2000_b4_cos_zero
    (f : ℝ → ℝ)
    (hfcont : Continuous f)
    (hf : ∀ x, f (2 * x ^ 2 - 1) = 2 * x * f x)
    (θ : ℝ)
    (hθ : θ ∈ Icc 0 Real.pi) :
    f (Real.cos θ) = 0 := by
  by_cases hθ0 : θ = 0
  · have h1 : f 1 = 0 := by
      have h := hf 1
      norm_num at h
      linarith
    simpa [hθ0] using h1
  by_cases hθπ : θ = Real.pi
  · have hm1 : f (-1) = 0 := by
      have h := hf 0
      norm_num at h
      exact h
    simpa [hθπ] using hm1
  have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
  have hθlt : θ < Real.pi := lt_of_le_of_ne hθ.2 hθπ
  let a : ℝ := 2 * Real.pi / 3
  let ψ : ℕ → ℝ := fun n ↦ a + (θ - a) * ((1 / 4 : ℝ) ^ n)
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have ha_lt : a < Real.pi := by
    dsimp [a]
    nlinarith [Real.pi_pos]
  have hψ0 : ψ 0 = θ := by
    dsimp [ψ]
    ring
  have hψstep : ∀ n : ℕ, 4 * ψ (n + 1) = ψ n + 2 * Real.pi := by
    intro n
    dsimp [ψ, a]
    rw [pow_succ]
    ring
  have hψ_bounds : ∀ n : ℕ, 0 < ψ n ∧ ψ n < Real.pi := by
    intro n
    let r : ℝ := (1 / 4 : ℝ) ^ n
    have hr_pos : 0 < r := by
      dsimp [r]
      positivity
    have hr_le_one : r ≤ 1 := by
      dsimp [r]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hrepr : ψ n = r * θ + (1 - r) * a := by
      dsimp [ψ, r]
      ring
    constructor
    · rw [hrepr]
      have hleft : 0 < r * θ := mul_pos hr_pos hθpos
      have hright : 0 ≤ (1 - r) * a := mul_nonneg (sub_nonneg.mpr hr_le_one) ha_pos.le
      nlinarith
    · rw [hrepr]
      have hleft : r * θ < r * Real.pi := mul_lt_mul_of_pos_left hθlt hr_pos
      have hright : (1 - r) * a ≤ (1 - r) * Real.pi :=
        mul_le_mul_of_nonneg_left ha_lt.le (sub_nonneg.mpr hr_le_one)
      nlinarith
  have hsin_ne : ∀ n : ℕ, Real.sin (ψ n) ≠ 0 := by
    intro n
    exact (Real.sin_pos_of_pos_of_lt_pi (hψ_bounds n).1 (hψ_bounds n).2).ne'
  have hiter : ∀ n : ℕ,
      f (Real.cos θ) =
        (Real.sin θ / Real.sin (ψ n)) * f (Real.cos (ψ n)) := by
    intro n
    induction n with
    | zero =>
        rw [hψ0]
        have hsθ : Real.sin θ ≠ 0 := by
          simpa [hψ0] using hsin_ne 0
        field_simp [hsθ]
    | succ n ih =>
        have hstep :=
          putnam_2000_b4_two_step_sine f hf
            (u := ψ n) (v := ψ (n + 1)) (hψstep n) (hsin_ne (n + 1))
        calc
          f (Real.cos θ)
              = (Real.sin θ / Real.sin (ψ n)) * f (Real.cos (ψ n)) := ih
          _ = (Real.sin θ / Real.sin (ψ n)) *
                ((Real.sin (ψ n) / Real.sin (ψ (n + 1))) *
                  f (Real.cos (ψ (n + 1)))) := by rw [hstep]
          _ = (Real.sin θ / Real.sin (ψ (n + 1))) *
                f (Real.cos (ψ (n + 1))) := by
            field_simp [hsin_ne n, hsin_ne (n + 1)]
  have hcosa : Real.cos a = -1 / 2 := by
    dsimp [a]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hfa : f (Real.cos a) = 0 := by
    simpa [hcosa] using putnam_2000_b4_fixed_neg_half f hf
  have hsina_ne : Real.sin a ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt).ne'
  have hpow :
      Tendsto (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hψlim : Tendsto ψ atTop (𝓝 a) := by
    simpa [ψ] using tendsto_const_nhds.add ((Filter.Tendsto.const_mul (θ - a)) hpow)
  have hsinlim :
      Tendsto (fun n : ℕ ↦ Real.sin (ψ n)) atTop (𝓝 (Real.sin a)) :=
    (Real.continuous_sin.tendsto a).comp hψlim
  have hquotlim :
      Tendsto (fun n : ℕ ↦ Real.sin θ / Real.sin (ψ n)) atTop
        (𝓝 (Real.sin θ / Real.sin a)) :=
    tendsto_const_nhds.div hsinlim hsina_ne
  have hcoslim :
      Tendsto (fun n : ℕ ↦ Real.cos (ψ n)) atTop (𝓝 (Real.cos a)) :=
    (Real.continuous_cos.tendsto a).comp hψlim
  have hflim :
      Tendsto (fun n : ℕ ↦ f (Real.cos (ψ n))) atTop (𝓝 (f (Real.cos a))) :=
    (hfcont.tendsto (Real.cos a)).comp hcoslim
  have hprodlim :
      Tendsto
        (fun n : ℕ ↦ (Real.sin θ / Real.sin (ψ n)) * f (Real.cos (ψ n)))
        atTop (𝓝 0) := by
    simpa [hfa] using hquotlim.mul hflim
  have hconstlim :
      Tendsto
        (fun n : ℕ ↦ (Real.sin θ / Real.sin (ψ n)) * f (Real.cos (ψ n)))
        atTop (𝓝 (f (Real.cos θ))) := by
    have hseq :
        (fun n : ℕ ↦ (Real.sin θ / Real.sin (ψ n)) * f (Real.cos (ψ n))) =
          fun _ : ℕ ↦ f (Real.cos θ) := by
      funext n
      exact (hiter n).symm
    simp [hseq]
  exact tendsto_nhds_unique hconstlim hprodlim

/--
Let $f(x)$ be a continuous function such that $f(2x^2-1)=2xf(x)$ for all $x$.  Show that $f(x)=0$ for $-1\leq x\leq 1$.
-/
theorem putnam_2000_b4
(f : ℝ → ℝ)
(hfcont : Continuous f)
(hf : ∀ x, f (2 * x ^ 2 - 1) = 2 * x * f x)
: ∀ x, x ∈ Icc (-1) 1 → f x = 0 :=
by
  intro x hx
  rcases Real.surjOn_cos hx with ⟨θ, hθ, rfl⟩
  exact putnam_2000_b4_cos_zero f hfcont hf θ hθ
