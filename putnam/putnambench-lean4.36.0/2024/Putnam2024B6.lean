import Mathlib

open scoped Real
open scoped Topology
open scoped ComplexConjugate

open Real Complex Filter Topology

noncomputable def putnam_2024_b6_thetaBound : ℝ :=
  ∑' n : ℤ, rexp (-π * (π * (n : ℝ) ^ 2))

private lemma putnam_2024_b6_summable_thetaBound_terms :
    Summable fun n : ℤ => rexp (-π * (π * (n : ℝ) ^ 2)) := by
  simpa [mul_assoc] using (summable_pow_mul_jacobiTheta₂_term_bound 0 pi_pos 0)

private lemma putnam_2024_b6_theta_norm_bound {r t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖jacobiTheta₂ ((-r : ℝ) : ℂ) (Complex.I * ((π / t : ℝ) : ℂ))‖ ≤
      putnam_2024_b6_thetaBound := by
  have hτ : 0 < (Complex.I * ((π / t : ℝ) : ℂ)).im := by
    simp [div_pos pi_pos ht0]
  have hsumm : Summable (fun n : ℤ => jacobiTheta₂_term n ((-r : ℝ) : ℂ)
      (Complex.I * ((π / t : ℝ) : ℂ))) := by
    exact (summable_jacobiTheta₂_term_iff _ _).2 hτ
  calc
    ‖jacobiTheta₂ ((-r : ℝ) : ℂ) (Complex.I * ((π / t : ℝ) : ℂ))‖
        = ‖∑' n : ℤ, jacobiTheta₂_term n ((-r : ℝ) : ℂ)
            (Complex.I * ((π / t : ℝ) : ℂ))‖ := rfl
    _ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n ((-r : ℝ) : ℂ)
            (Complex.I * ((π / t : ℝ) : ℂ))‖ := norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ putnam_2024_b6_thetaBound := by
      unfold putnam_2024_b6_thetaBound
      refine Summable.tsum_le_tsum (fun n => ?_) hsumm.norm
        putnam_2024_b6_summable_thetaBound_terms
      have hz : |((( -r : ℝ) : ℂ).im)| ≤ (0 : ℝ) := by simp
      have him_eq : (Complex.I * ((π / t : ℝ) : ℂ)).im = π / t := by simp
      have him : π ≤ (Complex.I * ((π / t : ℝ) : ℂ)).im := by
        rw [him_eq]
        rw [le_div_iff₀ ht0]
        nlinarith [pi_pos, ht1]
      have h := norm_jacobiTheta₂_term_le (S := 0) (T := π) pi_pos
        (z := ((-r : ℝ) : ℂ)) (τ := Complex.I * ((π / t : ℝ) : ℂ)) hz him n
      simpa [mul_assoc] using h

noncomputable def putnam_2024_b6_shiftedGaussInt (t r : ℝ) : ℝ :=
  ∑' n : ℤ, rexp (-t * ((n : ℝ) - r) ^ 2)

private lemma putnam_2024_b6_shifted_gauss_complex_eq (t r : ℝ) :
    ((putnam_2024_b6_shiftedGaussInt t r : ℝ) : ℂ) =
      ((rexp (-t * r ^ 2) : ℝ) : ℂ) *
        jacobiTheta₂ (-(Complex.I * (((t * r / π : ℝ) : ℂ))))
          (Complex.I * (((t / π : ℝ) : ℂ))) := by
  unfold putnam_2024_b6_shiftedGaussInt jacobiTheta₂ jacobiTheta₂_term
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  norm_num
  field_simp [pi_ne_zero]
  ring

private lemma putnam_2024_b6_summable_shiftedGaussInt_terms {t r : ℝ} (ht0 : 0 < t) :
    Summable fun n : ℤ => rexp (-t * ((n : ℝ) - r) ^ 2) := by
  let z : ℂ := -(Complex.I * (((t * r / π : ℝ) : ℂ)))
  let τ : ℂ := Complex.I * (((t / π : ℝ) : ℂ))
  have hτ : 0 < τ.im := by
    simp [τ, div_pos ht0 pi_pos]
  have hs : Summable fun n : ℤ => jacobiTheta₂_term n z τ :=
    (summable_jacobiTheta₂_term_iff z τ).2 hτ
  have hs' : Summable fun n : ℤ =>
      ((rexp (-t * r ^ 2) : ℝ) : ℂ) * jacobiTheta₂_term n z τ :=
    hs.mul_left _
  rw [← Complex.summable_ofReal]
  refine hs'.congr (fun n => ?_)
  simp only [z, τ, jacobiTheta₂_term]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  norm_num
  field_simp [pi_ne_zero]
  ring

private lemma putnam_2024_b6_theta_factor_norm {t : ℝ} (ht0 : 0 < t) :
    ‖(1 : ℂ) / ((-Complex.I) * (Complex.I * (((t / π : ℝ) : ℂ)))) ^ (1 / 2 : ℂ)‖ =
      (π / t) ^ (1 / 2 : ℝ) := by
  have hbase : (-Complex.I) * (Complex.I * (((t / π : ℝ) : ℂ))) =
      (((t / π : ℝ) : ℂ)) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]
    simp
  rw [hbase]
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos ht0 pi_pos)]
  simp only [one_div]
  norm_num
  have htp_nonneg : 0 ≤ t / π := (div_pos ht0 pi_pos).le
  rw [← Real.inv_rpow htp_nonneg (1 / 2 : ℝ)]
  congr 1
  field_simp [ht0.ne', pi_ne_zero]

private lemma putnam_2024_b6_theta_exp_cancel (t r : ℝ) :
    ‖(((rexp (-t * r ^ 2) : ℝ) : ℂ))‖ *
      ‖cexp (-↑π * Complex.I * (-(Complex.I * (((t * r / π : ℝ) : ℂ)))) ^ 2 /
          (Complex.I * (((t / π : ℝ) : ℂ))))‖ = 1 := by
  rw [Complex.norm_exp]
  have hnorm : ‖(((rexp (-t * r ^ 2) : ℝ) : ℂ))‖ = rexp (-t * r ^ 2) := by
    rw [Complex.ofReal_exp, Complex.norm_exp]
    congr 1
  rw [hnorm]
  rw [← Real.exp_add]
  ring_nf
  rw [Complex.I_pow_three, Complex.inv_I]
  norm_num
  have hre : (((t : ℂ) * (r : ℂ) * (((π : ℝ) : ℂ)⁻¹)) ^ 2).re =
      (t * r * π⁻¹) ^ 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre]
  field_simp [pi_ne_zero]
  ring

private lemma putnam_2024_b6_shiftedGaussInt_le {t r : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    putnam_2024_b6_shiftedGaussInt t r ≤
      putnam_2024_b6_thetaBound * (π / t) ^ (1 / 2 : ℝ) := by
  let z : ℂ := -(Complex.I * (((t * r / π : ℝ) : ℂ)))
  let τ : ℂ := Complex.I * (((t / π : ℝ) : ℂ))
  have hnonneg : 0 ≤ putnam_2024_b6_shiftedGaussInt t r := by
    unfold putnam_2024_b6_shiftedGaussInt
    exact tsum_nonneg fun n => by positivity
  calc
    putnam_2024_b6_shiftedGaussInt t r =
        ‖((putnam_2024_b6_shiftedGaussInt t r : ℝ) : ℂ)‖ := by
      rw [show ‖((putnam_2024_b6_shiftedGaussInt t r : ℝ) : ℂ)‖ =
          ‖putnam_2024_b6_shiftedGaussInt t r‖ by simp]
      exact (Real.norm_of_nonneg hnonneg).symm
    _ = ‖(((rexp (-t * r ^ 2) : ℝ) : ℂ) * jacobiTheta₂ z τ)‖ := by
      simpa [z, τ] using congrArg norm (putnam_2024_b6_shifted_gauss_complex_eq t r)
    _ = ‖(((rexp (-t * r ^ 2) : ℝ) : ℂ) *
          ((1 / ((-Complex.I) * τ) ^ (1 / 2 : ℂ)) *
            cexp (-π * Complex.I * z ^ 2 / τ) *
              jacobiTheta₂ (z / τ) (-1 / τ)))‖ := by
      rw [jacobiTheta₂_functional_equation z τ]
    _ = ‖(((rexp (-t * r ^ 2) : ℝ) : ℂ))‖ *
          ‖cexp (-π * Complex.I * z ^ 2 / τ)‖ *
          ‖(1 / ((-Complex.I) * τ) ^ (1 / 2 : ℂ))‖ *
          ‖jacobiTheta₂ (z / τ) (-1 / τ)‖ := by
      simp only [norm_mul]
      ring
    _ = (π / t) ^ (1 / 2 : ℝ) *
          ‖jacobiTheta₂ (((-r : ℝ) : ℂ))
              (Complex.I * (((π / t : ℝ) : ℂ)))‖ := by
      simp only [z, τ]
      rw [putnam_2024_b6_theta_exp_cancel t r, putnam_2024_b6_theta_factor_norm ht0]
      have hzarg :
          -(Complex.I * ↑(t * r / π)) / (Complex.I * ↑(t / π)) = ((-r : ℝ) : ℂ) := by
        field_simp [ht0.ne', pi_ne_zero, Complex.I_ne_zero]
        push_cast
        ring
      have htarg :
          -1 / (Complex.I * ↑(t / π)) = Complex.I * ↑(π / t : ℝ) := by
        field_simp [ht0.ne', pi_ne_zero, Complex.I_ne_zero]
        rw [Complex.I_sq]
        norm_num
        field_simp [ht0.ne', pi_ne_zero]
      rw [hzarg, htarg]
      ring
    _ ≤ putnam_2024_b6_thetaBound * (π / t) ^ (1 / 2 : ℝ) := by
      have hpow_nonneg : 0 ≤ (π / t) ^ (1 / 2 : ℝ) := by positivity
      have htheta := putnam_2024_b6_theta_norm_bound (r := r) (t := t) ht0 ht1
      nlinarith [mul_le_mul_of_nonneg_left htheta hpow_nonneg]

noncomputable def putnam_2024_b6_shiftedGaussNat (t r : ℝ) : ℝ :=
  ∑' n : ℕ, rexp (-t * (((n + 1 : ℕ) : ℝ) - r) ^ 2)

private lemma putnam_2024_b6_shiftedGaussNat_le_int {t r : ℝ} (ht0 : 0 < t) :
    putnam_2024_b6_shiftedGaussNat t r ≤ putnam_2024_b6_shiftedGaussInt t r := by
  unfold putnam_2024_b6_shiftedGaussNat putnam_2024_b6_shiftedGaussInt
  let f : ℤ → ℝ := fun n => rexp (-t * ((n : ℝ) - r) ^ 2)
  have hf : Summable f := by
    simpa [f] using putnam_2024_b6_summable_shiftedGaussInt_terms (t := t) (r := r) ht0
  have hn : ∀ n, 0 ≤ f n := fun n => by positivity
  let i : ℕ → ℤ := fun n => (n + 1 : ℕ)
  have hi : Function.Injective i := by
    intro m n hmn
    exact Nat.succ.inj (Int.ofNat_inj.mp hmn)
  have h := tsum_comp_le_tsum_of_inj (f := f) hf hn hi
  simpa [f, i, Function.comp_def] using h

private lemma putnam_2024_b6_summable_shiftedGaussNat_terms {t r : ℝ} (ht0 : 0 < t) :
    Summable fun n : ℕ => rexp (-t * (((n + 1 : ℕ) : ℝ) - r) ^ 2) := by
  let f : ℤ → ℝ := fun n => rexp (-t * ((n : ℝ) - r) ^ 2)
  have hf : Summable f := by
    simpa [f] using putnam_2024_b6_summable_shiftedGaussInt_terms (t := t) (r := r) ht0
  let i : ℕ → ℤ := fun n => (n + 1 : ℕ)
  have hi : Function.Injective i := by
    intro m n hmn
    exact Nat.succ.inj (Int.ofNat_inj.mp hmn)
  simpa [f, i, Function.comp_def] using hf.comp_injective hi

private lemma putnam_2024_b6_pow_le_exp_mul_log_upper {x : ℝ} {k : ℕ} (hx0 : 0 < x) :
    x ^ k ≤ rexp ((x - 1) * (k : ℝ)) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx0) (Nat.cast_nonneg k))

private lemma putnam_2024_b6_log_one_sub_lower {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : t / (1 - t) ≤ t + 2 * t ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [ht0, htle]
  have hbase : 1 - (1 - t)⁻¹ = -t / (1 - t) := by
    field_simp [sub_ne_zero.mpr hpos.ne']
    ring
  rw [hbase] at hlog
  have hneg : -t - 2 * t ^ 2 ≤ -t / (1 - t) := by
    have hneg' := neg_le_neg hfrac
    have hre : -t - 2 * t ^ 2 = -(t + 2 * t ^ 2) := by ring
    simpa [hre, neg_div] using hneg'
  linarith

private lemma putnam_2024_b6_exp_mul_log_lower {t : ℝ} {k : ℕ} (ht0 : 0 < t)
    (htle : t ≤ 1 / 2) :
    rexp ((-t - 2 * t ^ 2) * (k : ℝ)) ≤ (1 - t) ^ k := by
  have hpos : 0 < 1 - t := by linarith
  rw [← Real.rpow_natCast (1 - t) k, Real.rpow_def_of_pos hpos]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right
      (putnam_2024_b6_log_one_sub_lower ht0 htle) (Nat.cast_nonneg k))

private lemma putnam_2024_b6_norm_term_le_gauss {a t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) ^ a * rexp (2 * ((n + 1 : ℕ) : ℝ)) *
        (1 - t) ^ ((n + 1) ^ 2) * rexp (-1 / t))
      ≤ ((n + 1 : ℕ) : ℝ) ^ a *
          rexp (-t * (((n + 1 : ℕ) : ℝ) - 1 / t) ^ 2) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let k : ℕ := (n + 1) ^ 2
  have hxpos : 0 < 1 - t := by linarith
  have hpow : (1 - t) ^ k ≤ rexp ((1 - t - 1) * (k : ℝ)) :=
    putnam_2024_b6_pow_le_exp_mul_log_upper (x := 1 - t) (k := k) hxpos
  have hpow' : (1 - t) ^ k ≤ rexp (-t * m ^ 2) := by
    calc
      (1 - t) ^ k ≤ rexp ((1 - t - 1) * (k : ℝ)) := hpow
      _ = rexp (-t * m ^ 2) := by
        have hk : (k : ℝ) = m ^ 2 := by
          simp [k, m]
        rw [hk]
        congr 1
        ring
  calc
    m ^ a * rexp (2 * m) * (1 - t) ^ k * rexp (-1 / t)
        ≤ m ^ a * rexp (2 * m) * rexp (-t * m ^ 2) * rexp (-1 / t) := by
      gcongr
    _ = m ^ a * rexp (-t * (m - 1 / t) ^ 2) := by
      rw [show m ^ a * rexp (2 * m) * rexp (-t * m ^ 2) * rexp (-1 / t)
          = m ^ a * (rexp (2 * m) * rexp (-t * m ^ 2) * rexp (-1 / t)) by ring]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [ht0.ne']
      ring_nf

private noncomputable def putnam_2024_b6_normTerm (a t : ℝ) (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) ^ a * rexp (2 * ((n + 1 : ℕ) : ℝ)) *
    (1 - t) ^ ((n + 1) ^ 2) * rexp (-1 / t))

private lemma putnam_2024_b6_tendsto_one_sub :
    Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : ContinuousAt (fun x : ℝ => 1 - x) 1 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  · filter_upwards [(show Set.Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) from self_mem_nhdsWithin)] with x hx
    exact sub_pos.mpr (by simpa [Set.mem_Iio] using hx)

private lemma putnam_2024_b6_eventually_Ico :
    ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ico (0 : ℝ) 1 := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), 0 < x := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)))
  have hlt : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x < 1 := by
    filter_upwards [(show Set.Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) from self_mem_nhdsWithin)] with x hx
    simpa [Set.mem_Iio] using hx
  filter_upwards [hpos, hlt] with x hx0 hx1
  exact ⟨le_of_lt hx0, hx1⟩

private lemma putnam_2024_b6_normTerm_nonneg {a t : ℝ} {n : ℕ} (ht : 0 ≤ 1 - t) :
    0 ≤ putnam_2024_b6_normTerm a t n := by
  unfold putnam_2024_b6_normTerm
  positivity

private lemma putnam_2024_b6_norm_tsum_eq
    (F : ℝ → ℝ → ℝ)
    (hF : ∀ a, ∀ x ∈ Set.Ico 0 1,
      HasSum (fun (n : ℕ) => (n+1)^a * rexp (2*(n+1)) * x^(n+1)^2) (F a x))
    {a x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, putnam_2024_b6_normTerm a (1 - x) n) =
      F a x * rexp (-1 / (1 - x)) := by
  have hmul := (hF a x hx).mul_right (rexp (-1 / (1 - x)))
  rw [← hmul.tsum_eq]
  apply tsum_congr
  intro n
  simp [putnam_2024_b6_normTerm, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm]

private lemma putnam_2024_b6_normTerm_summable_of_hF
    (F : ℝ → ℝ → ℝ)
    (hF : ∀ a, ∀ x ∈ Set.Ico 0 1,
      HasSum (fun (n : ℕ) => (n+1)^a * rexp (2*(n+1)) * x^(n+1)^2) (F a x))
    {a x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun n : ℕ => putnam_2024_b6_normTerm a (1 - x) n := by
  have hmul := (hF a x hx).mul_right (rexp (-1 / (1 - x)))
  exact hmul.summable.congr fun n => by
    simp [putnam_2024_b6_normTerm, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm]

private lemma putnam_2024_b6_exp_small_le_rpow (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), rexp (-1 / (8 * t)) ≤ t ^ (-a) := by
  have hb : (0 : ℝ) < (1 / 8) := by norm_num
  have htend0 :
      Tendsto (fun u : ℝ => u ^ (-a) * rexp (-(1 / 8) * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-a) (1 / 8) hb
  have hcomp :
      Tendsto (fun t : ℝ => (t⁻¹) ^ (-a) * rexp (-(1 / 8) * t⁻¹))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    htend0.comp tendsto_inv_nhdsGT_zero
  have hsmall :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (t⁻¹) ^ (-a) * rexp (-(1 / 8) * t⁻¹) < 1 :=
    (tendsto_order.mp hcomp).2 1 (by norm_num)
  filter_upwards [hsmall,
    (show Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin)] with t ht_small htpos_mem
  have htpos : 0 < t := by simpa [Set.mem_Ioi] using htpos_mem
  have hu_pos : 0 < (t⁻¹) ^ (-a) := Real.rpow_pos_of_pos (inv_pos.mpr htpos) _
  have hle : (t⁻¹) ^ (-a) * rexp (-(1 / 8) * t⁻¹) ≤ 1 := le_of_lt ht_small
  have hexp_le : rexp (-(1 / 8) * t⁻¹) ≤ ((t⁻¹) ^ (-a))⁻¹ := by
    simpa using (le_inv_mul_iff₀ hu_pos).2 hle
  have hpow : ((t⁻¹) ^ (-a))⁻¹ = t ^ (-a) := by
    rw [Real.inv_rpow htpos.le (-a), inv_inv]
  have harg : -(1 / 8) * t⁻¹ = -1 / (8 * t) := by
    field_simp [htpos.ne']
  calc
    rexp (-1 / (8 * t)) = rexp (-(1 / 8) * t⁻¹) := by rw [harg]
    _ ≤ ((t⁻¹) ^ (-a))⁻¹ := hexp_le
    _ = t ^ (-a) := hpow

private noncomputable def putnam_2024_b6_upperConst (a : ℝ) : ℝ :=
  1 + (2 : ℝ) ^ (-a)

private lemma putnam_2024_b6_upperConst_pos (a : ℝ) :
    0 < putnam_2024_b6_upperConst a := by
  unfold putnam_2024_b6_upperConst
  positivity

private lemma putnam_2024_b6_one_div_two_mul_rpow {a t : ℝ} (ht0 : 0 < t) :
    (1 / (2 * t)) ^ a = (2 : ℝ) ^ (-a) * t ^ (-a) := by
  have h2t : 0 ≤ 2 * t := by positivity
  calc
    (1 / (2 * t)) ^ a = (2 * t) ^ (-a) := by
      rw [one_div, Real.inv_rpow h2t a, ← Real.rpow_neg h2t a]
    _ = (2 : ℝ) ^ (-a) * t ^ (-a) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le]

private lemma putnam_2024_b6_normTerm_le_upper_gauss {a t : ℝ} (ha : a < 0)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hexp_small : rexp (-1 / (8 * t)) ≤ t ^ (-a)) (n : ℕ) :
    putnam_2024_b6_normTerm a t n ≤
      putnam_2024_b6_upperConst a * t ^ (-a) *
        rexp (-(t / 2) * (((n + 1 : ℕ) : ℝ) - 1 / t) ^ 2) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let d : ℝ := m - 1 / t
  have hmpos : 0 < m := by
    have hmpos' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    simpa [m] using hmpos'
  have hmone : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hCpos : 0 < putnam_2024_b6_upperConst a := putnam_2024_b6_upperConst_pos a
  have htpa_pos : 0 < t ^ (-a) := Real.rpow_pos_of_pos ht0 _
  have hgauss :=
    putnam_2024_b6_norm_term_le_gauss (a := a) (t := t) ht0 ht1 n
  have hexp_weaken :
      rexp (-t * d ^ 2) ≤ rexp (-(t / 2) * d ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg d, ht0.le]
  by_cases hhigh : 1 / (2 * t) ≤ m
  · have hpow_le : m ^ a ≤ (1 / (2 * t)) ^ a :=
      Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 / (2 * t)) hhigh ha.le
    have hpow_le_C : m ^ a ≤ putnam_2024_b6_upperConst a * t ^ (-a) := by
      calc
        m ^ a ≤ (1 / (2 * t)) ^ a := hpow_le
        _ = (2 : ℝ) ^ (-a) * t ^ (-a) :=
          putnam_2024_b6_one_div_two_mul_rpow (a := a) (t := t) ht0
        _ ≤ putnam_2024_b6_upperConst a * t ^ (-a) := by
          gcongr
          unfold putnam_2024_b6_upperConst
          linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-a)]
    calc
      putnam_2024_b6_normTerm a t n
          ≤ m ^ a * rexp (-t * d ^ 2) := by
        simpa [putnam_2024_b6_normTerm, m, d] using hgauss
      _ ≤ (putnam_2024_b6_upperConst a * t ^ (-a)) *
            rexp (-(t / 2) * d ^ 2) := by
        exact mul_le_mul hpow_le_C hexp_weaken (by positivity)
          (mul_nonneg hCpos.le htpa_pos.le)
      _ = putnam_2024_b6_upperConst a * t ^ (-a) *
            rexp (-(t / 2) * d ^ 2) := by ring
  · have hlow : m < 1 / (2 * t) := lt_of_not_ge hhigh
    have hm_le_one : m ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hmone ha.le
    have hu_pos : 0 < 1 / (2 * t) := by positivity
    have hd_le : 1 / (2 * t) ≤ -d := by
      dsimp [d]
      rw [neg_sub, le_sub_iff_add_le]
      calc
        1 / (2 * t) + m ≤ 1 / (2 * t) + 1 / (2 * t) := by linarith
        _ = 1 / t := by
          field_simp [ht0.ne']
          ring
    have hd_nonpos : d ≤ 0 := by linarith
    have hdsq : (1 / (2 * t)) ^ 2 ≤ d ^ 2 := by
      rw [sq_le_sq]
      rw [abs_of_nonneg hu_pos.le, abs_of_nonpos hd_nonpos]
      exact hd_le
    have hhalf_ge : 1 / (8 * t) ≤ (t / 2) * d ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdsq (by positivity : 0 ≤ t / 2)
      have hcalc : (t / 2) * (1 / (2 * t)) ^ 2 = 1 / (8 * t) := by
        field_simp [ht0.ne']
        ring
      linarith
    have hexp_half_small :
        rexp (-(t / 2) * d ^ 2) ≤ rexp (-1 / (8 * t)) := by
      apply Real.exp_le_exp.mpr
      have hneg : -(t / 2 * d ^ 2) ≤ -(1 / (8 * t)) := neg_le_neg hhalf_ge
      have hleft : -(t / 2) * d ^ 2 = -(t / 2 * d ^ 2) := by ring
      have hright : -1 / (8 * t) = -(1 / (8 * t)) := by ring
      rw [hleft, hright]
      exact hneg
    have hexp_split :
        rexp (-t * d ^ 2) =
          rexp (-(t / 2) * d ^ 2) * rexp (-(t / 2) * d ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlow_bound :
        m ^ a * rexp (-t * d ^ 2) ≤
          t ^ (-a) * rexp (-(t / 2) * d ^ 2) := by
      rw [hexp_split]
      calc
        m ^ a * (rexp (-(t / 2) * d ^ 2) * rexp (-(t / 2) * d ^ 2))
            ≤ 1 * (rexp (-(t / 2) * d ^ 2) * rexp (-1 / (8 * t))) := by
          gcongr
        _ ≤ 1 * (rexp (-(t / 2) * d ^ 2) * t ^ (-a)) := by
          gcongr
        _ = t ^ (-a) * rexp (-(t / 2) * d ^ 2) := by ring
    calc
      putnam_2024_b6_normTerm a t n
          ≤ m ^ a * rexp (-t * d ^ 2) := by
        simpa [putnam_2024_b6_normTerm, m, d] using hgauss
      _ ≤ t ^ (-a) * rexp (-(t / 2) * d ^ 2) := hlow_bound
      _ ≤ putnam_2024_b6_upperConst a * t ^ (-a) *
            rexp (-(t / 2) * d ^ 2) := by
        have hCge : 1 ≤ putnam_2024_b6_upperConst a := by
          unfold putnam_2024_b6_upperConst
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-a)]
        calc
          t ^ (-a) * rexp (-(t / 2) * d ^ 2)
              ≤ putnam_2024_b6_upperConst a *
                  (t ^ (-a) * rexp (-(t / 2) * d ^ 2)) := by
            exact le_mul_of_one_le_left
              (mul_nonneg htpa_pos.le (Real.exp_pos (-(t / 2) * d ^ 2)).le) hCge
          _ = putnam_2024_b6_upperConst a * t ^ (-a) *
                rexp (-(t / 2) * d ^ 2) := by ring

private lemma putnam_2024_b6_norm_tsum_upper_bound {a t : ℝ} (ha : a < 0)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hexp_small : rexp (-1 / (8 * t)) ≤ t ^ (-a)) :
    (∑' n : ℕ, putnam_2024_b6_normTerm a t n) ≤
      putnam_2024_b6_upperConst a * t ^ (-a) *
        putnam_2024_b6_shiftedGaussNat (t / 2) (1 / t) := by
  let B : ℕ → ℝ := fun n =>
    putnam_2024_b6_upperConst a * t ^ (-a) *
      rexp (-(t / 2) * (((n + 1 : ℕ) : ℝ) - 1 / t) ^ 2)
  have hBsum : Summable B := by
    have hg := putnam_2024_b6_summable_shiftedGaussNat_terms
      (t := t / 2) (r := 1 / t) (by positivity : 0 < t / 2)
    simpa [B, mul_assoc] using hg.mul_left (putnam_2024_b6_upperConst a * t ^ (-a))
  have hle : ∀ n : ℕ, putnam_2024_b6_normTerm a t n ≤ B n := by
    intro n
    simpa [B] using
      putnam_2024_b6_normTerm_le_upper_gauss (a := a) (t := t) ha ht0 ht1 hexp_small n
  have hnormsum : Summable fun n : ℕ => putnam_2024_b6_normTerm a t n :=
    Summable.of_nonneg_of_le
      (fun n => putnam_2024_b6_normTerm_nonneg (a := a) (t := t) (n := n) (by linarith))
      hle hBsum
  calc
    (∑' n : ℕ, putnam_2024_b6_normTerm a t n) ≤ ∑' n : ℕ, B n :=
      hnormsum.tsum_le_tsum hle hBsum
    _ = putnam_2024_b6_upperConst a * t ^ (-a) *
        putnam_2024_b6_shiftedGaussNat (t / 2) (1 / t) := by
      unfold putnam_2024_b6_shiftedGaussNat
      simp [B, tsum_mul_left, mul_assoc]

private lemma putnam_2024_b6_upper_bound_to_theta {a t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 2) :
    putnam_2024_b6_upperConst a * t ^ (-a) *
        putnam_2024_b6_shiftedGaussNat (t / 2) (1 / t) ≤
      putnam_2024_b6_upperConst a * t ^ (-a) *
        (putnam_2024_b6_thetaBound * (π / (t / 2)) ^ (1 / 2 : ℝ)) := by
  have hmul_nonneg :
      0 ≤ putnam_2024_b6_upperConst a * t ^ (-a) := by
    exact mul_nonneg (putnam_2024_b6_upperConst_pos a).le
      (Real.rpow_pos_of_pos ht0 (-a)).le
  have hnat_int :=
    putnam_2024_b6_shiftedGaussNat_le_int (t := t / 2) (r := 1 / t)
      (by positivity : 0 < t / 2)
  have hint :=
    putnam_2024_b6_shiftedGaussInt_le (t := t / 2) (r := 1 / t)
      (by positivity : 0 < t / 2) (by linarith : t / 2 ≤ 1)
  exact mul_le_mul_of_nonneg_left (hnat_int.trans hint) hmul_nonneg

private lemma putnam_2024_b6_rpow_pos_to_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (f := fun t : ℝ => t) (a := 0) (s := Set.Ioi 0) tendsto_id)
  simpa [zero_rpow hp.ne'] using (hid.rpow tendsto_const_nhds (Or.inr hp))

private lemma putnam_2024_b6_upper_theta_bound_eq {a t C B : ℝ} (ht0 : 0 < t) :
    C * t ^ (-a) * (B * (π / (t / 2)) ^ (1 / 2 : ℝ)) =
      (C * B * (2 * π) ^ (1 / 2 : ℝ)) * t ^ (-(a + 1 / 2)) := by
  have h2pi_nonneg : 0 ≤ 2 * π := by positivity
  have htinv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hdiv : π / (t / 2) = (2 * π) * t⁻¹ := by
    field_simp [ht0.ne']
  rw [hdiv]
  rw [Real.mul_rpow h2pi_nonneg htinv_nonneg]
  rw [Real.inv_rpow ht0.le (1 / 2 : ℝ)]
  rw [← Real.rpow_neg ht0.le (1 / 2 : ℝ)]
  rw [show C * t ^ (-a) * (B * ((2 * π) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))) =
      (C * B * (2 * π) ^ (1 / 2 : ℝ)) * (t ^ (-a) * t ^ (-(1 / 2 : ℝ))) by ring]
  rw [← Real.rpow_add ht0 (-a) (-(1 / 2 : ℝ))]
  ring_nf

private lemma putnam_2024_b6_upper_theta_bound_tendsto_zero {a : ℝ} (ha : a < -1 / 2) :
    Tendsto
      (fun t : ℝ =>
        putnam_2024_b6_upperConst a * t ^ (-a) *
          (putnam_2024_b6_thetaBound * (π / (t / 2)) ^ (1 / 2 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : 0 < -(a + 1 / 2) := by linarith
  have hpow := putnam_2024_b6_rpow_pos_to_zero hp
  have hconst :
      Tendsto
        (fun t : ℝ =>
          (putnam_2024_b6_upperConst a * putnam_2024_b6_thetaBound *
              (2 * π) ^ (1 / 2 : ℝ)) * t ^ (-(a + 1 / 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hpow.const_mul
      (putnam_2024_b6_upperConst a * putnam_2024_b6_thetaBound *
        (2 * π) ^ (1 / 2 : ℝ))
  refine hconst.congr' ?_
  filter_upwards [(show Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin)] with t htmem
  have ht0 : 0 < t := by simpa [Set.mem_Ioi] using htmem
  exact (putnam_2024_b6_upper_theta_bound_eq
    (a := a) (t := t) (C := putnam_2024_b6_upperConst a)
    (B := putnam_2024_b6_thetaBound) ht0).symm

private lemma putnam_2024_b6_norm_tsum_tendsto_zero {a : ℝ} (ha : a < -1 / 2) :
    Tendsto (fun t : ℝ => ∑' n : ℕ, putnam_2024_b6_normTerm a t n)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ha0 : a < 0 := by linarith
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
    filter_upwards [(show Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin)] with t ht
    simpa [Set.mem_Ioi] using ht
  have hlt1_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hle2_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≤ 2 := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hnonneg :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ∑' n : ℕ, putnam_2024_b6_normTerm a t n := by
    filter_upwards [hlt1_ev] with t ht1
    exact tsum_nonneg fun n =>
      putnam_2024_b6_normTerm_nonneg (a := a) (t := t) (n := n) (by linarith)
  have hupper :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (∑' n : ℕ, putnam_2024_b6_normTerm a t n) ≤
          putnam_2024_b6_upperConst a * t ^ (-a) *
            (putnam_2024_b6_thetaBound * (π / (t / 2)) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hpos_ev, hlt1_ev, hle2_ev, putnam_2024_b6_exp_small_le_rpow a]
      with t ht0 ht1 ht2 hexp
    exact (putnam_2024_b6_norm_tsum_upper_bound (a := a) (t := t) ha0 ht0 ht1 hexp).trans
      (putnam_2024_b6_upper_bound_to_theta (a := a) (t := t) ht0 ht2)
  exact squeeze_zero' hnonneg hupper (putnam_2024_b6_upper_theta_bound_tendsto_zero ha)

private lemma putnam_2024_b6_tendsto_zero
    (F : ℝ → ℝ → ℝ)
    (hF : ∀ a, ∀ x ∈ Set.Ico 0 1,
      HasSum (fun (n : ℕ) => (n+1)^a * rexp (2*(n+1)) * x^(n+1)^2) (F a x))
    {a : ℝ} (ha : a < -1 / 2) :
    Tendsto (fun x => F a x * rexp (-1 / (1 - x))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hnorm :
      Tendsto (fun x : ℝ => ∑' n : ℕ, putnam_2024_b6_normTerm a (1 - x) n)
        (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    (putnam_2024_b6_norm_tsum_tendsto_zero (a := a) ha).comp
      putnam_2024_b6_tendsto_one_sub
  refine hnorm.congr' ?_
  filter_upwards [putnam_2024_b6_eventually_Ico] with x hx
  exact putnam_2024_b6_norm_tsum_eq F hF hx

private noncomputable def putnam_2024_b6_lowerConst (a : ℝ) : ℝ :=
  if a < 0 then (2 : ℝ) ^ a else 1

private lemma putnam_2024_b6_lowerConst_pos (a : ℝ) :
    0 < putnam_2024_b6_lowerConst a := by
  unfold putnam_2024_b6_lowerConst
  split_ifs <;> positivity

private lemma putnam_2024_b6_one_div_rpow {a t : ℝ} (ht0 : 0 < t) :
    (1 / t) ^ a = t ^ (-a) := by
  rw [one_div, Real.inv_rpow ht0.le a, ← Real.rpow_neg ht0.le a]

private lemma putnam_2024_b6_two_div_rpow {a t : ℝ} (ht0 : 0 < t) :
    (2 / t) ^ a = (2 : ℝ) ^ a * t ^ (-a) := by
  rw [div_eq_mul_inv]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr ht0.le)]
  rw [Real.inv_rpow ht0.le a, ← Real.rpow_neg ht0.le a]

private lemma putnam_2024_b6_lower_power_bound {a t m : ℝ} (ht0 : 0 < t)
    (hm_ge : 1 / t ≤ m) (hm_le : m ≤ 2 / t) :
    putnam_2024_b6_lowerConst a * t ^ (-a) ≤ m ^ a := by
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity : 0 < 1 / t) hm_ge
  by_cases ha_neg : a < 0
  · have hpow : (2 / t) ^ a ≤ m ^ a :=
      Real.rpow_le_rpow_of_nonpos hmpos hm_le ha_neg.le
    calc
      putnam_2024_b6_lowerConst a * t ^ (-a)
          = (2 : ℝ) ^ a * t ^ (-a) := by simp [putnam_2024_b6_lowerConst, ha_neg]
      _ = (2 / t) ^ a := (putnam_2024_b6_two_div_rpow (a := a) (t := t) ht0).symm
      _ ≤ m ^ a := hpow
  · have ha_nonneg : 0 ≤ a := le_of_not_gt ha_neg
    have hpow : (1 / t) ^ a ≤ m ^ a :=
      Real.rpow_le_rpow (by positivity : 0 ≤ 1 / t) hm_ge ha_nonneg
    calc
      putnam_2024_b6_lowerConst a * t ^ (-a)
          = t ^ (-a) := by simp [putnam_2024_b6_lowerConst, ha_neg]
      _ = (1 / t) ^ a := (putnam_2024_b6_one_div_rpow (a := a) (t := t) ht0).symm
      _ ≤ m ^ a := hpow

private lemma putnam_2024_b6_normTerm_lower_of_near {a t : ℝ} (ht0 : 0 < t)
    (htle : t ≤ 1 / 2) {n : ℕ}
    (hm_ge : 1 / t ≤ ((n + 1 : ℕ) : ℝ))
    (hm_le : ((n + 1 : ℕ) : ℝ) ≤ 2 / t)
    (hd_le : ((n + 1 : ℕ) : ℝ) - 1 / t ≤ 1 / √t) :
    putnam_2024_b6_lowerConst a * t ^ (-a) * rexp (-9) ≤
      putnam_2024_b6_normTerm a t n := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let k : ℕ := (n + 1) ^ 2
  let d : ℝ := m - 1 / t
  have hmnon : 0 ≤ m := by positivity
  have hdnon : 0 ≤ d := by
    dsimp [d, m]
    linarith
  have htdsq : t * d ^ 2 ≤ 1 := by
    have hinv_nonneg : 0 ≤ 1 / √t := by positivity
    have hdsq : d ^ 2 ≤ (1 / √t) ^ 2 := by
      rw [sq_le_sq]
      rw [abs_of_nonneg hdnon, abs_of_nonneg hinv_nonneg]
      simpa [d, m] using hd_le
    have hmul := mul_le_mul_of_nonneg_left hdsq ht0.le
    have hcalc : t * (1 / √t) ^ 2 = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt ht0.le]
      field_simp [ht0.ne']
    linarith
  have htm2 : t ^ 2 * m ^ 2 ≤ 4 := by
    have htm_le : t * m ≤ 2 := by
      have h := (le_div_iff₀ ht0).mp (by simpa [m] using hm_le)
      simpa [m, mul_comm] using h
    have htm_nonneg : 0 ≤ t * m := mul_nonneg ht0.le hmnon
    have hsq : (t * m) ^ 2 ≤ 2 ^ 2 := by
      nlinarith [sq_nonneg (2 - t * m)]
    nlinarith
  have hexponent :
      -9 ≤ 2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t := by
    have hid : 2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t =
        -t * d ^ 2 - 2 * t ^ 2 * m ^ 2 := by
      dsimp [d]
      field_simp [ht0.ne']
      ring
    rw [hid]
    nlinarith
  have hpow_lower :
      putnam_2024_b6_lowerConst a * t ^ (-a) ≤ m ^ a :=
    putnam_2024_b6_lower_power_bound (a := a) (t := t) (m := m) ht0
      (by simpa [m] using hm_ge) (by simpa [m] using hm_le)
  have hexp_lower :
      rexp (-9) ≤ rexp (2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t) :=
    Real.exp_le_exp.mpr hexponent
  have hmain :
      putnam_2024_b6_lowerConst a * t ^ (-a) * rexp (-9) ≤
        m ^ a * rexp (2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t) := by
    exact mul_le_mul hpow_lower hexp_lower (by positivity)
      (Real.rpow_nonneg hmnon a)
  have hpowx :
      rexp ((-t - 2 * t ^ 2) * (k : ℝ)) ≤ (1 - t) ^ k :=
    putnam_2024_b6_exp_mul_log_lower (t := t) (k := k) ht0 htle
  have hk : (k : ℝ) = m ^ 2 := by
    simp [k, m]
  calc
    putnam_2024_b6_lowerConst a * t ^ (-a) * rexp (-9)
        ≤ m ^ a * rexp (2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t) := hmain
    _ = m ^ a * rexp (2 * m) * rexp ((-t - 2 * t ^ 2) * m ^ 2) *
          rexp (-1 / t) := by
      rw [show rexp (2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t) =
          rexp (2 * m) * rexp ((-t - 2 * t ^ 2) * m ^ 2) * rexp (-1 / t) by
        rw [show 2 * m + (-t - 2 * t ^ 2) * m ^ 2 - 1 / t =
            (2 * m + (-t - 2 * t ^ 2) * m ^ 2) + (-1 / t) by ring]
        rw [Real.exp_add, Real.exp_add]]
      ring
    _ ≤ m ^ a * rexp (2 * m) * (1 - t) ^ k * rexp (-1 / t) := by
      gcongr
      simpa [hk] using hpowx
    _ = putnam_2024_b6_normTerm a t n := by
      simp [putnam_2024_b6_normTerm, m, k, mul_assoc]

private lemma putnam_2024_b6_lower_explicit_eq {a t L : ℝ} (ht0 : 0 < t) :
    ((1 / √t) / 2) * (L * t ^ (-a) * rexp (-9)) =
      (L * rexp (-9) / 2) * t ^ (-(a + 1 / 2)) := by
  rw [Real.sqrt_eq_rpow, one_div]
  rw [← Real.rpow_neg ht0.le (1 / 2 : ℝ)]
  rw [show (t ^ (-(1 / 2 : ℝ)) / 2) * (L * t ^ (-a) * rexp (-9)) =
      (L * rexp (-9) / 2) * (t ^ (-a) * t ^ (-(1 / 2 : ℝ))) by ring]
  rw [← Real.rpow_add ht0 (-a) (-(1 / 2 : ℝ))]
  ring_nf

private lemma putnam_2024_b6_norm_tsum_lower_bound {a t : ℝ} (ht0 : 0 < t)
    (htle : t ≤ 1 / 4)
    (hsum : Summable fun n : ℕ => putnam_2024_b6_normTerm a t n) :
    (putnam_2024_b6_lowerConst a * rexp (-9) / 2) * t ^ (-(a + 1 / 2)) ≤
      ∑' n : ℕ, putnam_2024_b6_normTerm a t n := by
  let M : ℕ := Nat.floor (1 / t)
  let N : ℕ := Nat.floor (1 / √t)
  let c : ℝ := putnam_2024_b6_lowerConst a * t ^ (-a) * rexp (-9)
  let f : ℕ → ℝ := fun n => putnam_2024_b6_normTerm a t n
  have htlt1 : t < 1 := by nlinarith
  have htle_half : t ≤ 1 / 2 := by nlinarith
  have hnonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    exact putnam_2024_b6_normTerm_nonneg (a := a) (t := t) (n := n) (by linarith [htlt1])
  have hM_le : (M : ℝ) ≤ 1 / t := by
    simpa [M] using Nat.floor_le (show 0 ≤ 1 / t by positivity)
  have hM_lt : 1 / t < (M : ℝ) + 1 := by
    simpa [M] using Nat.lt_floor_add_one (1 / t)
  have hN_le : (N : ℝ) ≤ 1 / √t := by
    simpa [N] using Nat.floor_le (show 0 ≤ 1 / √t by positivity)
  have hsqrt_le_half : √t ≤ 1 / 2 := by
    have hsquares : (√t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt ht0.le]
      nlinarith
    have hsqiff := (sq_le_sq).mp hsquares
    simpa [abs_of_nonneg (Real.sqrt_nonneg t), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      using hsqiff
  have hy_ge_two : (2 : ℝ) ≤ 1 / √t := by
    have hspos : 0 < √t := Real.sqrt_pos_of_pos ht0
    rw [le_div_iff₀ hspos]
    nlinarith
  have hN_lower : (1 / √t) / 2 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / √t)
    have hlt' : 1 / √t < (N : ℝ) + 1 := by simpa [N] using hlt
    nlinarith
  have ht_le_one : t ≤ 1 := by nlinarith
  have ht_le_sqrt : t ≤ √t := by
    rw [Real.le_sqrt ht0.le ht0.le]
    nlinarith
  have hinv_sqrt_le : 1 / √t ≤ 1 / t :=
    one_div_le_one_div_of_le ht0 ht_le_sqrt
  have hblock_term :
      ∀ k ∈ Finset.range N, c ≤ f (M + k) := by
    intro k hk
    have hklt : k < N := by simpa using hk
    have hk1le : k + 1 ≤ N := Nat.succ_le_of_lt hklt
    have hM1_le : (M : ℝ) + 1 ≤ ((M + k + 1 : ℕ) : ℝ) := by
      have hnat : M + 1 ≤ M + k + 1 := by omega
      exact_mod_cast hnat
    have hm_ge : 1 / t ≤ ((M + k + 1 : ℕ) : ℝ) := by
      linarith
    have hmk_le_MN : ((M + k + 1 : ℕ) : ℝ) ≤ (M : ℝ) + (N : ℝ) := by
      have hnat : M + k + 1 ≤ M + N := by omega
      exact_mod_cast hnat
    have hm_center_le : ((M + k + 1 : ℕ) : ℝ) ≤ 1 / t + 1 / √t := by
      linarith
    have hm_le : ((M + k + 1 : ℕ) : ℝ) ≤ 2 / t := by
      calc
        ((M + k + 1 : ℕ) : ℝ) ≤ 1 / t + 1 / √t := hm_center_le
        _ ≤ 1 / t + 1 / t := by linarith
        _ = 2 / t := by ring
    have hd_le : ((M + k + 1 : ℕ) : ℝ) - 1 / t ≤ 1 / √t := by
      linarith
    simpa [f, c, Nat.add_assoc] using
      putnam_2024_b6_normTerm_lower_of_near (a := a) (t := t) ht0 htle_half
        (n := M + k) hm_ge hm_le hd_le
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg
      (mul_nonneg (putnam_2024_b6_lowerConst_pos a).le
        (Real.rpow_pos_of_pos ht0 (-a)).le)
      (Real.exp_pos (-9)).le
  have hfinite_lower : (N : ℝ) * c ≤ ∑ k ∈ Finset.range N, f (M + k) := by
    calc
      (N : ℝ) * c = ∑ k ∈ Finset.range N, c := by simp
      _ ≤ ∑ k ∈ Finset.range N, f (M + k) :=
        Finset.sum_le_sum hblock_term
  have hi : Function.Injective fun k : ℕ => M + k := by
    intro k l hkl
    exact Nat.add_left_cancel hkl
  have hcomp_sum : Summable fun k : ℕ => f (M + k) := by
    simpa [Function.comp_def] using hsum.comp_injective hi
  have hfinite_le_comp_tsum :
      (∑ k ∈ Finset.range N, f (M + k)) ≤ ∑' k : ℕ, f (M + k) :=
    hcomp_sum.sum_le_tsum (Finset.range N) (fun k hk => hnonneg (M + k))
  have hcomp_tsum_le : (∑' k : ℕ, f (M + k)) ≤ ∑' n : ℕ, f n := by
    simpa [Function.comp_def] using
      tsum_comp_le_tsum_of_inj (f := f) hsum hnonneg hi
  have hexplicit :
      ((1 / √t) / 2) * c =
        (putnam_2024_b6_lowerConst a * rexp (-9) / 2) * t ^ (-(a + 1 / 2)) := by
    simpa [c] using
      putnam_2024_b6_lower_explicit_eq (a := a) (t := t)
        (L := putnam_2024_b6_lowerConst a) ht0
  calc
    (putnam_2024_b6_lowerConst a * rexp (-9) / 2) * t ^ (-(a + 1 / 2))
        = ((1 / √t) / 2) * c := hexplicit.symm
    _ ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_right hN_lower hc_nonneg
    _ ≤ ∑ k ∈ Finset.range N, f (M + k) := hfinite_lower
    _ ≤ ∑' k : ℕ, f (M + k) := hfinite_le_comp_tsum
    _ ≤ ∑' n : ℕ, f n := hcomp_tsum_le

private lemma putnam_2024_b6_lower_explicit_tendsto_atTop {a : ℝ} (ha : -1 / 2 < a) :
    Tendsto
      (fun t : ℝ =>
        (putnam_2024_b6_lowerConst a * rexp (-9) / 2) * t ^ (-(a + 1 / 2)))
      (𝓝[>] (0 : ℝ)) atTop := by
  have hy : -(a + 1 / 2) < 0 := by linarith
  have hpow : Tendsto (fun t : ℝ => t ^ (-(a + 1 / 2))) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hy
  have hconst_pos : 0 < putnam_2024_b6_lowerConst a * rexp (-9) / 2 := by
    exact div_pos (mul_pos (putnam_2024_b6_lowerConst_pos a) (Real.exp_pos (-9)))
      (by norm_num)
  exact Filter.Tendsto.const_mul_atTop hconst_pos hpow

private lemma putnam_2024_b6_tendsto_atTop
    (F : ℝ → ℝ → ℝ)
    (hF : ∀ a, ∀ x ∈ Set.Ico 0 1,
      HasSum (fun (n : ℕ) => (n+1)^a * rexp (2*(n+1)) * x^(n+1)^2) (F a x))
    {a : ℝ} (ha : -1 / 2 < a) :
    Tendsto (fun x => F a x * rexp (-1 / (1 - x))) (𝓝[<] (1 : ℝ)) atTop := by
  refine Filter.tendsto_atTop.mpr ?_
  intro b
  have hlower_ev :
      ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ),
        b ≤ (putnam_2024_b6_lowerConst a * rexp (-9) / 2) *
          (1 - x) ^ (-(a + 1 / 2)) :=
    ((putnam_2024_b6_lower_explicit_tendsto_atTop (a := a) ha).comp
      putnam_2024_b6_tendsto_one_sub).eventually_ge_atTop b
  have hsmall_t :
      ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), 1 - x ≤ 1 / 4 := by
    have hxlarge : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), (3 / 4 : ℝ) < x := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (3 / 4 : ℝ)))
    filter_upwards [hxlarge] with x hx
    linarith
  filter_upwards [hlower_ev, putnam_2024_b6_eventually_Ico, hsmall_t] with x hb hxIco htle
  have ht0 : 0 < 1 - x := sub_pos.mpr hxIco.2
  have hsum := putnam_2024_b6_normTerm_summable_of_hF F hF (a := a) hxIco
  have hlow :=
    putnam_2024_b6_norm_tsum_lower_bound (a := a) (t := 1 - x) ht0 htle hsum
  calc
    b ≤ (putnam_2024_b6_lowerConst a * rexp (-9) / 2) *
          (1 - x) ^ (-(a + 1 / 2)) := hb
    _ ≤ ∑' n : ℕ, putnam_2024_b6_normTerm a (1 - x) n := hlow
    _ = F a x * rexp (-1 / (1 - x)) := putnam_2024_b6_norm_tsum_eq F hF hxIco

private lemma putnam_2024_b6_not_tendsto_zero_and_atTop {α : Type*} {l : Filter α}
    [NeBot l] {f : α → ℝ} :
    ¬ (Tendsto f l (𝓝 0) ∧ Tendsto f l atTop) := by
  rintro ⟨hzero, htop⟩
  have hsmall : ∀ᶠ x in l, f x < 1 := (tendsto_order.mp hzero).2 1 (by norm_num)
  have hbig : ∀ᶠ x in l, (2 : ℝ) ≤ f x := htop.eventually_ge_atTop 2
  rcases (hsmall.and hbig).exists with ⟨x, hxsmall, hxbig⟩
  linarith

noncomputable abbrev putnam_2024_b6_solution : ℝ := (-1 / 2 : ℝ)
/--
For a real number $a$, let $F_a(x) = \sum_{n\geq 1} n^a e^{2n}x^{n^2}$ for $0 \leq x < 1$.
Find a real number $c$ such that $\lim_{x \to 1^-} F_a(x)e^{-1/(1-x)} = 0$ for all $a < c$, and $\lim_{x \to 1^-} F_a(x)e^{-1/(1-x)} = \infty$ for all $a > c$.
-/
theorem putnam_2024_b6
    (F : ℝ → ℝ → ℝ) (c : ℝ)
    (hF : ∀ a, ∀ x ∈ Set.Ico 0 1,
      HasSum (fun (n : ℕ) => (n+1)^a * rexp (2*(n+1)) * x^(n+1)^2) (F a x)) :
    ((∀ a < c, Filter.Tendsto (fun x => F a x * rexp (- 1 / (1-x))) (𝓝[<] 1) (𝓝 0)) ∧
    (∀ a > c, Filter.Tendsto (fun x => F a x * rexp (- 1 / (1-x))) (𝓝[<] 1) Filter.atTop))
    ↔ c = putnam_2024_b6_solution :=
  by
  constructor
  · intro h
    change c = (-1 / 2 : ℝ)
    apply le_antisymm
    · by_contra hnot
      have hlt : (-1 / 2 : ℝ) < c := lt_of_not_ge hnot
      rcases exists_between hlt with ⟨a, ha_low, ha_high⟩
      exact putnam_2024_b6_not_tendsto_zero_and_atTop
        ⟨h.1 a ha_high, putnam_2024_b6_tendsto_atTop F hF ha_low⟩
    · by_contra hnot
      have hlt : c < (-1 / 2 : ℝ) := lt_of_not_ge hnot
      rcases exists_between hlt with ⟨a, ha_low, ha_high⟩
      exact putnam_2024_b6_not_tendsto_zero_and_atTop
        ⟨putnam_2024_b6_tendsto_zero F hF ha_high, h.2 a ha_low⟩
  · intro hc
    subst c
    constructor
    · intro a ha
      exact putnam_2024_b6_tendsto_zero F hF
        (by simpa [putnam_2024_b6_solution] using ha)
    · intro a ha
      exact putnam_2024_b6_tendsto_atTop F hF
        (by simpa [putnam_2024_b6_solution] using ha)
