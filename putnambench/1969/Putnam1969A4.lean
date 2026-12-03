import Mathlib

open Matrix Filter Topology Set Nat MeasureTheory

private noncomputable def putnam_1969_a4_term (n : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ)^n / (n.factorial : ℝ) *
    (t^n * Real.exp (-(((n : ℝ) + 1) * t)))

private noncomputable def putnam_1969_a4_seq (n : ℕ) : ℝ :=
  (-1 : ℝ)^n * (1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1)

private lemma putnam_1969_a4_integral_subst :
    (∫ x in Ioo (0 : ℝ) 1, x^x) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(t * Real.exp (-t))) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have himage : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos (-t), (Real.exp_lt_one_iff).2 (neg_lt_zero.mpr ht)⟩
    · intro hx
      refine ⟨-Real.log x, ?_, ?_⟩
      · exact neg_pos.mpr ((Real.log_neg_iff hx.1).2 hx.2)
      · simp [f, Real.exp_log hx.1]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-Real.exp (-t)) (Ioi (0 : ℝ)) t := by
    intro t ht
    simpa [f, mul_comm] using
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt)
  have hinj : InjOn f (Ioi (0 : ℝ)) := by
    intro a ha b hb h
    have hneg : -a = -b := Real.exp_eq_exp.mp h
    linarith
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := f) (f' := fun t => -Real.exp (-t))
    measurableSet_Ioi hderiv hinj (g := fun x : ℝ => x^x)
  rw [himage] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  simp [f, abs_of_pos (Real.exp_pos (-t)), Real.rpow_def_of_pos hpos, Real.log_exp]

private lemma putnam_1969_a4_exp_factor (n : ℕ) (t : ℝ) :
    Real.exp (-t) * Real.exp (-t)^n = Real.exp (-(((n : ℝ) + 1) * t)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring_nf

private lemma putnam_1969_a4_term_eq (n : ℕ) (t : ℝ) :
    Real.exp (-t) * (((-t * Real.exp (-t)) ^ n) / (n.factorial : ℝ)) =
      putnam_1969_a4_term n t := by
  calc
    Real.exp (-t) * (((-t * Real.exp (-t)) ^ n) / (n.factorial : ℝ))
        = (-1 : ℝ)^n / (n.factorial : ℝ) *
            (t^n * (Real.exp (-t) * Real.exp (-t)^n)) := by
            rw [mul_pow, neg_pow]
            ring
    _ = putnam_1969_a4_term n t := by
            rw [putnam_1969_a4_term, putnam_1969_a4_exp_factor]

private lemma putnam_1969_a4_integrand_hasSum (t : ℝ) :
    HasSum (fun n : ℕ => putnam_1969_a4_term n t)
      (Real.exp (-t) * Real.exp (-(t * Real.exp (-t)))) := by
  have h : HasSum (fun n : ℕ => (-t * Real.exp (-t)) ^ n / (n.factorial : ℝ))
      (Real.exp (-t * Real.exp (-t))) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-t * Real.exp (-t)))
  have hmul := h.mul_left (Real.exp (-t))
  convert hmul using 1
  · ext n
    exact (putnam_1969_a4_term_eq n t).symm
  · ring_nf

private lemma putnam_1969_a4_term_integrable (n : ℕ) :
    Integrable (fun t : ℝ => putnam_1969_a4_term n t) (volume.restrict (Ioi (0 : ℝ))) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hbase : IntegrableOn
      (fun t : ℝ => t^n * Real.exp (-(((n : ℝ) + 1) * t))) (Ioi (0 : ℝ)) := by
    convert (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := (n : ℝ)) (b := (n : ℝ) + 1)
        hn (by norm_num : (1 : ℝ) ≤ 1) (by positivity)) using 1
    ext t
    rw [Real.rpow_natCast, Real.rpow_one]
    congr 1
    ring_nf
  simpa [putnam_1969_a4_term] using
    hbase.integrable.const_mul ((-1 : ℝ)^n / (n.factorial : ℝ))

private lemma putnam_1969_a4_integral_term (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), putnam_1969_a4_term n t) = putnam_1969_a4_seq n := by
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := (n : ℝ) + 1) (by positivity) (by positivity)
  have hbase :
      (∫ t in Ioi (0 : ℝ), t^n * Real.exp (-(((n : ℝ) + 1) * t))) =
        (1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
    simpa using hgamma
  calc
    (∫ t in Ioi (0 : ℝ), putnam_1969_a4_term n t)
        = ((-1 : ℝ)^n / (n.factorial : ℝ)) *
            (∫ t in Ioi (0 : ℝ), t^n * Real.exp (-(((n : ℝ) + 1) * t))) := by
          simp only [putnam_1969_a4_term]
          rw [integral_const_mul]
    _ = ((-1 : ℝ)^n / (n.factorial : ℝ)) *
            ((1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
          rw [hbase]
    _ = putnam_1969_a4_seq n := by
          rw [putnam_1969_a4_seq, Real.Gamma_nat_eq_factorial n]
          have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hfac]

private lemma putnam_1969_a4_integral_norm_term (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), ‖putnam_1969_a4_term n t‖) =
      (1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) := by
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := (n : ℝ) + 1) (by positivity) (by positivity)
  have hbase :
      (∫ t in Ioi (0 : ℝ), t^n * Real.exp (-(((n : ℝ) + 1) * t))) =
        (1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
    simpa using hgamma
  have hnorm :
      (∫ t in Ioi (0 : ℝ), ‖putnam_1969_a4_term n t‖) =
        (1 / (n.factorial : ℝ)) *
          (∫ t in Ioi (0 : ℝ), t^n * Real.exp (-(((n : ℝ) + 1) * t))) := by
    calc
      (∫ t in Ioi (0 : ℝ), ‖putnam_1969_a4_term n t‖)
          = ∫ t in Ioi (0 : ℝ), (1 / (n.factorial : ℝ)) *
              (t^n * Real.exp (-(((n : ℝ) + 1) * t))) := by
            refine setIntegral_congr_fun measurableSet_Ioi ?_
            intro t ht
            have ht_nonneg : 0 ≤ t := le_of_lt ht
            simp [putnam_1969_a4_term, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
      _ = (1 / (n.factorial : ℝ)) *
          (∫ t in Ioi (0 : ℝ), t^n * Real.exp (-(((n : ℝ) + 1) * t))) := by
            rw [integral_const_mul]
  rw [hnorm, hbase, Real.Gamma_nat_eq_factorial n]
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

private lemma putnam_1969_a4_summable_norm_values :
    Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ summable_geometric_two
  intro n
  by_cases hn0 : n = 0
  · subst n
    norm_num
  · have hn1 : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn0)
    have hden : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have hnat : (2 : ℕ) ≤ n + 1 := Nat.succ_le_succ hn1
      exact_mod_cast hnat
    have hbase : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden
    have hpow :
        (1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ ((1 : ℝ) / 2) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hbase (n + 1)
    calc
      (1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1)
          = (1 / ((n : ℝ) + 1)) ^ (n + 1) := by
              rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
      _ ≤ ((1 : ℝ) / 2) ^ (n + 1) := hpow
      _ ≤ ((1 : ℝ) / 2) ^ n := by
        rw [pow_succ]
        have hnonneg : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
        nlinarith

private lemma putnam_1969_a4_hasSum_integral_nat :
    HasSum putnam_1969_a4_seq (∫ x in Ioo (0 : ℝ) 1, x^x) := by
  have hnorm_sum :
      Summable fun n : ℕ =>
        ∫ t, ‖putnam_1969_a4_term n t‖ ∂(volume.restrict (Ioi (0 : ℝ))) := by
    simpa using putnam_1969_a4_summable_norm_values.congr
      (fun n => (putnam_1969_a4_integral_norm_term n).symm)
  have htermwise := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun n t => putnam_1969_a4_term n t)
    putnam_1969_a4_term_integrable hnorm_sum
  have htarget :
      (∫ t, (∑' n : ℕ, putnam_1969_a4_term n t) ∂(volume.restrict (Ioi (0 : ℝ)))) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(t * Real.exp (-t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    exact (putnam_1969_a4_integrand_hasSum t).tsum_eq
  have hsum_integral : HasSum putnam_1969_a4_seq
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(t * Real.exp (-t)))) := by
    convert htermwise using 1
    · ext n
      exact (putnam_1969_a4_integral_term n).symm
    · exact htarget.symm
  simpa [putnam_1969_a4_integral_subst] using hsum_integral

private lemma putnam_1969_a4_zpow_term_eq_seq (k : ℕ) :
    (-1 : ℝ) ^ ((1 : ℤ) + (k : ℤ) + 1) *
        (((1 : ℤ) + (k : ℤ) : ℝ) ^ (-(k : ℤ) + -1)) =
      putnam_1969_a4_seq k := by
  have hsign : (-1 : ℝ) ^ ((1 : ℤ) + (k : ℤ) + 1) = (-1 : ℝ)^k := by
    rw [show (1 : ℤ) + (k : ℤ) + 1 = (k : ℤ) + 2 by ring]
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num [zpow_natCast]
  have hpow : (((1 : ℤ) + (k : ℤ) : ℝ) ^ (-(k : ℤ) + -1)) =
      (1 / ((k : ℝ) + 1)) ^ ((k : ℝ) + 1) := by
    rw [show -(k : ℤ) + -1 = -((1 : ℤ) + (k : ℤ)) by ring]
    rw [_root_.zpow_neg]
    rw [show ((1 : ℤ) + (k : ℤ)) = ((1 + k : ℕ) : ℤ) by omega]
    rw [zpow_natCast]
    rw [← inv_pow]
    rw [show (((1 : ℤ) + (k : ℤ) : ℝ)) = ((k : ℝ) + 1) by
      norm_num [Int.cast_add]
      ring_nf]
    rw [show ((k : ℝ) + 1) = ((1 + k : ℕ) : ℝ) by
      norm_num [Nat.cast_add]
      ring_nf]
    rw [← Real.rpow_natCast]
    simp [one_div]
  rw [putnam_1969_a4_seq, hsign, hpow]

private lemma putnam_1969_a4_int_sum_nat_eq_range (n : ℕ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), (-1 : ℝ)^(i+1)*(i : ℝ)^(-i)) =
      ∑ k ∈ Finset.range n, putnam_1969_a4_seq k := by
  rw [Int.Icc_eq_finset_map]
  rw [Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  simp
  apply Finset.sum_congr rfl
  intro k hk
  simpa [add_comm, add_left_comm, add_assoc] using putnam_1969_a4_zpow_term_eq_seq k

private lemma putnam_1969_a4_int_sum_eq_range_toNat (z : ℤ) (hz : 0 ≤ z) :
    (∑ i ∈ Finset.Icc (1 : ℤ) z, (-1 : ℝ)^(i+1)*(i : ℝ)^(-i)) =
      ∑ k ∈ Finset.range z.toNat, putnam_1969_a4_seq k := by
  have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  rw [← hzcast]
  exact putnam_1969_a4_int_sum_nat_eq_range z.toNat

private lemma putnam_1969_a4_tendsto_int_toNat_atTop :
    Tendsto (fun z : ℤ => z.toNat) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℤ), ?_⟩
  intro z hz
  have hz0 : 0 ≤ z := by
    exact le_trans (by exact_mod_cast Nat.zero_le b) hz
  exact (Int.le_toNat hz0).2 hz

/--
Show that $\int_0^1 x^x dx = \sum_{n=1}^{\infty} (-1)^{n+1}n^{-n}$.
-/
theorem putnam_1969_a4
: Tendsto (fun n => ∑ i ∈ Finset.Icc (1 : ℤ) n, (-1)^(i+1)*(i : ℝ)^(-i)) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, x^x)) :=
by
  have hNat := putnam_1969_a4_hasSum_integral_nat.tendsto_sum_nat
  have hComp :
      Tendsto (fun z : ℤ => ∑ k ∈ Finset.range z.toNat, putnam_1969_a4_seq k)
        atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, x^x)) := by
    exact hNat.comp putnam_1969_a4_tendsto_int_toNat_atTop
  refine Filter.Tendsto.congr' ?_ hComp
  filter_upwards [Ici_mem_atTop (0 : ℤ)] with z hz
  exact (putnam_1969_a4_int_sum_eq_range_toNat z hz).symm
