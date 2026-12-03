import Mathlib

open Set Topology Filter

noncomputable abbrev putnam_1979_b2_solution : ℝ × ℝ → ℝ :=
  fun (a, b) => Real.exp (-1) * (b ^ b / a ^ a) ^ (1 / (b - a))

private noncomputable def putnam_1979_b2_closed (a b t : ℝ) : ℝ :=
  (b ^ (t + 1) - a ^ (t + 1)) / ((b - a) * (t + 1))

private noncomputable def putnam_1979_b2_logClosed (a b t : ℝ) : ℝ :=
  Real.log (b ^ (t + 1) - a ^ (t + 1)) - Real.log (b - a) - Real.log (t + 1)

private noncomputable def putnam_1979_b2_logClosedDeriv (a b t : ℝ) : ℝ :=
  (b ^ (t + 1) * Real.log b - a ^ (t + 1) * Real.log a) /
      (b ^ (t + 1) - a ^ (t + 1)) - 1 / (t + 1)

private lemma putnam_1979_b2_integral_eq_closed {a b t : ℝ}
    (hab : a < b) (ht : -1 < t) :
    (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) =
      putnam_1979_b2_closed a b t := by
  have hba_pos : 0 < b - a := by linarith
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  have ht1_ne : t + 1 ≠ 0 := ne_of_gt (by linarith : 0 < t + 1)
  have hlin : ∀ x : ℝ, b * x + a * (1 - x) = (b - a) * x + a := by
    intro x
    ring
  simp_rw [hlin]
  have hset : (∫ x in Icc (0 : ℝ) 1, ((b - a) * x + a) ^ t) =
      ∫ x in (0 : ℝ)..1, ((b - a) * x + a) ^ t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  rw [hset]
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun y : ℝ => y ^ t)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := b - a) hba_ne a
  rw [hcomp]
  rw [show (b - a) * (0 : ℝ) + a = a by ring]
  rw [show (b - a) * (1 : ℝ) + a = b by ring]
  rw [integral_rpow (a := a) (b := b) (r := t) (Or.inl ht)]
  rw [smul_eq_mul]
  unfold putnam_1979_b2_closed
  field_simp [hba_ne, ht1_ne]

private lemma putnam_1979_b2_closed_pos {a b t : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : -1 < t) :
    0 < putnam_1979_b2_closed a b t := by
  have ht1 : 0 < t + 1 := by linarith
  have hpow_lt : a ^ (t + 1) < b ^ (t + 1) := Real.rpow_lt_rpow ha.le hab ht1
  have hnum_pos : 0 < b ^ (t + 1) - a ^ (t + 1) := sub_pos.mpr hpow_lt
  have hden_pos : 0 < (b - a) * (t + 1) := mul_pos (sub_pos.mpr hab) ht1
  unfold putnam_1979_b2_closed
  exact div_pos hnum_pos hden_pos

private lemma putnam_1979_b2_log_closed_eq {a b t : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : -1 < t) :
    Real.log (putnam_1979_b2_closed a b t) = putnam_1979_b2_logClosed a b t := by
  have ht1 : 0 < t + 1 := by linarith
  have hpow_lt : a ^ (t + 1) < b ^ (t + 1) := Real.rpow_lt_rpow ha.le hab ht1
  have hnum_ne : b ^ (t + 1) - a ^ (t + 1) ≠ 0 := ne_of_gt (sub_pos.mpr hpow_lt)
  have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have ht1_ne : t + 1 ≠ 0 := ne_of_gt ht1
  unfold putnam_1979_b2_closed putnam_1979_b2_logClosed
  rw [Real.log_div hnum_ne (mul_ne_zero hba_ne ht1_ne)]
  rw [Real.log_mul hba_ne ht1_ne]
  ring

private lemma putnam_1979_b2_hasDerivAt_logClosed {a b t : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : -1 < t) :
    HasDerivAt (fun u : ℝ => putnam_1979_b2_logClosed a b u)
      (putnam_1979_b2_logClosedDeriv a b t) t := by
  have hb : 0 < b := lt_trans ha hab
  have ht1 : 0 < t + 1 := by linarith
  have hpow_lt : a ^ (t + 1) < b ^ (t + 1) := Real.rpow_lt_rpow ha.le hab ht1
  have hnum_ne : b ^ (t + 1) - a ^ (t + 1) ≠ 0 := ne_of_gt (sub_pos.mpr hpow_lt)
  have ht1_ne : t + 1 ≠ 0 := ne_of_gt ht1
  have hbder : HasDerivAt (fun u : ℝ => b ^ (u + 1)) (b ^ (t + 1) * Real.log b) t := by
    simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id t).add_const (1 : ℝ)).const_rpow hb)
  have hader : HasDerivAt (fun u : ℝ => a ^ (u + 1)) (a ^ (t + 1) * Real.log a) t := by
    simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id t).add_const (1 : ℝ)).const_rpow ha)
  have hnum : HasDerivAt (fun u : ℝ => b ^ (u + 1) - a ^ (u + 1))
      (b ^ (t + 1) * Real.log b - a ^ (t + 1) * Real.log a) t :=
    hbder.sub hader
  have hlognum : HasDerivAt (fun u : ℝ => Real.log (b ^ (u + 1) - a ^ (u + 1)))
      ((b ^ (t + 1) * Real.log b - a ^ (t + 1) * Real.log a) /
        (b ^ (t + 1) - a ^ (t + 1))) t := by
    simpa [div_eq_mul_inv] using hnum.log hnum_ne
  have hlogden : HasDerivAt (fun u : ℝ => Real.log (u + 1)) (1 / (t + 1)) t := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id t).add_const (1 : ℝ)).log ht1_ne)
  unfold putnam_1979_b2_logClosed putnam_1979_b2_logClosedDeriv
  convert (hlognum.sub (hasDerivAt_const t (Real.log (b - a)))).sub hlogden using 1
  ring

private lemma putnam_1979_b2_logClosed_zero {a b : ℝ} :
    putnam_1979_b2_logClosed a b 0 = 0 := by
  unfold putnam_1979_b2_logClosed
  rw [zero_add, Real.rpow_one, Real.rpow_one, Real.log_one]
  ring

private lemma putnam_1979_b2_logClosedDeriv_zero {a b : ℝ} :
    putnam_1979_b2_logClosedDeriv a b 0 =
      (b * Real.log b - a * Real.log a) / (b - a) - 1 := by
  unfold putnam_1979_b2_logClosedDeriv
  rw [zero_add, Real.rpow_one, Real.rpow_one]
  norm_num

private lemma putnam_1979_b2_log_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun t : ℝ => putnam_1979_b2_logClosed a b t / t) (𝓝[≠] (0 : ℝ))
      (𝓝 ((b * Real.log b - a * Real.log a) / (b - a) - 1)) := by
  have hder := putnam_1979_b2_hasDerivAt_logClosed (a := a) (b := b) (t := 0) ha hab
    (by norm_num)
  rw [putnam_1979_b2_logClosedDeriv_zero] at hder
  have hslope := hder.tendsto_slope_zero
  have hzero := putnam_1979_b2_logClosed_zero (a := a) (b := b)
  refine hslope.congr' ?_
  filter_upwards with t
  simp [hzero, div_eq_inv_mul, mul_comm]

private lemma putnam_1979_b2_exp_limit_eq_solution {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.exp ((b * Real.log b - a * Real.log a) / (b - a) - 1) =
      putnam_1979_b2_solution (a, b) := by
  have hb : 0 < b := lt_trans ha hab
  have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hbase_pos : 0 < b ^ b / a ^ a :=
    div_pos (Real.rpow_pos_of_pos hb b) (Real.rpow_pos_of_pos ha a)
  have hlogbase : Real.log (b ^ b / a ^ a) = b * Real.log b - a * Real.log a := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hb b))
      (ne_of_gt (Real.rpow_pos_of_pos ha a))]
    rw [Real.log_rpow hb b, Real.log_rpow ha a]
  change Real.exp ((b * Real.log b - a * Real.log a) / (b - a) - 1) =
    Real.exp (-1) * (b ^ b / a ^ a) ^ (1 / (b - a))
  rw [Real.rpow_def_of_pos hbase_pos]
  rw [← Real.exp_add]
  congr 1
  rw [hlogbase]
  field_simp [hba_ne]
  ring

/--
If $0 < a < b$, find $$\lim_{t \to 0} \left( \int_{0}^{1}(bx + a(1-x))^t dx \right)^{\frac{1}{t}}$$ in terms of $a$ and $b$.
-/
theorem putnam_1979_b2
: ∀ a b : ℝ, 0 < a ∧ a < b → Tendsto (fun t : ℝ => (∫ x in Icc 0 1, (b*x + a*(1 - x))^t)^(1/t)) (𝓝[≠] 0) (𝓝 (putnam_1979_b2_solution (a, b))) :=
by
  intro a b habs
  rcases habs with ⟨ha, hab⟩
  let L : ℝ := (b * Real.log b - a * Real.log a) / (b - a) - 1
  have hloglim : Tendsto (fun t : ℝ => putnam_1979_b2_logClosed a b t / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    simpa [L] using putnam_1979_b2_log_tendsto (a := a) (b := b) ha hab
  have hexplim : Tendsto (fun t : ℝ => Real.exp (putnam_1979_b2_logClosed a b t / t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp L)) :=
    (Real.continuous_exp.tendsto L).comp hloglim
  have hsol : Real.exp L = putnam_1979_b2_solution (a, b) := by
    simpa [L] using putnam_1979_b2_exp_limit_eq_solution (a := a) (b := b) ha hab
  have hexplim_sol :
      Tendsto (fun t : ℝ => Real.exp (putnam_1979_b2_logClosed a b t / t))
        (𝓝[≠] (0 : ℝ)) (𝓝 (putnam_1979_b2_solution (a, b))) := by
    simpa [hsol] using hexplim
  have heq : (fun t : ℝ =>
      (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) ^ (1 / t)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => Real.exp (putnam_1979_b2_logClosed a b t / t)) := by
    have ht_event : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), -1 < t :=
      (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht_event] with t ht
    have hint := putnam_1979_b2_integral_eq_closed (a := a) (b := b) (t := t) hab ht
    have hpos := putnam_1979_b2_closed_pos (a := a) (b := b) (t := t) ha hab ht
    have hlog := putnam_1979_b2_log_closed_eq (a := a) (b := b) (t := t) ha hab ht
    rw [hint]
    rw [Real.rpow_def_of_pos hpos]
    rw [hlog]
    congr 1
    ring
  exact hexplim_sol.congr' heq.symm
