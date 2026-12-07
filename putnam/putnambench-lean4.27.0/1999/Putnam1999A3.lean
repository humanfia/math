import Mathlib

open Filter Topology Metric

private lemma putnam_1999_a3_term_tendsto_zero {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, u n) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 0) := by
  have hsucc : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), u n) atTop (𝓝 L) := by
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 h
  have hdiff := hsucc.sub h
  simpa [Finset.sum_range_succ] using hdiff

private lemma putnam_1999_a3_hasFPowerSeriesAt_of_tendsto
    {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf' : ∀ᶠ x in 𝓝 0,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (a n) * x ^ n) atTop (𝓝 (f x))) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  rw [hasFPowerSeriesAt_iff]
  rcases Metric.eventually_nhds_iff.mp hf' with ⟨ε, hεpos, hε⟩
  rcases exists_between hεpos with ⟨y, hypos, hyltε⟩
  have hydist : dist y 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hypos]
    exact hyltε
  have hyconv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (a n) * y ^ n)
      atTop (𝓝 (f y)) := hε hydist
  have hterm_y : Tendsto (fun n : ℕ => (a n) * y ^ n) atTop (𝓝 0) :=
    putnam_1999_a3_term_tendsto_zero hyconv
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖(a n) * y ^ n‖) :=
    (Filter.Tendsto.norm hterm_y).bddAbove_range
  rcases bddAbove_def.mp hbdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ n : ℕ, ‖(a n) * y ^ n‖ ≤ C' := by
    intro n
    exact le_trans (hC _ ⟨n, rfl⟩) (le_max_left C 0)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hypos] with x hx
  have hxnorm : ‖x‖ < y := by
    simpa [Real.dist_eq] using hx
  have hxε : dist x 0 < ε := lt_trans hx hyltε
  have hxconv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (a n) * x ^ n)
      atTop (𝓝 (f x)) := hε hxε
  let q : ℝ := ‖x‖ / y
  have hq_nonneg : 0 ≤ q := by
    exact div_nonneg (norm_nonneg x) hypos.le
  have hq_lt_one : q < 1 := by
    rw [div_lt_iff₀ hypos]
    simpa [q] using hxnorm
  have hgeom : Summable fun n : ℕ => C' * q ^ n := by
    exact (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left C'
  have hnorm_le : ∀ n : ℕ,
      ‖x ^ n • (FormalMultilinearSeries.ofScalars ℝ a).coeff n‖ ≤ C' * q ^ n := by
    intro n
    have hCny : ‖a n‖ * y ^ n ≤ C' := by
      have := hC' n
      simpa [norm_mul, norm_pow, Real.norm_of_nonneg hypos.le, mul_comm] using this
    calc
      ‖x ^ n • (FormalMultilinearSeries.ofScalars ℝ a).coeff n‖
          = ‖a n‖ * ‖x‖ ^ n := by
            simp [FormalMultilinearSeries.coeff_ofScalars, norm_mul, norm_pow, mul_comm]
      _ = (‖a n‖ * y ^ n) * q ^ n := by
            simp only [q]
            rw [div_pow]
            field_simp [pow_ne_zero n hypos.ne']
      _ ≤ C' * q ^ n := by
            exact mul_le_mul_of_nonneg_right hCny (pow_nonneg hq_nonneg n)
  have hsumm_norm :
      Summable fun n : ℕ => ‖x ^ n • (FormalMultilinearSeries.ofScalars ℝ a).coeff n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm_le hgeom
  refine (hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm).2 ?_
  simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm, zero_add] using hxconv

private def putnam_1999_a3_pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * putnam_1999_a3_pell (n + 1) + putnam_1999_a3_pell n

private lemma putnam_1999_a3_pell_add_one (m n : ℕ) :
    putnam_1999_a3_pell (m + n + 1) =
      putnam_1999_a3_pell (m + 1) * putnam_1999_a3_pell (n + 1) +
        putnam_1999_a3_pell m * putnam_1999_a3_pell n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [putnam_1999_a3_pell]
  | one =>
      rw [show m + 1 + 1 = m + 2 by omega]
      simp [putnam_1999_a3_pell]
      ring
  | more n ih ih1 =>
      rw [show m + (n + 2) + 1 = (m + n + 1) + 2 by omega]
      rw [putnam_1999_a3_pell]
      rw [show (m + n + 1) + 1 = m + (n + 1) + 1 by omega]
      rw [ih1, ih]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega]
      rw [putnam_1999_a3_pell]
      rw [putnam_1999_a3_pell]
      rw [show n + 1 + 1 = n + 2 by omega]
      rw [putnam_1999_a3_pell]
      ring

private lemma putnam_1999_a3_pell_sq_add (k : ℕ) :
    putnam_1999_a3_pell k ^ 2 + putnam_1999_a3_pell (k + 1) ^ 2 =
      putnam_1999_a3_pell (2 * k + 1) := by
  rw [show 2 * k + 1 = k + (k + 1) by omega]
  have h := (putnam_1999_a3_pell_add_one k k).symm
  simpa [pow_two, add_comm, mul_comm] using h

private noncomputable def putnam_1999_a3_coeff (n : ℕ) : ℝ :=
  (((1 + Real.sqrt 2) ^ (n + 1)) - ((1 - Real.sqrt 2) ^ (n + 1))) / (2 * Real.sqrt 2)

private lemma putnam_1999_a3_coeff_zero : putnam_1999_a3_coeff 0 = 1 := by
  norm_num [putnam_1999_a3_coeff]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  norm_num

private lemma putnam_1999_a3_coeff_one : putnam_1999_a3_coeff 1 = 2 := by
  norm_num [putnam_1999_a3_coeff]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  ring_nf

private lemma putnam_1999_a3_sqrt2_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private lemma putnam_1999_a3_sqrt2_cube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
  rw [show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring]
  rw [putnam_1999_a3_sqrt2_sq]

private lemma putnam_1999_a3_coeff_rec (n : ℕ) :
    putnam_1999_a3_coeff (n + 2) =
      2 * putnam_1999_a3_coeff (n + 1) + putnam_1999_a3_coeff n := by
  unfold putnam_1999_a3_coeff
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  ring_nf
  rw [putnam_1999_a3_sqrt2_cube, putnam_1999_a3_sqrt2_sq]
  ring

private lemma putnam_1999_a3_coeff_eq_pell_succ (n : ℕ) :
    putnam_1999_a3_coeff n = (putnam_1999_a3_pell (n + 1) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [putnam_1999_a3_coeff_zero, putnam_1999_a3_pell]
  | one => simp [putnam_1999_a3_coeff_one, putnam_1999_a3_pell]
  | more n ih ih1 =>
      rw [putnam_1999_a3_coeff_rec n, ih1, ih]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega]
      simp [putnam_1999_a3_pell]

private lemma putnam_1999_a3_coeff_sq_add (n : ℕ) :
    putnam_1999_a3_coeff n ^ 2 + putnam_1999_a3_coeff (n + 1) ^ 2 =
      putnam_1999_a3_coeff (2 * n + 2) := by
  rw [putnam_1999_a3_coeff_eq_pell_succ n,
    putnam_1999_a3_coeff_eq_pell_succ (n + 1),
    putnam_1999_a3_coeff_eq_pell_succ (2 * n + 2)]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (putnam_1999_a3_pell_sq_add (n + 1))
  norm_num at h
  rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by omega] at h
  exact h

private lemma putnam_1999_a3_beta_ne : (1 - Real.sqrt 2 : ℝ) ≠ 0 := by
  intro h
  nlinarith [putnam_1999_a3_sqrt2_sq]

private lemma putnam_1999_a3_den_factor (x : ℝ) :
    1 - 2 * x - x ^ 2 =
      -(((1 + Real.sqrt 2)⁻¹ - x) * ((1 - Real.sqrt 2)⁻¹ - x)) := by
  field_simp [show (1 + Real.sqrt 2) ≠ 0 by positivity, putnam_1999_a3_beta_ne]
  ring_nf
  rw [putnam_1999_a3_sqrt2_sq]
  ring

private lemma putnam_1999_a3_inv_diff :
    (1 - Real.sqrt 2)⁻¹ - (1 + Real.sqrt 2)⁻¹ = -2 * Real.sqrt 2 := by
  field_simp [show (1 + Real.sqrt 2) ≠ 0 by positivity, putnam_1999_a3_beta_ne]
  ring_nf
  rw [putnam_1999_a3_sqrt2_cube]
  ring

private lemma putnam_1999_a3_partial_fraction (x : ℝ)
    (h1 : (1 + Real.sqrt 2)⁻¹ - x ≠ 0)
    (h2 : (1 - Real.sqrt 2)⁻¹ - x ≠ 0) :
    1 / (1 - 2 * x - x ^ 2) =
      (1 / (2 * Real.sqrt 2)) * (1 / ((1 + Real.sqrt 2)⁻¹ - x)) -
        (1 / (2 * Real.sqrt 2)) * (1 / ((1 - Real.sqrt 2)⁻¹ - x)) := by
  let L1 : ℝ := (1 + Real.sqrt 2)⁻¹ - x
  let L2 : ℝ := (1 - Real.sqrt 2)⁻¹ - x
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hL1 : L1 ≠ 0 := h1
  have hL2 : L2 ≠ 0 := h2
  have hden : 1 - 2 * x - x ^ 2 = -(L1 * L2) := by
    simpa [L1, L2] using putnam_1999_a3_den_factor x
  have hdiff : L2 - L1 = -2 * Real.sqrt 2 := by
    simpa [L1, L2, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using putnam_1999_a3_inv_diff
  rw [hden]
  change 1 / (-(L1 * L2)) =
      (1 / (2 * Real.sqrt 2)) * (1 / L1) - (1 / (2 * Real.sqrt 2)) * (1 / L2)
  rw [show 1 / (-(L1 * L2)) = -1 / (L1 * L2) by
    field_simp [mul_ne_zero hL1 hL2]]
  rw [show (1 / (2 * Real.sqrt 2)) * (1 / L1) - (1 / (2 * Real.sqrt 2)) * (1 / L2)
      = (1 / (2 * Real.sqrt 2)) * ((L2 - L1) / (L1 * L2)) by
    field_simp [hL1, hL2]]
  rw [hdiff]
  field_simp [mul_ne_zero hL1 hL2, hs]

private lemma putnam_1999_a3_expansion :
    HasFPowerSeriesAt (fun x : ℝ => 1 / (1 - 2 * x - x ^ 2))
      (FormalMultilinearSeries.ofScalars ℝ putnam_1999_a3_coeff) 0 := by
  let s : ℝ := Real.sqrt 2
  let α : ℝ := 1 + s
  let β : ℝ := 1 - s
  let c : ℝ := 1 / (2 * s)
  have hα : α ≠ 0 := by positivity
  have hβ : β ≠ 0 := by simpa [β, s] using putnam_1999_a3_beta_ne
  have hsα : HasFPowerSeriesAt (fun x : ℝ => c * (1 / (α⁻¹ - x)))
      (c • FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => ((α⁻¹) ^ (n + 1))⁻¹)) 0 := by
    simpa [c] using
      ((Real.one_div_sub_hasFPowerSeriesOnBall_zero (r := α⁻¹) (inv_ne_zero hα)).const_smul
        (c := c)).hasFPowerSeriesAt
  have hsβ : HasFPowerSeriesAt (fun x : ℝ => (-c) * (1 / (β⁻¹ - x)))
      ((-c) • FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => ((β⁻¹) ^ (n + 1))⁻¹)) 0 := by
    simpa [c] using
      ((Real.one_div_sub_hasFPowerSeriesOnBall_zero (r := β⁻¹) (inv_ne_zero hβ)).const_smul
        (c := -c)).hasFPowerSeriesAt
  have hsum := hsα.add hsβ
  have hp : c • FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => ((α⁻¹) ^ (n + 1))⁻¹) +
        (-c) • FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => ((β⁻¹) ^ (n + 1))⁻¹) =
      FormalMultilinearSeries.ofScalars ℝ putnam_1999_a3_coeff := by
    ext n
    simp [FormalMultilinearSeries.coeff_ofScalars, putnam_1999_a3_coeff, c, α, β, s,
      div_eq_mul_inv, inv_pow]
    ring
  rw [← hp]
  refine hsum.congr ?_
  filter_upwards
    [isOpen_ne.mem_nhds (show (0 : ℝ) ≠ α⁻¹ by simpa using (inv_ne_zero hα).symm),
      isOpen_ne.mem_nhds (show (0 : ℝ) ≠ β⁻¹ by simpa using (inv_ne_zero hβ).symm)] with x hxα hxβ
  have h1 : (1 + Real.sqrt 2)⁻¹ - x ≠ 0 := by
    simpa [α, s] using sub_ne_zero.mpr hxα.symm
  have h2 : (1 - Real.sqrt 2)⁻¹ - x ≠ 0 := by
    simpa [β, s] using sub_ne_zero.mpr hxβ.symm
  simpa [α, β, s, c, sub_eq_add_neg] using (putnam_1999_a3_partial_fraction x h1 h2).symm

/--
Consider the power series expansion \[\frac{1}{1-2x-x^2} = \sum_{n=0}^\infty a_n x^n.\] Prove that, for each integer $n\geq 0$, there is an integer $m$ such that \[a_n^2 + a_{n+1}^2 = a_m .\]
-/
theorem putnam_1999_a3
    (f : ℝ → ℝ)
    (hf : f = fun x ↦ 1 / (1 - 2 * x - x ^ 2))
    (a : ℕ → ℝ)
    (hf' : ∀ᶠ x in 𝓝 0, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (a n) * x ^ n) atTop (𝓝 (f x)))
    (n : ℕ) :
    ∃ m : ℕ, (a n) ^ 2 + (a (n + 1)) ^ 2 = a m :=
  by
  have ha_series : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 :=
    putnam_1999_a3_hasFPowerSeriesAt_of_tendsto hf'
  have hcoeff_series : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ putnam_1999_a3_coeff) 0 := by
    refine putnam_1999_a3_expansion.congr ?_
    filter_upwards with x
    rw [hf]
  have hseries_eq :=
    ha_series.eq_formalMultilinearSeries hcoeff_series
  have ha_eq_coeff : ∀ k : ℕ, a k = putnam_1999_a3_coeff k := by
    intro k
    have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff k) hseries_eq
    simpa [FormalMultilinearSeries.coeff_ofScalars] using h
  refine ⟨2 * n + 2, ?_⟩
  rw [ha_eq_coeff n, ha_eq_coeff (n + 1), ha_eq_coeff (2 * n + 2)]
  exact putnam_1999_a3_coeff_sq_add n
