import Mathlib

open Set

private lemma putnam_2007_b2_left_plus (α M c : ℝ) :
    (∫ t in (0)..α, (c + M * (α - t))) = α * c + M * α ^ 2 / 2 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, integral_id]
  · simp [smul_eq_mul]
    ring_nf
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma putnam_2007_b2_left_minus (α M c : ℝ) :
    (∫ t in (0)..α, (c - M * (α - t))) = α * c - M * α ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, integral_id]
  · simp [smul_eq_mul]
    ring_nf
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma putnam_2007_b2_right_minus (α M c : ℝ) :
    (∫ t in α..1, (c - M * (t - α))) =
      (1 - α) * c - M * (1 - α) ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    integral_id, intervalIntegral.integral_const]
  · simp [smul_eq_mul]
    ring_nf
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma putnam_2007_b2_right_plus (α M c : ℝ) :
    (∫ t in α..1, (c + M * (t - α))) =
      (1 - α) * c + M * (1 - α) ^ 2 / 2 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    integral_id, intervalIntegral.integral_const]
  · simp [smul_eq_mul]
    ring_nf
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma putnam_2007_b2_diff_at_Ioo
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x := by
  intro x hx
  exact ((hf x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)

private lemma putnam_2007_b2_lipschitz_Ioo
    {f : ℝ → ℝ} {M x y : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hM : ∀ z ∈ Icc (0 : ℝ) 1, |deriv f z| ≤ M)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    |f x - f y| ≤ M * |x - y| := by
  have hdiff_Ioo : ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f z :=
    putnam_2007_b2_diff_at_Ioo hf
  rcases le_total x y with hxy | hyx
  · have hdiff : ∀ z ∈ Icc x y, DifferentiableAt ℝ f z := by
      intro z hz
      exact hdiff_Ioo z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
    have hbound : ∀ z ∈ Icc x y, ‖deriv f z‖ ≤ M := by
      intro z hz
      simpa [Real.norm_eq_abs] using
        hM z ⟨(lt_of_lt_of_le hx.1 hz.1).le, (lt_of_le_of_lt hz.2 hy.2).le⟩
    have h := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le hdiff hbound
      ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_sub_comm] using h
  · have hdiff : ∀ z ∈ Icc y x, DifferentiableAt ℝ f z := by
      intro z hz
      exact hdiff_Ioo z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
    have hbound : ∀ z ∈ Icc y x, ‖deriv f z‖ ≤ M := by
      intro z hz
      simpa [Real.norm_eq_abs] using
        hM z ⟨(lt_of_lt_of_le hy.1 hz.1).le, (lt_of_le_of_lt hz.2 hx.2).le⟩
    have h := (convex_Icc y x).norm_image_sub_le_of_norm_deriv_le hdiff hbound
      ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_sub_comm, mul_comm] using h

private lemma putnam_2007_b2_prefix_abs_bound
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hfint : ∫ x in (0)..1, f x = 0)
    (M : ℝ)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ M)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    |∫ x in (0)..α, f x| ≤ M * α * (1 - α) / 2 := by
  have h0α : 0 ≤ α := hα.1.le
  have hα1 : α ≤ 1 := hα.2.le
  have hone_sub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hfcont : ContinuousOn f (Icc (0 : ℝ) 1) := hf.continuousOn
  have hfint0α : IntervalIntegrable f MeasureTheory.volume 0 α := by
    exact (hfcont.mono (by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hα1⟩)).intervalIntegrable_of_Icc h0α
  have hfintα1 : IntervalIntegrable f MeasureTheory.volume α 1 := by
    exact (hfcont.mono (by
      intro x hx
      exact ⟨le_trans h0α hx.1, hx.2⟩)).intervalIntegrable_of_Icc hα1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hfint0α hfintα1
  have hright_eq : (∫ x in α..1, f x) = -∫ x in (0)..α, f x := by
    have hsum : (∫ x in (0)..α, f x) + ∫ x in α..1, f x = 0 := by
      simpa [hfint] using hsplit
    linarith
  let I : ℝ := ∫ x in (0)..α, f x
  have hlin0α_plus_int :
      IntervalIntegrable (fun t : ℝ => f α + M * (α - t)) MeasureTheory.volume 0 α := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hlin0α_minus_int :
      IntervalIntegrable (fun t : ℝ => f α - M * (α - t)) MeasureTheory.volume 0 α := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hlinα1_minus_int :
      IntervalIntegrable (fun t : ℝ => f α - M * (t - α)) MeasureTheory.volume α 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hlinα1_plus_int :
      IntervalIntegrable (fun t : ℝ => f α + M * (t - α)) MeasureTheory.volume α 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hdist_left :
      ∀ t ∈ Ioo (0 : ℝ) α, |f t - f α| ≤ M * (α - t) := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hα.2⟩
    have hlip := putnam_2007_b2_lipschitz_Ioo (f := f) (M := M) hf hM ht01 hα
    have habs : |t - α| = α - t := by
      calc
        |t - α| = -(t - α) := abs_of_nonpos (sub_nonpos.mpr ht.2.le)
        _ = α - t := by ring
    simpa [habs] using hlip
  have hdist_right :
      ∀ t ∈ Ioo α 1, |f t - f α| ≤ M * (t - α) := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hα.1 ht.1, ht.2⟩
    have hlip := putnam_2007_b2_lipschitz_Ioo (f := f) (M := M) hf hM ht01 hα
    have habs : |t - α| = t - α :=
      abs_of_nonneg (sub_nonneg.mpr ht.1.le)
    simpa [habs] using hlip
  have hleft_upper : I ≤ α * f α + M * α ^ 2 / 2 := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h0α hfint0α hlin0α_plus_int
      (by
        intro t ht
        have hle := (abs_le.mp (hdist_left t ht)).2
        linarith)
    dsimp [I]
    simpa [putnam_2007_b2_left_plus] using hmono
  have hright_lower : (1 - α) * f α - M * (1 - α) ^ 2 / 2 ≤ -I := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hα1 hlinα1_minus_int hfintα1
      (by
        intro t ht
        have hle := (abs_le.mp (hdist_right t ht)).1
        linarith)
    rw [putnam_2007_b2_right_minus] at hmono
    dsimp [I]
    rw [hright_eq] at hmono
    exact hmono
  have hleft_lower : α * f α - M * α ^ 2 / 2 ≤ I := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h0α hlin0α_minus_int hfint0α
      (by
        intro t ht
        have hle := (abs_le.mp (hdist_left t ht)).1
        linarith)
    rw [putnam_2007_b2_left_minus] at hmono
    dsimp [I]
    exact hmono
  have hright_upper : -I ≤ (1 - α) * f α + M * (1 - α) ^ 2 / 2 := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hα1 hfintα1 hlinα1_plus_int
      (by
        intro t ht
        have hle := (abs_le.mp (hdist_right t ht)).2
        linarith)
    rw [putnam_2007_b2_right_plus] at hmono
    dsimp [I]
    rw [hright_eq] at hmono
    exact hmono
  have hupper1 : (1 - α) * I ≤ (1 - α) * (α * f α + M * α ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hleft_upper hone_sub_nonneg
  have hupper2 : α * I ≤ α * (-((1 - α) * f α - M * (1 - α) ^ 2 / 2)) := by
    have hI : I ≤ -((1 - α) * f α - M * (1 - α) ^ 2 / 2) := by linarith
    exact mul_le_mul_of_nonneg_left hI h0α
  have hupper : I ≤ M * α * (1 - α) / 2 := by
    nlinarith
  have hlower1 : (1 - α) * (-I) ≤ (1 - α) * (-(α * f α - M * α ^ 2 / 2)) := by
    have hI : -I ≤ -(α * f α - M * α ^ 2 / 2) := by linarith
    exact mul_le_mul_of_nonneg_left hI hone_sub_nonneg
  have hlower2 : α * (-I) ≤ α * ((1 - α) * f α + M * (1 - α) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hright_upper h0α
  have hlower : -I ≤ M * α * (1 - α) / 2 := by
    nlinarith
  dsimp [I] at hupper hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

/--
Suppose that $f: [0,1] \to \mathbb{R}$ has a continuous derivative and that $\int_0^1 f(x)\,dx = 0$. Prove that for every $\alpha \in (0,1)$,
\[
\left| \int_0^\alpha f(x)\,dx \right| \leq \frac{1}{8} \max_{0 \leq x
\leq 1} |f'(x)|.
\]
-/
theorem putnam_2007_b2
(f : ℝ → ℝ)
(hf : ContDiffOn ℝ 1 f (Icc 0 1))
(hfint : ∫ x in (0)..1, f x = 0)
(max : ℝ)
(heqmax : ∃ x ∈ Icc (0 : ℝ) 1, |deriv f x| = max)
(hmaxub : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ max)
: (∀ α ∈ (Ioo (0 : ℝ) 1), |∫ x in (0)..α, f x| ≤ (1 / 8) * max) :=
by
  intro α hα
  have hmax_nonneg : 0 ≤ max := by
    rcases heqmax with ⟨x, hx, hxmax⟩
    rw [← hxmax]
    exact abs_nonneg (deriv f x)
  have hprefix := putnam_2007_b2_prefix_abs_bound f hf hfint max hmaxub hα
  have hquad : α * (1 - α) ≤ (1 / 4 : ℝ) := by
    nlinarith [sq_nonneg (α - 1 / 2)]
  have hscaled : max * (α * (1 - α)) ≤ max * (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_left hquad hmax_nonneg
  nlinarith
