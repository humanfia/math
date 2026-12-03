import Mathlib

open Set MeasureTheory

private lemma putnam_1972_a6_poly (x : ℝ) (N : ℕ) :
    (2 * x - 1) ^ N =
      ∑ m ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ (m + N) * (2 : ℝ) ^ m * (N.choose m : ℝ)) * x ^ m := by
  rw [sub_pow]
  apply Finset.sum_congr rfl
  intro m _hm
  ring_nf

private lemma putnam_1972_a6_binomial_integral
    (f : ℝ → ℝ) (N : ℕ)
    (hfintegrable : IntegrableOn f (Icc (0 : ℝ) 1))
    (hmom : ∀ k < N, ∫ x in Icc (0 : ℝ) 1, x ^ k * f x = 0)
    (hlast : ∫ x in Icc (0 : ℝ) 1, x ^ N * f x = 1) :
    ∫ x in Icc (0 : ℝ) 1, (2 * x - 1) ^ N * f x = (2 : ℝ) ^ N := by
  let c : ℕ → ℝ := fun m => (-1 : ℝ) ^ (m + N) * (2 : ℝ) ^ m * (N.choose m : ℝ)
  have hterm_int : ∀ m ∈ Finset.range (N + 1),
      Integrable (fun x : ℝ => c m * (x ^ m * f x)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro m _hm
    have hcont : ContinuousOn (fun x : ℝ => c m * x ^ m) (Icc (0 : ℝ) 1) := by
      fun_prop
    have hmul : IntegrableOn (fun x : ℝ => f x * (c m * x ^ m)) (Icc (0 : ℝ) 1) :=
      hfintegrable.mul_continuousOn hcont isCompact_Icc
    refine hmul.congr_fun_ae ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    exact ae_of_all _ (fun x _hx => by ring)
  calc
    ∫ x in Icc (0 : ℝ) 1, (2 * x - 1) ^ N * f x
        = ∫ x in Icc (0 : ℝ) 1,
            (∑ m ∈ Finset.range (N + 1), c m * x ^ m) * f x := by
            refine setIntegral_congr_fun measurableSet_Icc ?_
            intro x _hx
            change (2 * x - 1) ^ N * f x =
              (∑ m ∈ Finset.range (N + 1), c m * x ^ m) * f x
            rw [putnam_1972_a6_poly x N]
    _ = ∫ x in Icc (0 : ℝ) 1,
            ∑ m ∈ Finset.range (N + 1), c m * (x ^ m * f x) := by
            refine setIntegral_congr_fun measurableSet_Icc ?_
            intro x _hx
            change (∑ m ∈ Finset.range (N + 1), c m * x ^ m) * f x =
              ∑ m ∈ Finset.range (N + 1), c m * (x ^ m * f x)
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro m _hm
            ring
    _ = ∑ m ∈ Finset.range (N + 1), ∫ x in Icc (0 : ℝ) 1, c m * (x ^ m * f x) := by
            exact integral_finset_sum (Finset.range (N + 1)) hterm_int
    _ = ∑ m ∈ Finset.range (N + 1), c m * ∫ x in Icc (0 : ℝ) 1, x ^ m * f x := by
            apply Finset.sum_congr rfl
            intro m _hm
            rw [integral_const_mul]
    _ = (2 : ℝ) ^ N := by
            rw [Finset.sum_eq_single N]
            · dsimp [c]
              rw [hlast]
              norm_num
            · intro m hm hmne
              have hlt : m < N := by
                have hmle : m < N + 1 := Finset.mem_range.mp hm
                omega
              rw [hmom m hlt]
              ring
            · intro hnot
              exact (hnot (by simp)).elim

private lemma putnam_1972_a6_abs_integral_neg_one_one (N : ℕ) :
    ∫ x in (-1 : ℝ)..1, |x| ^ N = (2 : ℝ) / (N + 1) := by
  have hleft : ∫ x in (-1 : ℝ)..0, |x| ^ N = ∫ x in (0 : ℝ)..1, x ^ N := by
    calc
      ∫ x in (-1 : ℝ)..0, |x| ^ N = ∫ x in (-1 : ℝ)..0, (0 - 1 * x) ^ N := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        have hxI : x ∈ Icc (-1 : ℝ) 0 := by
          simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hx
        have hxle : x ≤ 0 := hxI.2
        change |x| ^ N = (0 - 1 * x) ^ N
        rw [abs_of_nonpos hxle]
        ring_nf
      _ = ∫ x in (0 : ℝ)..1, x ^ N := by
        simpa using (intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x ^ N)
          (one_ne_zero : (1 : ℝ) ≠ 0) (0 : ℝ) (a := (-1 : ℝ)) (b := 0))
  have hright : ∫ x in (0 : ℝ)..1, |x| ^ N = ∫ x in (0 : ℝ)..1, x ^ N := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    have hxnonneg : 0 ≤ x := hxI.1
    change |x| ^ N = x ^ N
    rw [abs_of_nonneg hxnonneg]
  have hleft_int : IntervalIntegrable (fun x : ℝ => |x| ^ N) volume (-1 : ℝ) 0 :=
    (by fun_prop : ContinuousOn (fun x : ℝ => |x| ^ N) (Icc (-1 : ℝ) 0)).intervalIntegrable_of_Icc
      (by norm_num)
  have hright_int : IntervalIntegrable (fun x : ℝ => |x| ^ N) volume 0 1 :=
    (by fun_prop : ContinuousOn (fun x : ℝ => |x| ^ N) (Icc (0 : ℝ) 1)).intervalIntegrable_of_Icc
      (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int
  rw [← hsplit, hleft, hright, integral_pow]
  norm_num
  field_simp
  ring

private lemma putnam_1972_a6_abs_poly_integral (N : ℕ) :
    ∫ x in (0 : ℝ)..1, |(2 * x - 1) ^ N| = (1 : ℝ) / (N + 1) := by
  calc
    ∫ x in (0 : ℝ)..1, |(2 * x - 1) ^ N| =
        ∫ x in (0 : ℝ)..1, |2 * x - 1| ^ N := by
        refine intervalIntegral.integral_congr ?_
        intro x _hx
        exact abs_pow (2 * x - 1) N
    _ = (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, |x| ^ N := by
        have hcomp :=
          (intervalIntegral.integral_comp_mul_add (fun x : ℝ => |x| ^ N)
            (show (2 : ℝ) ≠ 0 by norm_num) (-1 : ℝ) (a := (0 : ℝ)) (b := 1))
        convert hcomp using 1
        rw [smul_eq_mul]
        ring_nf
    _ = (1 : ℝ) / (N + 1) := by
        rw [putnam_1972_a6_abs_integral_neg_one_one N]
        field_simp

private theorem putnam_1972_a6_nat
    (f : ℝ → ℝ) (N : ℕ)
    (hfintegrable : IntegrableOn f (Icc (0 : ℝ) 1))
    (hmom : ∀ k < N, ∫ x in Icc (0 : ℝ) 1, x ^ k * f x = 0)
    (hlast : ∫ x in Icc (0 : ℝ) 1, x ^ N * f x = 1) :
    ∃ S, S ⊆ Icc (0 : ℝ) 1 ∧ MeasurableSet S ∧ volume S > 0 ∧
      ∀ x ∈ S, |f x| ≥ (2 : ℝ) ^ N * (N + 1) := by
  let M : ℝ := (2 : ℝ) ^ N * (N + 1)
  let E : Set ℝ := {x | M ≤ |f x|}
  let μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hEnullMeas : NullMeasurableSet E μI := by
    have hfmeas : AEMeasurable f μI := hfintegrable.aemeasurable
    exact nullMeasurableSet_le (aemeasurable_const (μ := μI)) hfmeas.abs
  have hEpos : μI E ≠ 0 := by
    intro hEzero
    have hnotE_I : ∀ᵐ x ∂μI, ¬ M ≤ |f x| := by
      rw [ae_iff]
      simpa [E] using hEzero
    have hnotE_Ioc : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), ¬ M ≤ |f x| :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hnotE_I
    have hle_ae : (fun x : ℝ => |(2 * x - 1) ^ N * f x|) ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        (fun x : ℝ => M * |(2 * x - 1) ^ N|) := by
      refine hnotE_Ioc.mono ?_
      intro x hx
      have hlt : |f x| < M := lt_of_not_ge hx
      calc
        |(2 * x - 1) ^ N * f x| = |(2 * x - 1) ^ N| * |f x| := by rw [abs_mul]
        _ ≤ |(2 * x - 1) ^ N| * M := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
        _ = M * |(2 * x - 1) ^ N| := by ring
    have hstrict_ne : (volume.restrict (Ioc (0 : ℝ) 1))
        {x | |(2 * x - 1) ^ N * f x| < M * |(2 * x - 1) ^ N|} ≠ 0 := by
      let J : Set ℝ := Ioo (0 : ℝ) (1 / 2 : ℝ)
      have hJEzero_restrict : μI (J ∩ E) = 0 :=
        measure_mono_null (by intro x hx; exact hx.2) hEzero
      have hJsubIcc : J ∩ E ⊆ Icc (0 : ℝ) 1 := by
        intro x hx
        have hxJ : x ∈ J := hx.1
        exact ⟨le_of_lt hxJ.1, by nlinarith [hxJ.2]⟩
      have hJEzero : volume (J ∩ E) = 0 := by
        rw [← Measure.restrict_eq_self volume hJsubIcc]
        exact hJEzero_restrict
      have hJdiff : volume (J \ E) = volume J := measure_diff_null' hJEzero
      have hJpos : volume J ≠ 0 := by
        rw [Real.volume_Ioo]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) - 0))
      have hJdiff_ne : volume (J \ E) ≠ 0 := by
        rw [hJdiff]
        exact hJpos
      by_contra hstrict_zero
      have hsub_strict : J \ E ⊆ {x | |(2 * x - 1) ^ N * f x| < M * |(2 * x - 1) ^ N|} := by
        intro x hx
        have hxJ : x ∈ J := hx.1
        have hxnotE : x ∉ E := hx.2
        have hflt : |f x| < M := lt_of_not_ge hxnotE
        have hbase : 2 * x - 1 ≠ 0 := by
          nlinarith [hxJ.2]
        have hPpos : 0 < |(2 * x - 1) ^ N| := abs_pos.mpr (pow_ne_zero N hbase)
        calc
          |(2 * x - 1) ^ N * f x| = |(2 * x - 1) ^ N| * |f x| := by rw [abs_mul]
          _ < |(2 * x - 1) ^ N| * M := mul_lt_mul_of_pos_left hflt hPpos
          _ = M * |(2 * x - 1) ^ N| := by ring
      have hsub_ioc : J \ E ⊆ Ioc (0 : ℝ) 1 := by
        intro x hx
        have hxJ : x ∈ J := hx.1
        exact ⟨hxJ.1, by nlinarith [hxJ.2]⟩
      have hzero_restrict : (volume.restrict (Ioc (0 : ℝ) 1)) (J \ E) = 0 :=
        measure_mono_null hsub_strict hstrict_zero
      have hzero_volume : volume (J \ E) = 0 := by
        rw [← Measure.restrict_eq_self volume hsub_ioc]
        exact hzero_restrict
      exact hJdiff_ne hzero_volume
    have hPf_integrable_on : IntegrableOn (fun x : ℝ => (2 * x - 1) ^ N * f x) (Icc (0 : ℝ) 1) := by
      have hcont : ContinuousOn (fun x : ℝ => (2 * x - 1) ^ N) (Icc (0 : ℝ) 1) := by
        fun_prop
      have hmul : IntegrableOn (fun x : ℝ => f x * (2 * x - 1) ^ N) (Icc (0 : ℝ) 1) :=
        hfintegrable.mul_continuousOn hcont isCompact_Icc
      refine hmul.congr_fun_ae ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      exact ae_of_all _ (fun x _hx => by ring)
    have habs_int : IntervalIntegrable (fun x : ℝ => |(2 * x - 1) ^ N * f x|) volume (0 : ℝ) 1 := by
      have h : IntegrableOn (fun x : ℝ => |(2 * x - 1) ^ N * f x|) (Icc (0 : ℝ) 1) := by
        simpa [Real.norm_eq_abs] using hPf_integrable_on.norm
      have h' : IntegrableOn (fun x : ℝ => |(2 * x - 1) ^ N * f x|) (uIcc (0 : ℝ) 1) := by
        simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using h
      exact h'.intervalIntegrable
    have hbound_int : IntervalIntegrable (fun x : ℝ => M * |(2 * x - 1) ^ N|) volume (0 : ℝ) 1 :=
      (by fun_prop : ContinuousOn (fun x : ℝ => M * |(2 * x - 1) ^ N|) (Icc (0 : ℝ) 1)).intervalIntegrable_of_Icc
        zero_le_one
    have hstrict_int :
        (∫ x in (0 : ℝ)..1, |(2 * x - 1) ^ N * f x|) <
          ∫ x in (0 : ℝ)..1, M * |(2 * x - 1) ^ N| :=
      intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero
        zero_le_one habs_int hbound_int hle_ae hstrict_ne
    have hright_eval : (∫ x in (0 : ℝ)..1, M * |(2 * x - 1) ^ N|) = (2 : ℝ) ^ N := by
      rw [intervalIntegral.integral_const_mul, putnam_1972_a6_abs_poly_integral N]
      dsimp [M]
      field_simp
    have hPint_set := putnam_1972_a6_binomial_integral f N hfintegrable hmom hlast
    have hPint_interval : ∫ x in (0 : ℝ)..1, (2 * x - 1) ^ N * f x = (2 : ℝ) ^ N := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact hPint_set
    have hleft_bound : (2 : ℝ) ^ N ≤ ∫ x in (0 : ℝ)..1, |(2 * x - 1) ^ N * f x| := by
      calc
        (2 : ℝ) ^ N = |(2 : ℝ) ^ N| := by rw [abs_of_nonneg (by positivity)]
        _ = |∫ x in (0 : ℝ)..1, (2 * x - 1) ^ N * f x| := by rw [hPint_interval]
        _ ≤ ∫ x in (0 : ℝ)..1, |(2 * x - 1) ^ N * f x| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hlt_self : (2 : ℝ) ^ N < (2 : ℝ) ^ N :=
      lt_of_le_of_lt hleft_bound (hstrict_int.trans_eq hright_eval)
    exact (lt_irrefl ((2 : ℝ) ^ N)) hlt_self
  rcases hEnullMeas.exists_measurable_subset_ae_eq with ⟨T, hTE, hTmeas, hTae⟩
  refine ⟨T ∩ Icc (0 : ℝ) 1, ?_, ?_, ?_, ?_⟩
  · exact inter_subset_right
  · exact hTmeas.inter measurableSet_Icc
  · have hμT_eq : μI T = μI E := measure_congr hTae
    have hμT_pos : 0 < μI T := by
      rw [hμT_eq]
      exact pos_iff_ne_zero.mpr hEpos
    simpa [μI, Measure.restrict_apply hTmeas] using hμT_pos
  · intro x hx
    exact hTE hx.1

/--
Let $f$ be an integrable function in $0 \leq x \leq 1$ and suppose for all $0 \leq i \leq n-1, \int_0^1 x^i f(x) dx = 0$. Further suppose that $\int_0^1 x^n f(x) dx = 1$. Show that $|f(x)| \geq 2^n(n+1)$ on a set of positive measure.
-/
theorem putnam_1972_a6
(f : ℝ → ℝ)
(n : ℤ)
(hn : n ≥ 0)
(hfintegrable: IntegrableOn f (Icc 0 1))
(hfint : ∀ i ∈ Icc 0 (n-1), ∫ x in Icc 0 1, x^i*(f x) = 0)
(hfintlast : ∫ x in Icc 0 1, x^n*(f x) = 1)
: ∃ S, S ⊆ Icc (0 : ℝ) 1 ∧ MeasurableSet S ∧ volume S > 0 ∧ ∀ x ∈ S, |f x| ≥ 2^n * (n + 1) :=
by
  let N : ℕ := n.toNat
  have hnN : ((N : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  have hmom : ∀ k < N, ∫ x in Icc (0 : ℝ) 1, x ^ k * f x = 0 := by
    intro k hk
    have hk_mem : (k : ℤ) ∈ Icc 0 (n - 1) := by
      constructor
      · exact Int.natCast_nonneg k
      · rw [← hnN]
        omega
    exact hfint (k : ℤ) hk_mem
  have hlast : ∫ x in Icc (0 : ℝ) 1, x ^ N * f x = 1 := by
    have h := hfintlast
    rw [← hnN] at h
    exact h
  rcases putnam_1972_a6_nat f N hfintegrable hmom hlast with
    ⟨S, hSsub, hSmeas, hSpos, hSbound⟩
  refine ⟨S, hSsub, hSmeas, hSpos, ?_⟩
  intro x hx
  have hthreshold : (2 : ℝ) ^ N * (N + 1) = (2 : ℝ) ^ n * (n + 1) := by
    symm
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ N := by
      rw [← hnN]
      exact zpow_natCast (2 : ℝ) N
    have hnreal : ((N : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hnN
    rw [hpow, ← hnreal]
  simpa [hthreshold] using hSbound x hx
