import Submission.Helpers

open Set Filter MeasureTheory

open scoped ENNReal MeasureTheory Topology

namespace Submission.SecondMoment

lemma measurableSet_approxAddOrderOf (n : ℕ) (δ : ℝ) :
    MeasurableSet (approxAddOrderOf UnitAddCircle n δ) := by
  unfold approxAddOrderOf
  exact Metric.isOpen_thickening.measurableSet

lemma measurableSet_approximationEvent (δ : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (Helpers.approximationEvent δ n) := by
  by_cases hn : 0 < n
  · simp only [Helpers.approximationEvent, if_pos hn]
    exact measurableSet_approxAddOrderOf n (δ n)
  · simp [Helpers.approximationEvent, hn]

theorem finite_family_second_moment {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E : ι → Set α) (S : Finset ι)
    (hE : ∀ q, MeasurableSet (E q)) :
    (∑ q ∈ S, μ.real (E q)) ^ 2 ≤
      μ.real (⋃ q ∈ S, E q) * ∑ q ∈ S, ∑ r ∈ S, μ.real (E q ∩ E r) := by
  classical
  let indicator : ι → α → ℝ := fun q => (E q).indicator fun _ => 1
  let count : α → ℝ := fun x => ∑ q ∈ S, indicator q x
  let union : Set α := ⋃ q ∈ S, E q
  let support : α → ℝ := union.indicator fun _ => 1
  have hunion : MeasurableSet union :=
    S.measurableSet_biUnion fun q _ => hE q
  have hindicator_memLp (q : ι) : MemLp (indicator q) 2 μ := by
    exact memLp_indicator_const 2 (hE q).nullMeasurableSet 1 (Or.inr (measure_ne_top μ _))
  have hindicator_integrable (q : ι) : Integrable (indicator q) μ :=
    (hindicator_memLp q).integrable (by norm_num)
  have hcount_memLp : MemLp count 2 μ := by
    exact memLp_finsetSum S fun q _ => hindicator_memLp q
  have hsupport_memLp : MemLp support 2 μ := by
    exact memLp_indicator_const 2 hunion.nullMeasurableSet 1 (Or.inr (measure_ne_top μ _))
  have hcount_nonneg : 0 ≤ᵐ[μ] count := by
    filter_upwards [] with x
    apply Finset.sum_nonneg
    intro q hq
    by_cases hx : x ∈ E q <;> simp [indicator, hx]
  have hsupport_nonneg : 0 ≤ᵐ[μ] support := by
    filter_upwards [] with x
    by_cases hx : x ∈ union <;> simp [support, hx]
  have hindicator_mul (q r : ι) :
      (fun x => indicator q x * indicator r x) =
        (E q ∩ E r).indicator fun _ => 1 := by
    funext x
    by_cases hqx : x ∈ E q <;> by_cases hrx : x ∈ E r <;>
      simp [indicator, hqx, hrx]
  have hindicator_mul_integrable (q r : ι) :
      Integrable (fun x => indicator q x * indicator r x) μ := by
    rw [hindicator_mul q r]
    exact (memLp_indicator_const 2 ((hE q).inter (hE r)).nullMeasurableSet 1
      (Or.inr (measure_ne_top μ _))).integrable (by norm_num)
  have hcount_integral :
      ∫ x, count x ∂μ = ∑ q ∈ S, μ.real (E q) := by
    change (∫ x, ∑ q ∈ S, indicator q x ∂μ) = _
    rw [integral_finsetSum S fun q _ => hindicator_integrable q]
    apply Finset.sum_congr rfl
    intro q hq
    exact integral_indicator_one (hE q)
  have hcount_sq :
      (fun x => count x ^ 2) =
        fun x => ∑ q ∈ S, ∑ r ∈ S, indicator q x * indicator r x := by
    funext x
    simp only [count, pow_two, Finset.sum_mul_sum]
  have hcount_sq_integral :
      ∫ x, count x ^ 2 ∂μ = ∑ q ∈ S, ∑ r ∈ S, μ.real (E q ∩ E r) := by
    rw [hcount_sq, integral_finsetSum S]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [integral_finsetSum S fun r _ => hindicator_mul_integrable q r]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hindicator_mul q r]
      exact integral_indicator_one ((hE q).inter (hE r))
    · intro q hq
      exact integrable_finsetSum S fun r _ => hindicator_mul_integrable q r
  have hsupport_sq_integral :
      ∫ x, support x ^ 2 ∂μ = μ.real union := by
    have hsupport_sq : (fun x => support x ^ 2) = support := by
      funext x
      by_cases hx : x ∈ union <;> simp [support, hx]
    rw [hsupport_sq]
    exact integral_indicator_one hunion
  have hcount_mul_support : (fun x => count x * support x) = count := by
    funext x
    by_cases hx : x ∈ union
    · simp [support, hx]
    · have hzero : count x = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqx : x ∉ E q := by
          intro hqx
          apply hx
          exact Set.mem_iUnion_of_mem q (Set.mem_iUnion_of_mem hq hqx)
        simp [indicator, hqx]
      simp [support, hx, hzero]
  have hholder :
      ∫ x, count x * support x ∂μ ≤
        √(∫ x, count x ^ 2 ∂μ) * √(∫ x, support x ^ 2 ∂μ) := by
    have hcount_memLp' : MemLp count (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hcount_memLp
    have hsupport_memLp' : MemLp support (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hsupport_memLp
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg
        (p := (2 : ℝ)) (q := (2 : ℝ))
        (Real.holderConjugate_iff.mpr (by norm_num)) hcount_nonneg hsupport_nonneg
        hcount_memLp' hsupport_memLp'
  rw [hcount_mul_support, hcount_integral, hcount_sq_integral,
    hsupport_sq_integral] at hholder
  have hfirst_nonneg : 0 ≤ ∑ q ∈ S, μ.real (E q) :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hsecond_nonneg : 0 ≤ ∑ q ∈ S, ∑ r ∈ S, μ.real (E q ∩ E r) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hunion_nonneg : 0 ≤ μ.real union := measureReal_nonneg
  have hsquare := (sq_le_sq₀ hfirst_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hholder
  rw [mul_pow, Real.sq_sqrt hsecond_nonneg, Real.sq_sqrt hunion_nonneg] at hsquare
  simpa only [union, mul_comm] using hsquare

theorem measure_limsup_pos_of_forall_exists_finset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E : ℕ → Set α)
    (hE : ∀ n, MeasurableSet (E n)) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ N, ∃ S : Finset ℕ,
      (∀ n ∈ S, N ≤ n) ∧ c ≤ μ (⋃ n ∈ S, E n)) :
    0 < μ (limsup E atTop) := by
  classical
  let tail : ℕ → Set α := fun N => ⋃ n, ⋃ (_ : N ≤ n), E n
  have htail_measurable (N : ℕ) : MeasurableSet (tail N) := by
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hE n
  have htail_antitone : Antitone tail := by
    intro N M hNM x hx
    simp only [tail, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hMn, hxn⟩ := hx
    exact ⟨n, hNM.trans hMn, hxn⟩
  have htail_lower (N : ℕ) : c ≤ μ (tail N) := by
    obtain ⟨S, hSN, hmeasure⟩ := h N
    refine hmeasure.trans (measure_mono ?_)
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hnS, hxn⟩ := hx
    exact Set.mem_iUnion_of_mem n (Set.mem_iUnion_of_mem (hSN n hnS) hxn)
  have hlimit : Tendsto (μ ∘ tail) atTop (𝓝 (μ (⋂ N, tail N))) :=
    tendsto_measure_iInter_atTop
      (fun N => (htail_measurable N).nullMeasurableSet) htail_antitone
      ⟨0, measure_ne_top μ _⟩
  have hc_limit : c ≤ μ (⋂ N, tail N) := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
      (Filter.Eventually.of_forall htail_lower)
  have hinter : (⋂ N, tail N) = limsup E atTop := by
    simp only [tail, limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  rw [hinter] at hc_limit
  exact hc.trans_le hc_limit

end Submission.SecondMoment
