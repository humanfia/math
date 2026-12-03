import Mathlib

/-!
# Two averaging selections

* `exists_good_param`: a parameter in a domain of positive finite measure whose bad set,
  summed over finitely many weighted laws, is at most the average bound.
* `exists_time_section`: a source time whose section mass is at least the average.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open MeasureTheory

/-- If every point of every `G i` has a bad parameter set of relative size at most `ε`, some
parameter of the domain has total weighted bad mass at most `ε` times the weighted total. -/
theorem exists_good_param {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (c : ι → ENNReal) (μ : ι → Measure X) [∀ i, SFinite (μ i)]
    (π : Measure Y) [SFinite π] {Dom : Set Y} (hDm : MeasurableSet Dom) (hD0 : π Dom ≠ 0)
    (hDt : π Dom ≠ ⊤) (G : ι → Set X) (hG : ∀ i, MeasurableSet (G i))
    (Bad : ι → Set (X × Y)) (hBad : ∀ i, MeasurableSet (Bad i)) (ε : ENNReal)
    (hsec : ∀ i ∈ s, ∀ x ∈ G i, π {y | y ∈ Dom ∧ (x, y) ∈ Bad i} ≤ ε * π Dom) :
    ∃ y ∈ Dom, ∑ i ∈ s, c i * μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ≤
      ε * ∑ i ∈ s, c i * μ i (G i) := by
  -- the section functions, rewritten through the restricted measure
  have hf_eq : ∀ i, (fun y => μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i}) =
      fun y => ((μ i).restrict (G i)) ((fun x => (x, y)) ⁻¹' Bad i) := by
    intro i
    funext y
    rw [Measure.restrict_apply' (hG i)]
    congr 1
    ext x
    simp [and_comm]
  have hf_meas : ∀ i, Measurable fun y => μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} := by
    intro i
    rw [hf_eq i]
    exact measurable_measure_prodMk_right (hBad i)
  -- Tonelli on `((μ i).restrict (G i)).prod (π.restrict Dom)` applied to `Bad i`
  have hint : ∀ i ∈ s, ∫⁻ y in Dom, μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ∂π ≤
      ε * π Dom * μ i (G i) := by
    intro i hi
    calc ∫⁻ y in Dom, μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ∂π
        = ∫⁻ y, ((μ i).restrict (G i)) ((fun x => (x, y)) ⁻¹' Bad i) ∂(π.restrict Dom) := by
          rw [hf_eq i]
      _ = (((μ i).restrict (G i)).prod (π.restrict Dom)) (Bad i) :=
          (Measure.prod_apply_symm (hBad i)).symm
      _ = ∫⁻ x, (π.restrict Dom) (Prod.mk x ⁻¹' Bad i) ∂((μ i).restrict (G i)) :=
          Measure.prod_apply (hBad i)
      _ ≤ ∫⁻ x in G i, ε * π Dom ∂(μ i) := by
          apply setLIntegral_mono measurable_const
          intro x hx
          rw [Measure.restrict_apply' hDm]
          calc π (Prod.mk x ⁻¹' Bad i ∩ Dom) = π {y | y ∈ Dom ∧ (x, y) ∈ Bad i} := by
                congr 1; ext y; simp [and_comm]
            _ ≤ ε * π Dom := hsec i hi x hx
      _ = ε * π Dom * μ i (G i) := setLIntegral_const _ _
  have hF_meas : Measurable fun y => ∑ i ∈ s, c i * μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} :=
    Finset.measurable_sum s fun i _ => (hf_meas i).const_mul (c i)
  have hFint : ∫⁻ y in Dom, ∑ i ∈ s, c i * μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ∂π ≤
      π Dom * (ε * ∑ i ∈ s, c i * μ i (G i)) := by
    rw [lintegral_finsetSum s (fun i _ => (hf_meas i).const_mul (c i))]
    calc ∑ i ∈ s, ∫⁻ y in Dom, c i * μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ∂π
        = ∑ i ∈ s, c i * ∫⁻ y in Dom, μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ∂π := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_const_mul (c i) (hf_meas i)
      _ ≤ ∑ i ∈ s, c i * (ε * π Dom * μ i (G i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          gcongr
          exact hint i hi
      _ = π Dom * (ε * ∑ i ∈ s, c i * μ i (G i)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  -- if every parameter of `Dom` were bad, the integral over `Dom` would be too large
  by_contra hcon
  push Not at hcon
  obtain ⟨y0, hy0⟩ := nonempty_of_measure_ne_zero hD0
  by_cases htop : ε * ∑ i ∈ s, c i * μ i (G i) = ⊤
  · have := hcon y0 hy0
    rw [htop] at this
    exact not_top_lt this
  · have hlt : ∫⁻ y in Dom, ε * ∑ i ∈ s, c i * μ i (G i) ∂π <
        ∫⁻ y in Dom, ∑ i ∈ s, c i * μ i {x | x ∈ G i ∧ (x, y) ∈ Bad i} ∂π := by
      apply setLIntegral_strict_mono hDm hD0 hF_meas
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top htop hDt
      · exact Filter.Eventually.of_forall fun y hy => hcon y hy
    rw [setLIntegral_const] at hlt
    have := hlt.trans_le hFint
    rw [mul_comm] at this
    exact lt_irrefl _ this

/-- A source time in `[lo, hi]` whose weighted section mass is at least the average. -/
theorem exists_time_section {Ω ι : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (s : Finset ι) (c : ι → ENNReal) (G : ι → Set (Ω × (ℝ × ℝ)))
    (hG : ∀ i, MeasurableSet (G i)) {lo hi : ℝ} (hlo : lo < hi)
    (hsub : ∀ i ∈ s, ∀ p ∈ G i, p.2.1 ∈ Set.Icc lo hi)
    (hfin : ∑ i ∈ s, c i * (ν.prod (volume.prod volume)) (G i) ≠ ⊤) :
    ∃ t₀ ∈ Set.Icc lo hi,
      ENNReal.ofReal (hi - lo)⁻¹ * ∑ i ∈ s, c i * (ν.prod (volume.prod volume)) (G i) ≤
        ∑ i ∈ s, c i * (ν.prod volume) {q : Ω × ℝ | (q.1, (t₀, q.2)) ∈ G i} := by
  -- the reshuffling `(l, (t₀, t)) ↦ (t₀, (l, t))` is measure preserving
  have he : MeasurePreserving (fun p : Ω × (ℝ × ℝ) => (p.2.1, (p.1, p.2.2)))
      (ν.prod ((volume : Measure ℝ).prod volume))
      ((volume : Measure ℝ).prod (ν.prod volume)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : Ω × (ℝ × ℝ) ≃ᵐ (Ω × ℝ) × ℝ)
        (ν.prod ((volume : Measure ℝ).prod volume))
        ((ν.prod (volume : Measure ℝ)).prod volume) :=
      MeasurePreserving.symm _ (measurePreserving_prodAssoc ν volume volume)
    have h2 : MeasurePreserving (Prod.map Prod.swap id : (Ω × ℝ) × ℝ → (ℝ × Ω) × ℝ)
        ((ν.prod (volume : Measure ℝ)).prod volume)
        (((volume : Measure ℝ).prod ν).prod volume) :=
      (Measure.measurePreserving_swap).prod (MeasurePreserving.id _)
    have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × Ω) × ℝ ≃ᵐ ℝ × (Ω × ℝ))
        (((volume : Measure ℝ).prod ν).prod volume)
        ((volume : Measure ℝ).prod (ν.prod volume)) :=
      measurePreserving_prodAssoc volume ν volume
    exact h3.comp (h2.comp h1)
  have hS : ∀ i, MeasurableSet {r : ℝ × (Ω × ℝ) | (r.2.1, (r.1, r.2.2)) ∈ G i} := by
    intro i
    exact (hG i).preimage (by fun_prop)
  -- Tonelli: the mass of `G i` is the integral of its time sections
  have hmass : ∀ i, (ν.prod ((volume : Measure ℝ).prod volume)) (G i) =
      ∫⁻ t₀, (ν.prod volume) {q : Ω × ℝ | (q.1, (t₀, q.2)) ∈ G i} := by
    intro i
    have hpre : (fun p : Ω × (ℝ × ℝ) => (p.2.1, (p.1, p.2.2))) ⁻¹'
        {r : ℝ × (Ω × ℝ) | (r.2.1, (r.1, r.2.2)) ∈ G i} = G i := by
      ext p; simp
    rw [← hpre, he.measure_preimage (hS i).nullMeasurableSet, Measure.prod_apply (hS i)]
    rfl
  have hm_meas : ∀ i, Measurable fun t₀ : ℝ =>
      (ν.prod volume) {q : Ω × ℝ | (q.1, (t₀, q.2)) ∈ G i} := by
    intro i
    exact measurable_measure_prodMk_left (hS i)
  have hF_meas : Measurable fun t₀ : ℝ =>
      ∑ i ∈ s, c i * (ν.prod volume) {q : Ω × ℝ | (q.1, (t₀, q.2)) ∈ G i} :=
    Finset.measurable_sum s fun i _ => (hm_meas i).const_mul (c i)
  -- the sections vanish outside `[lo, hi]`, so the integral over `[lo, hi]` is the total
  have hFint : ∫⁻ t₀ in Set.Icc lo hi,
      ∑ i ∈ s, c i * (ν.prod volume) {q : Ω × ℝ | (q.1, (t₀, q.2)) ∈ G i} =
      ∑ i ∈ s, c i * (ν.prod ((volume : Measure ℝ).prod volume)) (G i) := by
    rw [setLIntegral_eq_of_support_subset, lintegral_finsetSum s
      (fun i _ => (hm_meas i).const_mul (c i))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_const_mul (c i) (hm_meas i), hmass i]
    · intro t₀ ht₀
      by_contra hnot
      apply ht₀
      refine Finset.sum_eq_zero fun i hi => ?_
      have hempty : {q : Ω × ℝ | (q.1, (t₀, q.2)) ∈ G i} = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq => hnot (hsub i hi _ hq)
      rw [hempty, measure_empty, mul_zero]
  -- if every time of `[lo, hi]` were below average, the integral would be too small
  by_contra hcon
  push Not at hcon
  have hvol : (volume : Measure ℝ) (Set.Icc lo hi) = ENNReal.ofReal (hi - lo) := Real.volume_Icc
  have hlt := setLIntegral_strict_mono (μ := (volume : Measure ℝ)) measurableSet_Icc
    (by rw [hvol]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo) |>.ne')
    (measurable_const (a := ENNReal.ofReal (hi - lo)⁻¹ *
      ∑ i ∈ s, c i * (ν.prod ((volume : Measure ℝ).prod volume)) (G i)))
    (by rw [hFint]; exact hfin)
    (Filter.Eventually.of_forall fun t₀ ht₀ => hcon t₀ ht₀)
  rw [hFint, setLIntegral_const, hvol, mul_comm, ← mul_assoc,
    ← ENNReal.ofReal_mul (sub_pos.mpr hlo).le, mul_inv_cancel₀ (sub_pos.mpr hlo).ne',
    ENNReal.ofReal_one, one_mul] at hlt
  exact lt_irrefl _ hlt

end Submission.Obl.k4_matched_pair_representative_realization
