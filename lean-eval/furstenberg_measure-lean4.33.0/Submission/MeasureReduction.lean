import Submission.FinitarySzemeredi

open MeasureTheory
open scoped ENNReal BigOperators

namespace Submission.Helpers

lemma measurableSet_orbitPreimage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (index : ℕ) :
    MeasurableSet (T^[index] ⁻¹' A) :=
  (hT.iterate index).measurable hA

lemma measure_orbitPreimage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (index : ℕ) :
    μ (T^[index] ⁻¹' A) = μ A :=
  (hT.iterate index).measure_preimage hA.nullMeasurableSet

noncomputable def orbitVisitTimes {Ω : Type*} (T : Ω → Ω) (A : Set Ω)
    (N : ℕ) (x : Ω) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun index => T^[index] x ∈ A

noncomputable def orbitVisitCount {Ω : Type*} (T : Ω → Ω) (A : Set Ω)
    (N : ℕ) (x : Ω) : ℝ≥0∞ :=
  ∑ index ∈ Finset.range N,
    (T^[index] ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) x

lemma orbitVisitCount_eq_card {Ω : Type*} (T : Ω → Ω) (A : Set Ω)
    (N : ℕ) (x : Ω) :
    orbitVisitCount T A N x = (orbitVisitTimes T A N x).card := by
  classical
  simp [orbitVisitCount, orbitVisitTimes, Set.indicator_apply, Finset.sum_boole]

lemma measurable_orbitVisitCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (N : ℕ) :
    Measurable (orbitVisitCount T A N) := by
  classical
  apply Finset.measurable_fun_sum
  intro index hindex
  exact measurable_const.indicator (measurableSet_orbitPreimage hT hA index)

lemma lintegral_orbitVisitCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (N : ℕ) :
    ∫⁻ x, orbitVisitCount T A N x ∂μ = (N : ℝ≥0∞) * μ A := by
  classical
  unfold orbitVisitCount
  rw [lintegral_finsetSum]
  · have hindicator (index : ℕ) :
        ∫⁻ x, (T^[index] ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) x ∂μ = μ A := by
      rw [lintegral_indicator_one ((hT.iterate index).measurable hA)]
      exact measure_orbitPreimage hT hA index
    simp_rw [hindicator]
    simp
  · intro index hindex
    exact measurable_const.indicator (measurableSet_orbitPreimage hT hA index)

def denseOrbitPoints {Ω : Type*} (T : Ω → Ω) (A : Set Ω)
    (q N : ℕ) : Set Ω :=
  {x | (N : ℝ≥0∞) ≤ q * orbitVisitCount T A N x}

lemma measurableSet_denseOrbitPoints {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (q N : ℕ) :
    MeasurableSet (denseOrbitPoints T A q N) := by
  apply measurableSet_le measurable_const
  exact measurable_const.mul (measurable_orbitVisitCount hT hA N)

lemma positiveMeasure_denseOrbitPoints {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) {q N : ℕ}
    (hq : 1 ≤ q) (hN : 1 ≤ N) (hdense : (q : ℝ≥0∞)⁻¹ < μ A) :
    0 < μ (denseOrbitPoints T A q N) := by
  let G : Set Ω := denseOrbitPoints T A q N
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 by omega)
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  change 0 < μ G
  by_contra hpositive
  have hGnull : μ G = 0 := le_antisymm (not_lt.mp hpositive) bot_le
  have haeOutside : ∀ᵐ x ∂μ, x ∉ G := by
    rw [ae_iff]
    simpa using hGnull
  have haeBound : ∀ᵐ x ∂μ,
      orbitVisitCount T A N x ≤ (q : ℝ≥0∞)⁻¹ * N := by
    filter_upwards [haeOutside] with x hx
    apply (ENNReal.mul_le_mul_iff_right hq0 hqtop).mp
    rw [ENNReal.mul_inv_cancel_left hq0 hqtop]
    exact le_of_lt (not_le.mp hx)
  have hintegral := lintegral_mono_ae haeBound
  rw [lintegral_orbitVisitCount hT hA N, lintegral_const] at hintegral
  simp only [measure_univ, mul_one] at hintegral
  have hstrict : (q : ℝ≥0∞)⁻¹ * N < μ A * N :=
    ENNReal.mul_lt_mul_left hN0 hNtop hdense
  rw [mul_comm (N : ℝ≥0∞) (μ A)] at hintegral
  exact (not_lt_of_ge hintegral) hstrict

noncomputable def admissibleProgressions (N d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range N).product (Finset.range N)).filter fun pair =>
    1 ≤ pair.2 ∧ pair.1 + d * pair.2 < N

def progressionEvent {Ω : Type*} (T : Ω → Ω) (A : Set Ω)
    (d a n : ℕ) : Set Ω :=
  ⋂ j, ⋂ (_ : j ∈ Finset.Icc 0 d), T^[a + j * n] ⁻¹' A

lemma measurableSet_progressionEvent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (d a n : ℕ) :
    MeasurableSet (progressionEvent T A d a n) := by
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact (hT.iterate (a + j * n)).measurable hA

lemma denseOrbitPoint_mem_progressionEvent {Ω : Type*}
    {T : Ω → Ω} {A : Set Ω} {q N d : ℕ}
    (hSzemeredi : ∀ E : Finset ℕ,
      E ⊆ Finset.range N →
        N ≤ q * E.card →
          ContainsProgression E N d)
    (hd : 1 ≤ d) {x : Ω}
    (hx : (N : ℝ≥0∞) ≤ q * orbitVisitCount T A N x) :
    ∃ pair ∈ admissibleProgressions N d,
      x ∈ progressionEvent T A d pair.1 pair.2 := by
  classical
  let visits := orbitVisitTimes T A N x
  have hvisits : visits ⊆ Finset.range N := by
    intro index hindex
    exact (Finset.mem_filter.mp hindex).1
  have hdense : N ≤ q * visits.card := by
    rw [orbitVisitCount_eq_card] at hx
    exact_mod_cast hx
  obtain ⟨a, n, hn, hend, hprogression⟩ :=
    hSzemeredi visits hvisits hdense
  have haN : a < N :=
    lt_of_le_of_lt (Nat.le_add_right a (d * n)) hend
  have hnProduct : n ≤ d * n :=
    Nat.le_mul_of_pos_left n (by omega)
  have hnN : n < N :=
    lt_of_le_of_lt (hnProduct.trans (Nat.le_add_left (d * n) a)) hend
  refine ⟨(a, n), ?_, ?_⟩
  · simp [admissibleProgressions, haN, hnN, hn, hend]
  · simp only [progressionEvent, Set.mem_iInter]
    intro j
    simp only [Set.mem_preimage]
    intro hj
    have hmember := hprogression j hj
    change a + j * n ∈ (Finset.range N).filter
      (fun index => T^[index] x ∈ A) at hmember
    exact (Finset.mem_filter.mp hmember).2

lemma denseOrbitPoints_subset_progressionEvents {Ω : Type*}
    {T : Ω → Ω} {A : Set Ω} {q N d : ℕ}
    (hSzemeredi : ∀ E : Finset ℕ,
      E ⊆ Finset.range N →
        N ≤ q * E.card →
          ContainsProgression E N d)
    (hd : 1 ≤ d) :
    denseOrbitPoints T A q N ⊆
      ⋃ pair ∈ admissibleProgressions N d,
        progressionEvent T A d pair.1 pair.2 := by
  intro x hx
  obtain ⟨pair, hpair, hevent⟩ :=
    denseOrbitPoint_mem_progressionEvent hSzemeredi hd hx
  exact Set.mem_iUnion₂.mpr ⟨pair, hpair, hevent⟩

lemma exists_positiveMeasure_progressionEvent {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {A : Set Ω}
    {q N d : ℕ}
    (hpositive : 0 < μ (denseOrbitPoints T A q N))
    (hcover : denseOrbitPoints T A q N ⊆
      ⋃ pair ∈ admissibleProgressions N d,
        progressionEvent T A d pair.1 pair.2) :
    ∃ pair ∈ admissibleProgressions N d,
      0 < μ (progressionEvent T A d pair.1 pair.2) := by
  by_contra hexists
  have heventNull : ∀ pair ∈ admissibleProgressions N d,
      μ (progressionEvent T A d pair.1 pair.2) = 0 := by
    intro pair hpair
    apply le_antisymm _ bot_le
    apply not_lt.mp
    intro heventPositive
    exact hexists ⟨pair, hpair, heventPositive⟩
  have hunionNull : μ (⋃ pair ∈ admissibleProgressions N d,
      progressionEvent T A d pair.1 pair.2) = 0 := by
    apply measure_iUnion_null
    intro pair
    apply measure_iUnion_null
    intro hpair
    exact heventNull pair hpair
  have hgoodNull := measure_mono_null hcover hunionNull
  exact (ne_of_gt hpositive) hgoodNull

def recurrenceEvent {Ω : Type*} (T : Ω → Ω) (A : Set Ω)
    (d n : ℕ) : Set Ω :=
  A ∩ ⋂ j, ⋂ (_ : j ∈ Finset.Icc 1 d), T^[j * n] ⁻¹' A

lemma measurableSet_recurrenceEvent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (d n : ℕ) :
    MeasurableSet (recurrenceEvent T A d n) := by
  apply hA.inter
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact (hT.iterate (j * n)).measurable hA

lemma progressionEvent_eq_preimage_recurrenceEvent {Ω : Type*}
    (T : Ω → Ω) (A : Set Ω) (d a n : ℕ) :
    progressionEvent T A d a n = T^[a] ⁻¹' recurrenceEvent T A d n := by
  ext x
  constructor
  · intro hx
    have hxAll : ∀ j ∈ Finset.Icc 0 d, T^[a + j * n] x ∈ A := by
      simpa only [progressionEvent, Set.mem_iInter, Set.mem_preimage] using hx
    change T^[a] x ∈ A ∩ ⋂ j, ⋂ (_ : j ∈ Finset.Icc 1 d), T^[j * n] ⁻¹' A
    refine ⟨?_, ?_⟩
    · simpa using hxAll 0 (by simp)
    · simp only [Set.mem_iInter, Set.mem_preimage]
      intro j hj
      have hterm := hxAll j (Finset.mem_Icc.mpr
        ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩)
      simpa only [Nat.add_comm a (j * n), Function.iterate_add_apply] using hterm
  · intro hx
    change T^[a] x ∈ recurrenceEvent T A d n at hx
    have hxA : T^[a] x ∈ A := hx.1
    have hxAll : ∀ j ∈ Finset.Icc 1 d,
        T^[j * n] (T^[a] x) ∈ A := by
      simpa only [recurrenceEvent, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage] using hx.2
    change x ∈ ⋂ j, ⋂ (_ : j ∈ Finset.Icc 0 d), T^[a + j * n] ⁻¹' A
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjPositive
    · simpa using hxA
    · have hterm := hxAll j (Finset.mem_Icc.mpr
        ⟨hjPositive, (Finset.mem_Icc.mp hj).2⟩)
      simpa only [Nat.add_comm a (j * n), Function.iterate_add_apply] using hterm

end Submission.Helpers
