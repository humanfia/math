import Submission.Obl.E197__ordinary_rank_sections_reflection.ConnectedReflection
import Submission.Obl.E197__ordinary_rank_sections_reflection.Orbits

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory ProbabilityTheory Set Filter
open Submission.Lib.FibreRankSlices Submission.Lib.RankedDilation
open Submission.Lib.PhaseFibreGeometry Submission.Lib.RankComponents
open scoped ENNReal Submission.Lib.FibreRankSlices
noncomputable section

section
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [PreconnectedSpace K] {ν : Measure K} [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]

/-- The support bound on a connected fibre also bounds the averaged rank measures. -/
theorem bind_reflection_bound (hdbl : MeasurePreserving (fun k : K ↦ k+k) ν ν)
    (D A B : Kernel K ℝ) (hA : ∀ k, A k univ ≤ 1) (hB : ∀ k, B k univ ≤ 1)
    (r : ℝ) (ha : (ν.bind D) {r}ᶜ ≠ 0)
    (hm : (ν.bind A) {r}ᶜ = 0) (hb : (ν.bind B) {r}ᶜ = 0)
    (hexcl : ∀ᵐ u ∂ν, ∀ᵐ v ∂ν, 0 < D u {r}ᶜ → 0 < A v {r} → B (v+v-u) {r} = 0) :
    (ν.bind A) univ + (ν.bind B) univ ≤ 1 ∧
      (0 < (ν.bind A) univ → 0 < (ν.bind B) univ → (ν.bind A) univ + (ν.bind B) univ < 1) := by
  have hr := measurableSet_singleton r
  let support (F : Kernel K ℝ) := {v | 0 < F v {r}}
  let disagree := {u | 0 < D u {r}ᶜ}
  have hs (F : Kernel K ℝ) : MeasurableSet (support F) :=
    measurableSet_lt measurable_const (F.measurable_coe hr)
  have hD : MeasurableSet disagree := measurableSet_lt measurable_const (D.measurable_coe hr.compl)
  have hdpos : 0 < ν disagree := by
    apply pos_of_ne_zero
    intro hz
    apply ha
    rw [Measure.bind_apply hr.compl D.measurable.aemeasurable,
      lintegral_eq_zero_iff (D.measurable_coe hr.compl)]
    exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun u hu ↦
      nonpos_iff_eq_zero.mp (not_lt.mp hu)
  have hmass (F : Kernel K ℝ) (hF : ∀ k, F k univ ≤ 1) (hc : (ν.bind F) {r}ᶜ = 0) :
      (ν.bind F) univ ≤ ν (support F) := by
    have he := measure_add_measure_compl (μ := ν.bind F) hr
    rw [hc, add_zero] at he
    rw [← he, Measure.bind_apply hr F.measurable.aemeasurable]
    apply lintegral_le_meas (fun k ↦ (measure_mono (subset_univ _)).trans (hF k))
    exact fun k hk ↦ nonpos_iff_eq_zero.mp (not_lt.mp hk)
  have href : ∀ᵐ u ∂ν, u ∈ disagree → ∀ᵐ v ∂ν, v ∈ support A → v+v-u ∉ support B := by
    filter_upwards [hexcl] with u hu hD
    exact hu.mono fun v hv hA ↦ (hv hD hA).not_gt
  obtain ⟨hle,hlt⟩ := connected_reflection_bound hdbl (hs A) (hs B) hD hdpos href
  have hx := hmass A hA hm
  have hy := hmass B hB hb
  exact ⟨(add_le_add hx hy).trans hle,fun hp hq ↦
    (add_le_add hx hy).trans_lt (hlt (hp.trans_le hx) (hq.trans_le hy))⟩
end

/-- Sample the anchor at 2x−y, the midpoint at x, and the endpoint at y. -/
private theorem ae_three_layers {P : ℝ → Prop} (h : ∀ᵐ x ∂expMeasure 1, P x) :
    ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
      (0 < p.1 → P p.1) ∧ (0 < p.2 → P p.2) ∧ (0 < 2*p.1-p.2 → P (2*p.1-p.2)) := by
  have hp := (ae_restrict_iff' measurableSet_Ioi).mp
    (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le h)
  have ha : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ 2*p.1-p.2)
      ((volume : Measure ℝ).prod volume) volume := by
    apply QuasiMeasurePreserving.prod_of_right (by fun_prop)
    exact .of_forall fun x ↦ (Measure.measurePreserving_sub_left volume (2*x)).quasiMeasurePreserving
  exact ((Measure.quasiMeasurePreserving_fst (ν := volume)).ae hp).and
    (((Measure.quasiMeasurePreserving_snd (μ := volume)).ae hp).and (ha.ae hp))

/-- Averaging on the connected fibre turns an angular exclusion for three sites
into the two reflection tests for the real-coordinate profile. -/
theorem profile_tests_of_coset_exclusion {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [PreconnectedSpace K]
    {ν : Measure K} [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (hdbl : MeasurePreserving (fun k : K ↦ k+k) ν ν) (p : RankSection)
    (C : Bool → ℝ → Kernel K ℝ) (hbound : ∀ c x k, C c x k univ ≤ 1)
    (horbit : ∀ᵐ x ∂expMeasure 1, ∀ c, p c x = ν.bind (C c x))
    (hexcl : ∀ c, ∀ᵐ q ∂(volume : Measure ℝ).prod volume,
      0 < q.1 → 0 < q.2 → 0 < 2*q.1-q.2 → ∀ᵐ u ∂ν, ∀ᵐ w ∂ν, ∀ r : ℝ,
        0 < C c (2*q.1-q.2) u {r}ᶜ → 0 < C c q.1 w {r} → C c q.2 (w+w-u) {r} = 0) :
    p.HasReflectionInequality ∧ p.HasStrictReflectionInequality := by
  have hall (c : Bool) (r : ℝ) : ∀ᵐ q ∂(volume : Measure ℝ).prod volume,
      0 < q.1 → 0 < q.2 → 0 < 2*q.1-q.2 →
      p c q.1 {r}ᶜ = 0 → p c q.2 {r}ᶜ = 0 → p c (2*q.1-q.2) {r}ᶜ ≠ 0 →
      p c q.1 univ + p c q.2 univ ≤ 1 ∧ (0 < p c q.1 univ → 0 < p c q.2 univ →
        p c q.1 univ + p c q.2 univ < 1) := by
    filter_upwards [ae_three_layers horbit,hexcl c] with q hq he hx hy hz
    have hm : p c q.1 = ν.bind (C c q.1) := hq.1 hx c
    have hb : p c q.2 = ν.bind (C c q.2) := hq.2.1 hy c
    have ha : p c (2*q.1-q.2) = ν.bind (C c (2*q.1-q.2)) := hq.2.2 hz c
    rw [hm,hb,ha]
    intro h1 h2 h3
    exact bind_reflection_bound hdbl _ _ _ (hbound c q.1) (hbound c q.2) r h3 h1 h2
      ((he hx hy hz).mono fun u hu ↦ hu.mono fun w hw ↦ hw r)
  constructor
  · intro c r
    filter_upwards [hall c r] with q h hx hy hz hm hb ha
    exact (h hx hy hz hm hb ha).1
  · intro c r
    filter_upwards [hall c r] with q h hx hy hz hm hb ha hmx hby
    exact (h hx hy hz hm hb ha).2 hmx.1 hby.1

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
