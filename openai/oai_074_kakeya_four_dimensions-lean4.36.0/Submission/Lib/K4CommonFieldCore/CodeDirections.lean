/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/CodeDirections.lean. -/
import Submission.Lib.K4CommonFieldCore.MeasuredDirections

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open Submission.Lib.K4ScalarActualSwitching
open scoped ENNReal Classical

/-- The canonical range code indexes exactly one old fiber per state. -/
noncomputable def observeSimpleCode {Ω Q : Type*} [MeasurableSpace Ω]
    (code : SimpleFunc Ω Q) (p : Ω) : code.range := ⟨code p,code.mem_range_self p⟩

theorem observeSimpleCode_eq_iff {Ω Q : Type*} [MeasurableSpace Ω]
    (code : SimpleFunc Ω Q) (p : Ω) (q : code.range) :
    observeSimpleCode code p=q ↔ code p=q.val := Subtype.ext_iff

/-- Canonical finite indexing preserves both old state fibers and the
original palette weights on the active velocity codes. -/
theorem simple_code_two_direction_witnesses {Ω Q V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (state : SimpleFunc Ω Q) (vel : SimpleFunc Ω V)
    (π : V → ℝ) (R : Q → V → Prop) (sep : V → V → Prop) {K B : ℝ}
    (hK : 0 < K) (hπ : ∀ v ∈ vel.range, 0 ≤ π v)
    (hπ1 : ∑ v ∈ vel.range, π v ≤ 1)
    (hcap : ∀ q v, μ {p | state p=q ∧ vel p=v} ≤
      ENNReal.ofReal K*μ {p | state p=q}*ENNReal.ofReal (π v))
    (hcompatible : ∀ q v, μ {p | state p=q ∧ vel p=v} ≠ 0 → R q v)
    (hB0 : 0 ≤ B) (hB : B < K⁻¹ ^ 2)
    (hnear : ∀ v ∈ vel.range,
      (∑ u ∈ vel.range, π u*(if sep v u then 0 else 1)) ≤ B) :
    ∃ v₁ ∈ vel.range, ∃ v₂ ∈ vel.range, sep v₁ v₂ ∧
      ENNReal.ofReal (K⁻¹ ^ 2-B) ≤ μ {p | R (state p) v₁ ∧ R (state p) v₂} := by
  have hstate (q : state.range) : MeasurableSet {p | observeSimpleCode state p=q} := by
    simp_rw [observeSimpleCode_eq_iff]
    exact state.measurableSet_fiber q.val
  have hvel (v : vel.range) : MeasurableSet {p | observeSimpleCode vel p=v} := by
    simp_rw [observeSimpleCode_eq_iff]
    exact vel.measurableSet_fiber v.val
  have hπ1' : ∑ v : vel.range, π v.val ≤ 1 := by
    simpa only [Finset.sum_coe_sort] using hπ1
  have hcap' (q : state.range) (v : vel.range) :
      μ {p | observeSimpleCode state p=q ∧ observeSimpleCode vel p=v} ≤
        ENNReal.ofReal K*μ {p | observeSimpleCode state p=q}*ENNReal.ofReal (π v.val) := by
    simpa only [observeSimpleCode_eq_iff] using hcap q.val v.val
  have hcompatible' (q : state.range) (v : vel.range)
      (h : μ {p | observeSimpleCode state p=q ∧ observeSimpleCode vel p=v} ≠ 0) :
      R q.val v.val := by
    apply hcompatible q.val v.val
    simpa only [observeSimpleCode_eq_iff] using h
  have hnear' (v : vel.range) :
      gridMean (fun u : vel.range => π u.val)
        (fun u => if sep v.val u.val then 0 else 1) ≤ B := by
    calc _ = ∑ u : vel.range, (fun u : V => π u*(if sep v.val u then 0 else 1)) u.val := by
          unfold gridMean
          apply Finset.sum_congr rfl
          intro u _
          by_cases h : sep v.val u.val <;> simp [h]
      _ = ∑ u ∈ vel.range, π u*(if sep v.val u then 0 else 1) :=
          Finset.sum_coe_sort vel.range (fun u : V => π u*(if sep v.val u then 0 else 1))
      _ ≤ B := hnear v.val v.property
  obtain ⟨v₁,v₂,hsep,hmass⟩ := measured_two_direction_witnesses μ
    (observeSimpleCode state) (observeSimpleCode vel) hstate hvel
    (fun v : vel.range => π v.val) (fun q v => R q.val v.val)
    (fun v u => sep v.val u.val) hK (fun v => hπ v.val v.property) hπ1'
    hcap' hcompatible' hB0 hB hnear'
  exact ⟨v₁.val,v₁.property,v₂.val,v₂.property,hsep,hmass⟩

end Submission.Lib.K4CommonFieldCore
