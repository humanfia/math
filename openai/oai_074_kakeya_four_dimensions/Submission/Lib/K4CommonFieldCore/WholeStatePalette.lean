/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/WholeStatePalette.lean. -/
import Submission.Lib.K4CommonFieldCore.StateMasks
import Submission.Lib.K4CommonFieldCore.CodeDirections

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open Submission.Lib.K4ScalarCoreTools.Finalization
open scoped ENNReal Classical

/-- Summing the old conditional palette ceiling over a whole-state mask
preserves its original palette, independently of the number of states. -/
theorem whole_state_single_bin_cap {Ω Q V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (μ : Measure Ω) (state : SimpleFunc Ω Q) (vel : SimpleFunc Ω V)
    (keep : Q → Prop) (K : ℝ≥0∞) (weight : V → ℝ≥0∞)
    (hcap : ∀ q v, μ {p | state p=q ∧ vel p=v} ≤ K*μ {p | state p=q}*weight v)
    (v : V) :
    (μ.restrict {p | keep (state p)}) {p | vel p=v} ≤
      K*(μ.restrict {p | keep (state p)}) univ*weight v := by
  let σ := μ.restrict {p | keep (state p)}
  let obs := observeSimpleCode state
  have hobs (q : state.range) : MeasurableSet {p | obs p=q} := by
    simp_rw [obs,observeSimpleCode_eq_iff]
    exact state.measurableSet_fiber q.val
  have hrel (q : Q) : σ {p | state p=q ∧ vel p=v} ≤ K*σ {p | state p=q}*weight v := by
    have hm : MeasurableSet {p | vel p=v} := by
      convert vel.measurableSet_fiber v using 1
      ext p
      rfl
    exact restrict_whole_state_palette μ state state.measurable keep q {p | vel p=v} hm
      K (weight v) (hcap q v)
  have hbin := measure_eq_sum_observation_fibers σ obs hobs {p | vel p=v}
  have htotal := measure_eq_sum_observation_fibers σ obs hobs univ
  have hfiber (q : state.range) : {p | obs p=q} = {p | state p=q.val} := by
    ext p
    exact observeSimpleCode_eq_iff state p q
  have hjoint (q : state.range) : {p | vel p=v} ∩ {p | state p=q.val} =
      {p | state p=q.val ∧ vel p=v} := by
    ext p
    simp only [mem_inter_iff,mem_ofPred_eq,and_comm]
  simp_rw [hfiber,hjoint] at hbin
  simp_rw [univ_inter,hfiber] at htotal
  change σ {p | vel p=v} ≤ K*σ univ*weight v
  rw [hbin,htotal]
  calc _ ≤ ∑ q : state.range, K*σ {p | state p=q.val}*weight v :=
        Finset.sum_le_sum (fun q _ => hrel q.val)
    _ = _ := by rw [Finset.mul_sum,Finset.sum_mul]

/-- Any finite collection of velocity bins keeps the same state-mask
factor and pays only its total original palette weight. -/
theorem whole_state_bin_set_cap {Ω Q V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (μ : Measure Ω) (state : SimpleFunc Ω Q) (vel : SimpleFunc Ω V)
    (keep : Q → Prop) (K : ℝ≥0∞) (weight : V → ℝ≥0∞)
    (hcap : ∀ q v, μ {p | state p=q ∧ vel p=v} ≤ K*μ {p | state p=q}*weight v)
    (F : Finset V) :
    (μ.restrict {p | keep (state p)}) (vel ⁻¹' (F : Set V)) ≤
      K*(μ.restrict {p | keep (state p)}) univ*(∑ v ∈ F, weight v) := by
  let σ := μ.restrict {p | keep (state p)}
  have hsum := sum_measure_preimage_singleton (μ := σ) F (fun v _ => vel.measurableSet_fiber v)
  change σ (vel ⁻¹' (F : Set V)) ≤ K*σ univ*(∑ v ∈ F, weight v)
  rw [← hsum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  convert whole_state_single_bin_cap μ state vel keep K weight hcap v using 1
  congr 1

/-- Bins whose centers lie in an interval have at most the palette mass
of that interval enlarged by one fine mesh width. -/
theorem floor_palette_center_cap (π : Measure ℝ) {δ r : ℝ} (hδ : 0 < δ)
    (F : Finset ℤ) (x : ℝ) (hcenter : ∀ j ∈ F, |δ*(j : ℝ)-x| ≤ r) :
    (∑ j ∈ F, π {v | ⌊v/δ⌋=j}) ≤ π (Icc (x-(r+δ)) (x+(r+δ))) := by
  have hm (j : ℤ) : MeasurableSet ((fun v : ℝ => ⌊v/δ⌋) ⁻¹' {j}) :=
    (Int.measurable_floor.comp (measurable_id.div_const δ)) (measurableSet_singleton j)
  have hsum := sum_measure_preimage_singleton (μ := π) F (fun j _ => hm j)
  have hfiber (j : ℤ) : (fun v : ℝ => ⌊v/δ⌋) ⁻¹' {j} = {v | ⌊v/δ⌋=j} := by
    ext v
    rfl
  simp_rw [hfiber] at hsum
  rw [hsum]
  apply measure_mono
  intro v hv
  have hj := hcenter ⌊v/δ⌋ hv
  have hround : |v-δ*(⌊v/δ⌋ : ℝ)| ≤ δ := by
    rw [mul_comm δ,abs_of_nonneg (Int.sub_floor_div_mul_nonneg v hδ)]
    exact (Int.sub_floor_div_mul_lt v hδ).le
  have hd : |v-x| ≤ r+δ :=
    (abs_sub_le v (δ*(⌊v/δ⌋ : ℝ)) x).trans (by linarith)
  rw [abs_le] at hd
  exact ⟨by linarith [hd.1],by linarith [hd.2]⟩

end Submission.Lib.K4CommonFieldCore
