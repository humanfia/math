/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/NullWitnessRows.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Mathlib
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory
open scoped ENNReal

/-- Null code cleanup preserves every possible qualifying witness row
on one conull set of original trajectories. The lower density bound is
used only through its absolute-continuity consequence. -/
theorem original_null_pruning_preserves_witness_rows_of_absolute_continuity
    {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ))
    (E U : Set (α × ℝ)) (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hμ : μ.restrict U=μ.restrict E)
    (hlower : (ν.prod volume).restrict E ≪ μ.restrict E) :
    ∀ᵐ a ∂ν, ∀ T : Set ℝ, T ⊆ Prod.mk a ⁻¹' E →
      volume (T ∩ (Prod.mk a ⁻¹' U))=volume T := by
  let Bad := E \ U
  have hBad : MeasurableSet Bad := hE.diff hU
  have hμBad : (μ.restrict E) Bad=0 := by
    rw [← hμ,Measure.restrict_apply hBad]
    simp [Bad]
  have hRefBad : ((ν.prod volume).restrict E) Bad=0 :=
    hlower hμBad
  have hBadNull : (ν.prod volume) Bad=0 := by
    rw [← Measure.restrict_eq_self (ν.prod volume) (show Bad ⊆ E from sdiff_subset)]
    exact hRefBad
  have hPair : ∀ᵐ p ∂ν.prod volume, p ∉ Bad := by
    apply ae_iff.mpr
    have heq : {p : α × ℝ | ¬(p ∉ Bad)}=Bad := by
      ext p
      simp only [mem_ofPred_eq,not_not]
    rw [heq]
    exact hBadNull
  filter_upwards [Measure.ae_ae_of_ae_prod hPair] with a ha
  intro T hT
  apply measure_congr
  filter_upwards [ha] with t ht
  apply propext
  change (t ∈ T ∧ (a,t) ∈ U) ↔ t ∈ T
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    by_contra hnot
    exact ht ⟨hT h,hnot⟩

/-- The scalar lower-density inequality from physical preparation is
enough; no inverse loss is applied to the witness time measure. -/
theorem original_null_pruning_preserves_witness_rows {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ))
    (E U : Set (α × ℝ)) (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hμ : μ.restrict U=μ.restrict E)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hlower : c • (ν.prod volume).restrict E ≤ μ.restrict E) :
    ∀ᵐ a ∂ν, ∀ T : Set ℝ, T ⊆ Prod.mk a ⁻¹' E →
      volume (T ∩ (Prod.mk a ⁻¹' U))=volume T :=
  original_null_pruning_preserves_witness_rows_of_absolute_continuity ν μ E U hE hU hμ
    ((Measure.absolutelyContinuous_smul hc).trans (Measure.absolutelyContinuous_of_le hlower))

theorem original_null_pruning_preserves_witness_rows_of_ambient_lower_density
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    (μ : Measure (α × ℝ)) (E₀ E U : Set (α × ℝ))
    (hE : MeasurableSet E) (hU : MeasurableSet U) (hEE₀ : E ⊆ E₀)
    (hμ : μ.restrict U=μ.restrict E) (c : ℝ≥0∞) (hc : c ≠ 0)
    (hlower : c • (ν.prod volume).restrict E₀ ≤ μ.restrict E₀) :
    ∀ᵐ a ∂ν, ∀ T : Set ℝ, T ⊆ Prod.mk a ⁻¹' E →
      volume (T ∩ (Prod.mk a ⁻¹' U))=volume T := by
  have hAC := ((Measure.absolutelyContinuous_smul hc).trans
    (Measure.absolutelyContinuous_of_le hlower)).restrict E
  simp only [Measure.restrict_restrict hE,inter_eq_left.mpr hEE₀] at hAC
  exact original_null_pruning_preserves_witness_rows_of_absolute_continuity
    ν μ E U hE hU hμ hAC

/-- The same one conull trajectory set works along the original active
incidence law under its upper density bound. All existential witness
rows are preserved simultaneously. -/
theorem original_null_pruning_preserves_incidence_witness_rows
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    (μ : Measure (α × ℝ)) (E U : Set (α × ℝ))
    (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hμ : μ.restrict U=μ.restrict E) (c C : ℝ≥0∞) (hc : c ≠ 0)
    (hlower : c • (ν.prod volume).restrict E ≤ μ.restrict E)
    (hupper : μ.restrict E ≤ C • (ν.prod volume).restrict E) :
    ∀ᵐ p ∂μ.restrict E, ∀ T : Set ℝ, T ⊆ Prod.mk p.1 ⁻¹' E →
      volume (T ∩ (Prod.mk p.1 ⁻¹' U))=volume T := by
  have hrows := original_null_pruning_preserves_witness_rows ν μ E U hE hU hμ c hc hlower
  have hpairs := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure ℝ))).ae hrows
  have hAC : μ.restrict E ≪ ν.prod volume :=
    (Measure.absolutelyContinuous_of_le_smul hupper).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  exact hpairs.filter_mono hAC.ae_le

end Submission.Lib.K4ScalarCoreAssembly
