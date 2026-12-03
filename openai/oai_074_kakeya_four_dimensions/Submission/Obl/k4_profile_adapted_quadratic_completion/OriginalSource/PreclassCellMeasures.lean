import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCoreGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RefinedMarkGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassGraphBridge

/-! Measure and literal-mark adapters for the fixed preclass S2 supplier. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
set_option autoImplicit false
noncomputable section

theorem sourceSlice_map_tag {n : ℕ} (ρ : Measure (Fin n × Incidence)) (v : Fin n) :
    (sourceSlice ρ v).map (fun z => (v,z)) = ρ.restrict (Prod.fst ⁻¹' {v}) := by
  rw [sourceSlice, Measure.map_map
    (show Measurable (fun z : Incidence => (v,z)) from measurable_const.prodMk measurable_id)
    measurable_snd]
  calc _ = (ρ.restrict (Prod.fst ⁻¹' {v})).map id := by
         apply Measure.map_congr
         filter_upwards [ae_restrict_mem ((measurableSet_singleton v).preimage measurable_fst)]
           with z hz
         exact Prod.ext hz.symm rfl
       _ = _ := Measure.map_id

/-- Tagged almost-everywhere predicates pass to a slice without a separate
measurability proof of the predicate. -/
theorem sourceSlice_ae_tagged {n : ℕ} (ρ : Measure (Fin n × Incidence)) (v : Fin n)
    {P : Fin n × Incidence → Prop} (h : ∀ᵐ z ∂ρ, P z) :
    ∀ᵐ z ∂sourceSlice ρ v, P (v,z) := by
  have ht : ∀ᵐ z ∂(sourceSlice ρ v).map (fun z => (v,z)), P z := by
    rw [sourceSlice_map_tag]
    exact ae_restrict_of_ae h
  exact ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable ht

/-- Zero reference events can be discarded simultaneously from a finite
catalog, along every dominated current source. -/
theorem ae_positive_reference_events {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (old current : Measure X) (hcurrent : current ≤ old) (events : ι → Set X) :
    ∀ᵐ z ∂current, ∀ i, z ∈ events i → old (events i) ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  by_cases hzero : old (events i) = 0
  · have hz : current (events i) = 0 := le_antisymm ((hcurrent _).trans_eq hzero) bot_le
    have hn : ∀ᵐ z ∂current, z ∉ events i := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hn] with z hz hzi
    exact (hz hzi).elim
  · exact Filter.Eventually.of_forall (fun _ _ => hzero)

/-- The refined mark, written for every original packet, without requiring a
proof that the fragment lies in its comparison menu. -/
def preclassMarkSet {W : ℕ} (p : OriginalPath W)
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (B : Fin W → ℝ) {r t : ℝ} (i : RefinedMark r t) (b : Fin p.C) : Set Incidence :=
  {z | (gridLabel r (unitBasePoint p b (hframe b) hκ z) = i.1.1.val ∧
    nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = boolSign i.1.2) ∧
    gridLabel t (quarterNativePoint p b (hframe b) hκ (gridCenter r i.1.1.val) r z) = i.2.val}

theorem preclassMarkSet_eq {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {N L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ)
    {r t : ℝ} (i : RefinedMark r t)
    (b : OriginalPair (a := a) (Nk := N) (L := L) (α := α)) :
    preclassMarkSet p hframe hκ B i b.1 = refinedMarks hframe hκ B r t b i := rfl

theorem measurableSet_preclassMarkSet {W : ℕ} (p : OriginalPath W)
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ)
    {r t : ℝ} (i : RefinedMark r t) (b : Fin p.C) :
    MeasurableSet (preclassMarkSet p hframe hκ B i b) := by
  exact ((((measurable_gridLabel r).comp (measurable_unitBasePoint p b (hframe b) hκ))
      (measurableSet_singleton _)).inter
    (((measurable_nativeRootSign _ _).comp measurable_incidencePoint)
      (measurableSet_singleton _))).inter
    (((measurable_gridLabel t).comp
      (measurable_quarterNativePoint p b (hframe b) hκ _ r)) (measurableSet_singleton _))

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
