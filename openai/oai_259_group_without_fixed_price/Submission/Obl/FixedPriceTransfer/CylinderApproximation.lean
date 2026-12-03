import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasuredSets

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set
open scoped ENNReal symmDiff

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The measurable cylinders form an algebra of sets. -/
theorem measurableCylinders_isSetRing : IsSetRing (measurableCylinders X) where
  empty_mem := empty_mem_measurableCylinders X
  union_mem := fun {_ _} hs ht => union_mem_measurableCylinders hs ht
  sdiff_mem := fun {_ _} hs ht => sdiff_mem_measurableCylinders hs ht

/-- Finite-coordinate events approximate every measurable event in a finite measure. -/
theorem exists_cylinder_measure_symmDiff_lt (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ]
    {s : Set (∀ i, X i)} (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (F : Finset ι) (t : Set (∀ i : F, X i)),
      MeasurableSet t ∧ μ (cylinder F t ∆ s) < ε := by
  have hcover : ∃ D : Set (Set (∀ i, X i)),
      D.Countable ∧ D ⊆ measurableCylinders X ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, Set.countable_singleton _, ?_, ?_⟩
    · simpa only [singleton_subset_iff] using univ_mem_measurableCylinders X
    · simp
  obtain ⟨t, ht, hdist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    measurableCylinders_isSetRing hcover generateFrom_measurableCylinders.symm hs hε
  obtain ⟨F, T, hT, hEq⟩ := (mem_measurableCylinders t).1 ht
  refine ⟨F, T, hT, ?_⟩
  simpa only [hEq] using hdist

/-- A measurable event determined by finitely many coordinates is a measurable cylinder. -/
theorem mem_measurableCylinders_of_finite_dependence {Y : Type*} [MeasurableSpace Y]
    [Nonempty Y] (F : Finset ι) {s : Set (ι → Y)} (hs : MeasurableSet s)
    (hdep : ∀ x y : ι → Y, (∀ i ∈ F, x i = y i) → (x ∈ s ↔ y ∈ s)) :
    s ∈ measurableCylinders (fun _ : ι => Y) := by
  classical
  let extend : (F → Y) → (ι → Y) := fun x i =>
    if hi : i ∈ F then x ⟨i, hi⟩ else Classical.choice (inferInstance : Nonempty Y)
  have hm : Measurable extend := by
    apply measurable_pi_lambda
    intro i
    dsimp [extend]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  refine (mem_measurableCylinders s).2 ⟨F, extend ⁻¹' s, hs.preimage hm, ?_⟩
  ext x
  change x ∈ s ↔ extend (F.restrict x) ∈ s
  apply hdep
  intro i hi
  simp [extend, hi, Finset.restrict_def]

end Submission.Obl.FixedPriceTransfer
