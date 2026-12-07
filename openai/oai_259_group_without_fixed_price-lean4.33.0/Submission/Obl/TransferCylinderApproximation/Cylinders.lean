import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasuredSets

namespace Submission.Obl.TransferCylinderApproximation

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

/-- Pulling back a cylinder by a coordinate map again gives a cylinder. -/
theorem cylinder_preimage_coordinates {Y : Type*} [MeasurableSpace Y]
    (f : ι → ι) {s : Set (ι → Y)}
    (hs : s ∈ measurableCylinders (fun _ : ι => Y)) :
    (fun x h => x (f h)) ⁻¹' s ∈ measurableCylinders (fun _ : ι => Y) := by
  classical
  obtain ⟨F, T, hT, rfl⟩ := (mem_measurableCylinders s).mp hs
  let p : (F.image f → Y) → (F → Y) := fun x h =>
    x ⟨f h, Finset.mem_image.mpr ⟨h, h.property, rfl⟩⟩
  have hp : Measurable p := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  refine (mem_measurableCylinders _).mpr ⟨F.image f, p ⁻¹' T, hT.preimage hp, ?_⟩
  rfl

theorem cylinder_biUnion {K : Type*} (S : Finset K) (D : K → Set (∀ i, X i))
    (hD : ∀ k ∈ S, D k ∈ measurableCylinders X) :
    (⋃ k ∈ S, D k) ∈ measurableCylinders X := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_measurableCylinders X
  | @insert k S hk ih =>
    have heq : (⋃ j ∈ insert k S, D j) = D k ∪ ⋃ j ∈ S, D j := by ext x; simp
    rw [heq]
    exact union_mem_measurableCylinders (hD k (by simp))
      (ih fun j hj => hD j (Finset.mem_insert_of_mem hj))

theorem cylinder_biInter {K : Type*} (S : Finset K) (D : K → Set (∀ i, X i))
    (hD : ∀ k ∈ S, D k ∈ measurableCylinders X) :
    (⋂ k ∈ S, D k) ∈ measurableCylinders X := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using univ_mem_measurableCylinders X
  | @insert k S hk ih =>
    have heq : (⋂ j ∈ insert k S, D j) = D k ∩ ⋂ j ∈ S, D j := by ext x; simp
    rw [heq]
    exact inter_mem_measurableCylinders (hD k (by simp))
      (ih fun j hj => hD j (Finset.mem_insert_of_mem hj))

/-- Finitely many measurable cylinders have a common finite coordinate support. -/
theorem exists_common_cylinder_support {K : Type*} [Fintype K]
    (L : K → Set (∀ i, X i)) (hL : ∀ k, L k ∈ measurableCylinders X) :
    ∃ F : Finset ι, ∀ k, ∀ x y : ∀ j, X j,
      (∀ j ∈ F, x j = y j) → (x ∈ L k ↔ y ∈ L k) := by
  classical
  choose F T hT hEq using fun i => (mem_measurableCylinders (L i)).1 (hL i)
  refine ⟨Finset.univ.biUnion F, ?_⟩
  intro i x y hxy
  rw [hEq i]
  have heq : (F i).restrict x = (F i).restrict y := by
    funext j
    exact hxy j (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, j.property⟩)
  simp only [mem_cylinder, heq]

end Submission.Obl.TransferCylinderApproximation
