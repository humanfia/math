import Submission.Obl.k4_scalar_marked_coefficient_smoothing.Interface

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

open MeasureTheory Set
open scoped ENNReal

/-- Uniform ceilings on cells with two discrete labels imply domination by the
continuous reference times the two counting measures. -/
theorem le_smul_prod_count_count {X I J : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace J]
    [Countable I] [Countable J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {ρ : Measure X} [SFinite ρ] {μ : Measure ((X × I) × J)} {C : ℝ≥0∞}
    (hcell : ∀ (i : I) (j : J) (A : Set X), MeasurableSet A →
      μ ((A ×ˢ {i}) ×ˢ {j}) ≤ C * ρ A) :
    μ ≤ C • ((ρ.prod Measure.count).prod Measure.count) := by
  classical
  refine Measure.le_iff.mpr fun B hB => ?_
  let A (i : I) (j : J) : Set X := (fun x : X => ((x, i), j)) ⁻¹' B
  have hA (i : I) (j : J) : MeasurableSet (A i j) :=
    hB.preimage ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hunion : B = ⋃ j : J, ⋃ i : I, ((A i j ×ˢ {i}) ×ˢ {j}) := by
    ext ⟨⟨x, i⟩, j⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨j, i, ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨j', i', ⟨hx, rfl⟩, rfl⟩
      exact hx
  have href : ((ρ.prod Measure.count).prod Measure.count) B =
      ∑' j : J, ∑' i : I, ρ (A i j) := by
    rw [Measure.prod_apply_symm hB, lintegral_count]
    apply tsum_congr
    intro j
    rw [Measure.prod_apply_symm (measurable_prodMk_right hB), lintegral_count]
    rfl
  rw [Measure.smul_apply, smul_eq_mul]
  calc
    μ B = μ (⋃ j : J, ⋃ i : I, ((A i j ×ˢ {i}) ×ˢ {j})) := congrArg μ hunion
    _ ≤ ∑' j : J, μ (⋃ i : I, ((A i j ×ˢ {i}) ×ˢ {j})) := measure_iUnion_le _
    _ ≤ ∑' j : J, ∑' i : I, μ ((A i j ×ˢ {i}) ×ˢ {j}) :=
      ENNReal.tsum_le_tsum fun j => measure_iUnion_le _
    _ ≤ ∑' j : J, ∑' i : I, C * ρ (A i j) :=
      ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun i => hcell i j _ (hA i j)
    _ = C * ((ρ.prod Measure.count).prod Measure.count) B := by
      rw [href]
      simp_rw [ENNReal.tsum_mul_left]

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
