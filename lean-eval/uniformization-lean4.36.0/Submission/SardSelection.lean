import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set

namespace Submission

/-- Critical values of a real function relative to a possibly non-open parameter set. -/
noncomputable def criticalValuesWithin (f : ℝ → ℝ) (s : Set ℝ) : Set ℝ :=
  f '' {x | x ∈ s ∧ (fderivWithin ℝ f s x).det = 0}

/-- The one-dimensional case of Sard's lemma, in the form needed to select circle radii. -/
theorem volume_criticalValuesWithin_eq_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hf : DifferentiableOn ℝ f s) :
    volume (criticalValuesWithin f s) = 0 := by
  apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (μ := volume) (f' := fun x => fderivWithin ℝ f s x)
  · intro x hx
    exact (hf x hx.1).hasFDerivWithinAt.mono fun _ hy => hy.1
  · intro x hx
    exact hx.2

/-- The union of the critical-value sets of finitely many real functions. -/
noncomputable def finiteCriticalValues {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (s : ι → Set ℝ) : Set ℝ :=
  ⋃ i, criticalValuesWithin (f i) (s i)

theorem volume_finiteCriticalValues_eq_zero {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {s : ι → Set ℝ}
    (hf : ∀ i, DifferentiableOn ℝ (f i) (s i)) :
    volume (finiteCriticalValues f s) = 0 := by
  exact measure_iUnion_null fun i => volume_criticalValuesWithin_eq_zero (hf i)

/-- A nonempty interval contains a value regular for every function in a finite family and
avoiding an additional finite set. -/
theorem exists_common_regularValue_avoiding {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (s : ι → Set ℝ)
    (hf : ∀ i, DifferentiableOn ℝ (f i) (s i))
    (forbidden : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, r ∉ forbidden ∧
      ∀ i x, x ∈ s i → f i x = r →
        (fderivWithin ℝ (f i) (s i) x).det ≠ 0 := by
  let bad : Set ℝ := finiteCriticalValues f s ∪ (forbidden : Set ℝ)
  have hbad : volume bad = 0 :=
    measure_union_null (volume_finiteCriticalValues_eq_zero hf)
      (forbidden.measure_zero volume)
  have hpos : 0 < volume (Set.Ioo a b) :=
    (Measure.measure_Ioo_pos volume).2 hab
  have hnsub : ¬ Set.Ioo a b ⊆ bad := by
    intro hsub
    exact hpos.ne' (measure_mono_null hsub hbad)
  obtain ⟨r, hr, hrbad⟩ := Set.not_subset.mp hnsub
  refine ⟨r, hr, ?_, ?_⟩
  · intro hforbidden
    exact hrbad (Or.inr hforbidden)
  · intro i x hx hfx hcritical
    apply hrbad
    apply Or.inl
    apply Set.mem_iUnion.mpr
    exact ⟨i, x, ⟨hx, hcritical⟩, hfx⟩

end Submission
