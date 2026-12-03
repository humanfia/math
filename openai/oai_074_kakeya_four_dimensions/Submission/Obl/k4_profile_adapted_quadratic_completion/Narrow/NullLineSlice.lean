import Mathlib

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set

noncomputable section

/-- A line parallel to the first Euclidean coordinate, with two fixed dummy
coordinates. The dummy coordinates may be chosen after an a.e. statement. -/
def lineBase (v : Fin 2 → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Fin.cons x v)

theorem measurePreserving_lineBase :
    MeasurePreserving (fun p : (Fin 2 → ℝ) × ℝ => lineBase p.1 p.2)
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) volume := by
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  convert (PiLp.volume_preserving_toLp (Fin 3)).comp
    (hsplit.comp Measure.measurePreserving_swap) using 1
  ext p i
  fin_cases i <;> rfl

theorem contDiff_lineBase (v : Fin 2 → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (lineBase v) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp only [lineBase, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
  · exact contDiff_id
  · exact contDiff_const
  · exact contDiff_const

theorem continuous_lineBase (v : Fin 2 → ℝ) : Continuous (lineBase v) :=
  (contDiff_lineBase v 0).continuous

/-- A full-measure open subset of a cylinder has a full-measure open line
slice. The cylinder's first-coordinate domain need not be measurable. -/
theorem exists_full_open_line_slice
    (domain : Set ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) (hS : IsOpen S)
    (hsub : S ⊆ {z | z 0 ∈ domain})
    (hnull : volume ({z : EuclideanSpace ℝ (Fin 3) | z 0 ∈ domain} \ S) = 0) :
    ∃ v : Fin 2 → ℝ,
      IsOpen (lineBase v ⁻¹' S) ∧ lineBase v ⁻¹' S ⊆ domain ∧
      volume (domain \ lineBase v ⁻¹' S) = 0 := by
  have hpre := measurePreserving_lineBase.preimage_null hnull
  have hae := Measure.measure_ae_null_of_prod_null hpre
  obtain ⟨v, hv⟩ := hae.exists
  refine ⟨v, hS.preimage (continuous_lineBase v), ?_, ?_⟩
  · intro x hx
    exact hsub hx
  · have heq : Prod.mk v ⁻¹'
        ((fun p : (Fin 2 → ℝ) × ℝ => lineBase p.1 p.2) ⁻¹'
          ({z : EuclideanSpace ℝ (Fin 3) | z 0 ∈ domain} \ S)) =
        domain \ lineBase v ⁻¹' S := by
      ext x
      rfl
    change volume (Prod.mk v ⁻¹' _) = 0 at hv
    rw [heq] at hv
    exact hv

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
