import Mathlib

namespace Submission.Obl.k4_adapted_affine_cube_cover

open MeasureTheory Set
open scoped ENNReal

/-- Select and enumerate finitely many small cubes from a covering family of larger cells. -/
theorem select_finite_packing {E ι : Type*} [MeasurableSpace E]
    (μ : Measure E) (cube : E → Set E) (cell : ι → Set E) (origin : ι → E)
    (S : Set ι) (hS : S.Finite) (B U : Set E) (M : ℝ≥0∞)
    (hcover : B ⊆ ⋃ i ∈ S, cell i)
    (hdisj : S.Pairwise (fun i j => Disjoint (cube (origin i)) (cube (origin j))))
    (hsub : ∀ i ∈ S, cube (origin i) ⊆ U)
    (hvolume : ∀ i ∈ S, μ (cell i) ≤ M * μ (cube (origin i))) :
    ∃ (k : ℕ) (a : Fin k → E),
      (∀ h, cube (a h) ⊆ U) ∧
      Pairwise (fun h j => Disjoint (cube (a h)) (cube (a j))) ∧
      μ B ≤ M * ∑ h, μ (cube (a h)) := by
  classical
  let := hS.fintype
  let k := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  refine ⟨k, fun h => origin (e h), fun h => hsub _ (e h).property, ?_, ?_⟩
  · intro h j hne
    exact hdisj (e h).property (e j).property (fun heq => hne (e.injective (Subtype.ext heq)))
  · have hcover' : B ⊆ ⋃ h : Fin k, cell (e h) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
      exact mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, by simpa only [Equiv.apply_symm_apply] using hxi⟩
    calc
      μ B ≤ μ (⋃ h : Fin k, cell (e h)) := measure_mono hcover'
      _ ≤ ∑ h : Fin k, μ (cell (e h)) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ h : Fin k, M * μ (cube (origin (e h))) :=
        Finset.sum_le_sum (fun h _ => hvolume _ (e h).property)
      _ = M * ∑ h : Fin k, μ (cube (origin (e h))) := (Finset.mul_sum _ _ _).symm

end Submission.Obl.k4_adapted_affine_cube_cover
