import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ThinPlankFrames
import Submission.Lib.K4FinitePlankAtlases.Assignments

/-! Actual frames of the returned thin planks, on whole geometric priority assignments. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases

noncomputable section

/-- The source locates the chart constants; every assignment is the whole eligible
geometric first fit. No measurable source cut is inserted into that assignment. -/
theorem finite_frames_of_positive_thin_planks
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A S : Set X) (hS : MeasurableSet S) (hSA : S ⊆ A)
    (b u : X → Plane) (hbu : ∀ x ∈ A, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1)
    {D n : ℕ} (hD : 1 ≤ D) (q : Fin n → PhysicalPlank D)
    {density s₀ : ℝ} (hdensity : 0 < density)
    (hthin : ∀ j, (q j).narrow < s₀)
    (hmass : ∀ j, density * (q j).narrow * (q j).wide ≤
      (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j)) :
    ∃ c w : Fin n → Plane, ∃ Q : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ j, (Q j).det ≠ 0 ∧ ‖c j‖ + ‖w j‖ ≤ 2 ∧
        (∑ i : Fin 2, ∑ k : Fin 2, (|(Q j) i k| + |(Q j)⁻¹ i k|)) ≤ 32 * (D : ℝ) ∧
        (∑ i : Fin 2, ∑ k : Fin 2, |(Q j) i k|) ≤ 16 ∧
        |(Q j).det| = 4 * (q j).narrow * (q j).wide ∧ |(Q j).det| < 8 * s₀ ∧
        ∀ x ∈ firstAssignment (fun j => (q j).fitSet b u) j ∩ A,
          ∀ t ∈ Icc (0 : ℝ) 1,
          ‖Matrix.toEuclideanLin (Q j)⁻¹ (b x + t • u x - c j - t • w j)‖ ≤ 2 := by
  classical
  have hframes (j : Fin n) := by
    have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hn : 0 < (q j).narrow := (div_pos zero_lt_one hDp).trans_le (q j).narrow_ge_mesh
    have hw : 0 < (q j).wide := hn.trans_le (q j).narrow_le_wide
    have hpos : 0 < (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) :=
      (mul_pos (mul_pos hdensity hn) hw).trans_le (hmass j)
    have hnon : (firstAssignment (fun j => (q j).fitSet b u) j ∩ S).Nonempty := by
      apply nonempty_of_measure_ne_zero (μ := μ)
      intro hzero
      have hz : (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) = 0 := by
        change ((μ.restrict S) _).toReal = 0
        rw [Measure.restrict_apply' hS, hzero, ENNReal.toReal_zero]
      linarith only [hpos, hz]
    have hwhole : (firstAssignment (fun j => (q j).fitSet b u) j ∩ A).Nonempty :=
      by obtain ⟨x,hx⟩ := hnon; exact ⟨x,hx.1,hSA hx.2⟩
    exact bounded_frame_of_thin_plank hD b u (q j)
      (firstAssignment (fun j => (q j).fitSet b u) j ∩ A) hwhole
      (fun x hx => hbu x hx.2) (fun x hx => hx.1.1) (hthin j)
  choose c w Q hspec using hframes
  exact ⟨c, w, Q, hspec⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
