import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PlankFamilyFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadingMass

/-!
# Whole geometric plank assignments with actual incidence mass floors

The thin T1 cover supplies priority line-mass floors. Genuine retained duration turns
them into incidence mass per actual determinant. Frame constants are located using the
source, while assignments are whole geometric priorities in the formatted eligibility set.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- Every returned frame, priority assignment and incidence mass floor refers to the SAME
actual thin plank family. The arbitrary source shading remains only in the mass witnesses. -/
theorem whole_plank_family_with_incidence_floors
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A S : Set X) (hA : MeasurableSet A) (hS : MeasurableSet S) (hSA : S ⊆ A)
    (b u : X → Plane) (hb : Measurable b) (hu : Measurable u)
    (hbu : ∀ x ∈ A, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1)
    (E : Set (X × ℝ)) (hE : MeasurableSet E) (hunit : E ⊆ S ×ˢ Icc (0 : ℝ) 1)
    {θ density mass s₀ : ℝ} (hθ : 0 < θ) (hdensity : 0 < density)
    (hdur : ∀ x ∈ S, ENNReal.ofReal θ ≤ incidenceDuration E x)
    {D n : ℕ} (hD : 1 ≤ D) (q : Fin n → PhysicalPlank D)
    (hthin : ∀ j, (q j).narrow < s₀)
    (hmass : ∀ j, density * (q j).narrow * (q j).wide ≤
      (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j))
    (htotal : mass / 2 ≤ ∑ j, (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j)) :
    let assigned := fun j => firstAssignment (fun j => (q j).fitSet b u) j ∩ A
    Pairwise (fun i j => Disjoint (assigned i) (assigned j)) ∧
      (∀ j, MeasurableSet (assigned j)) ∧
      ∃ c w : Fin n → Plane, ∃ Q : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ j, (Q j).det ≠ 0 ∧ ‖c j‖ + ‖w j‖ ≤ 2 ∧
          (∑ i : Fin 2, ∑ k : Fin 2, (|(Q j) i k| + |(Q j)⁻¹ i k|)) ≤ 32 * (D : ℝ) ∧
          (∑ i : Fin 2, ∑ k : Fin 2, |(Q j) i k|) ≤ 16 ∧
          |(Q j).det| = 4 * (q j).narrow * (q j).wide ∧ |(Q j).det| < 8 * s₀ ∧
          (∀ x ∈ assigned j, ∀ t ∈ Icc (0 : ℝ) 1,
            ‖Matrix.toEuclideanLin (Q j)⁻¹ (b x + t • u x - c j - t • w j)‖ ≤ 2) ∧
          (θ * density / 4) * |(Q j).det| ≤
            (μ.prod volume).real (E ∩ (assigned j ×ˢ univ))) ∧
        θ * (mass / 2) ≤ ∑ j, (μ.prod volume).real (E ∩ (assigned j ×ˢ univ)) := by
  classical
  dsimp only
  let assigned := fun j => firstAssignment (fun j => (q j).fitSet b u) j ∩ A
  have hfitm (j : Fin n) : MeasurableSet ((q j).fitSet b u) :=
    measurableSet_fullTracePlank b u hb hu _ _ _ _ _ _
  have hfirst (j : Fin n) : MeasurableSet (firstAssignment (fun j => (q j).fitSet b u) j) :=
    measurableSet_firstAssignment _ hfitm j
  have hinc (j : Fin n) :
      θ * (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) ≤
        (μ.prod volume).real (E ∩ (assigned j ×ˢ univ)) := by
    have hh := shading_mass_of_duration μ S hS E hE (fun z hz => ⟨mem_univ _, (hunit hz).2⟩)
      hθ.le hdur _ (hfirst j)
    have heq : E ∩ (firstAssignment (fun j => (q j).fitSet b u) j ×ˢ univ) =
        E ∩ (assigned j ×ˢ univ) := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1, ⟨hz.2.1, hSA (hunit hz.1).1⟩, mem_univ _⟩
      · intro hz
        exact ⟨hz.1, hz.2.1.1, mem_univ _⟩
    simpa only [heq] using hh
  obtain ⟨c, w, Q, hframes⟩ := finite_frames_of_positive_thin_planks μ A S hS hSA b u hbu
    hD q hdensity hthin hmass
  refine ⟨?_, fun j => (hfirst j).inter hA, c, w, Q, ?_, ?_⟩
  · intro i j hij
    exact (firstAssignment_disjoint (fun j => (q j).fitSet b u) hij).mono
      inter_subset_left inter_subset_left
  · intro j
    obtain ⟨hQ, hcw, hbudget, hentries, hdet, hthin, hfit⟩ := hframes j
    refine ⟨hQ, hcw, hbudget, hentries, hdet, hthin, hfit, ?_⟩
    calc (θ * density / 4) * |(Q j).det| = θ * (density * (q j).narrow * (q j).wide) := by
           rw [hdet]
           ring
         _ ≤ θ * (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) :=
           mul_le_mul_of_nonneg_left (hmass j) hθ.le
         _ ≤ _ := hinc j
  · calc θ * (mass / 2) ≤ θ * ∑ j, (μ.restrict S).real
           (firstAssignment (fun j => (q j).fitSet b u) j) :=
           mul_le_mul_of_nonneg_left htotal hθ.le
         _ = ∑ j, θ * (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) :=
           Finset.mul_sum _ _ _
         _ ≤ _ := Finset.sum_le_sum (fun j _ => hinc j)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
