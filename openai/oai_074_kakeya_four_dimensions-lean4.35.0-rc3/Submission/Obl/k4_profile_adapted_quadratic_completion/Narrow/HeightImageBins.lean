import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SignRegionBins
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.HeightSignDescription

/-!
Turn an ACTUAL polynomial height-image length bound into a finite code
count, including isolated critical values and a one-bin value-fit error.
Both the projected sign format and its boundary-root count are manufactured.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

theorem uniform_height_image_nearby_codes (m d D : ℕ) :
    ∃ N : ℕ,
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (Q : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → Q.totalDegree ≤ D →
      ∀ {β : ℝ}, 0 < β → ∀ F : Finset ℤ,
      (∀ j ∈ F, ∃ z : EuclideanSpace ℝ (Fin 3),
        (fun i => SignType.sign (eval (fun k => z k) (P i))) ∈ B ∧
          |((j : ℝ) + 1 / 2) * β - eval (fun k => z k) Q| ≤ β) →
      (F.card : ENNReal) * ENNReal.ofReal β ≤
        3 * (volume {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin 3),
          (fun i => SignType.sign (eval (fun k => z k) (P i))) ∈ B ∧
            eval (fun k => z k) Q = c} + (N : ENNReal) * ENNReal.ofReal β) := by
  obtain ⟨n, E, hdescription⟩ := uniform_height_sign_description m d D
  refine ⟨n * E, ?_⟩
  intro P B Q hP hQ β hβ F hocc
  obtain ⟨p, A, hp, hdesc⟩ := hdescription P B Q hP hQ
  have hocc' (j : ℤ) (hj : j ∈ F) : ∃ x : ℝ,
      (fun i => SignType.sign ((p i).eval x)) ∈ A ∧ |((j : ℝ) + 1 / 2) * β - x| ≤ β := by
    obtain ⟨z, hz, hnear⟩ := hocc j hj
    exact ⟨eval (fun k => z k) Q, (hdesc _).mpr ⟨z, hz, rfl⟩, hnear⟩
  have hbound := polynomial_sign_region_nearby_codes_bound n E p hp A hβ F hocc'
  have hset : {x : ℝ | (fun i => SignType.sign ((p i).eval x)) ∈ A} =
      {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin 3),
        (fun i => SignType.sign (eval (fun k => z k) (P i))) ∈ B ∧
          eval (fun k => z k) Q = c} := by
    ext c
    exact hdesc c
  simpa only [hset] using hbound

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
