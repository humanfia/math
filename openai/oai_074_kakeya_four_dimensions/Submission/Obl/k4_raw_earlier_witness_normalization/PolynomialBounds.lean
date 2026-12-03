import Submission.Obl.k4_raw_earlier_witness_normalization.Assembly
import Submission.Obl.k4_raw_earlier_witness_normalization.Scaling

namespace Submission.Obl.k4_raw_earlier_witness_normalization

open MvPolynomial

/-- Evaluation and the two hidden derivative identities give all normalized bounds. -/
theorem normalizedBounds_of_evaluation
    (T : Poly → Poly) (K δ t₀ q B : ℝ) (c u : Plane)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (hB : 0 < B) (P S : Poly) (p : Point)
    (hvalue : ∀ Q, eval (fun i => earlierCoordinates t₀ q B c u D p i) (T Q) =
      eval (fun i => p i) Q)
    (hfirst : ∀ Q, eval (fun i => earlierCoordinates t₀ q B c u D p i) (pderiv 3 (T Q)) =
      B⁻¹ * eval (fun i => p i) (pderiv 3 Q))
    (hsecond : ∀ Q, eval (fun i => earlierCoordinates t₀ q B c u D p i)
      (pderiv 3 (pderiv 3 (T Q))) =
      (B⁻¹) ^ 2 * eval (fun i => p i) (pderiv 3 (pderiv 3 Q)))
    (h : rawBounds K δ t₀ q B c u D P S p) :
    normalizedBounds K δ (T P) (T S) (earlierCoordinates t₀ q B c u D p) := by
  rcases h with ⟨hbase, hP, hPlower, hPfirst, hPsecond, hS, hSfirst, hSsecond⟩
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hvalue]
  · rw [hfirst]
    exact rescale_first_ge hB hPlower
  · rw [hfirst]
    exact rescale_first_le hB hPfirst
  · rw [hsecond]
    exact rescale_second_le hB hPsecond
  · rwa [hvalue]
  · rw [hfirst]
    exact rescale_first_le hB hSfirst
  · rw [hsecond]
    exact rescale_second_le hB hSsecond

end Submission.Obl.k4_raw_earlier_witness_normalization
