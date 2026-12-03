import Submission.Obl.br3_endpoint_expansion.Decomposition

namespace Submission.Obl.br3_endpoint_expansion

open MeasureTheory Set
open scoped Interval Topology

noncomputable def endpointAmplitude (β : ℝ) (c : ℂ) (R : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp ((R : ℂ) * (c * (t : ℂ)))

lemma endpoint_moment_integral {β : ℝ} (hβ : 0 ≤ β) (c : ℂ) (j : ℕ) (R : ℝ) :
    (∫ t in (0 : ℝ)..2, endpointWeight β t * (c * (t : ℂ)) ^ j *
      Complex.exp ((R : ℂ) * (c * (t : ℂ)))) =
      c ^ j * (∫ t in (0 : ℝ)..2, ((t ^ (β + (j : ℝ)) : ℝ) : ℂ) * endpointFactor β t *
        Complex.exp ((c * (R : ℂ)) * (t : ℂ))) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have ht0 : 0 ≤ t := (show t ∈ Icc (0 : ℝ) 2 by simpa using ht).1
  rw [Real.rpow_add_of_nonneg ht0 hβ (Nat.cast_nonneg j), Real.rpow_natCast,
    Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, endpointWeight]
  rw [show (R : ℂ) * (c * (t : ℂ)) = (c * (R : ℂ)) * (t : ℂ) by ring]
  ring

lemma endpointAmplitude_decomposition {β : ℝ} (hβ : 0 ≤ β) (c : ℂ) (R : ℝ) :
    (∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ β : ℝ) : ℂ) *
      Complex.exp (c * ((R * z : ℝ) : ℂ))) =
      Complex.exp (c * (R : ℂ)) * endpointAmplitude β (-c) R +
      Complex.exp (-(c * (R : ℂ))) * endpointAmplitude β c R := by
  have hm : (∫ t in (0 : ℝ)..2, endpointWeight β t *
      Complex.exp (-(c * (R : ℂ)) * (t : ℂ))) = endpointAmplitude β (-c) R := by
    unfold endpointAmplitude
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    congr 1
    congr 1
    ring
  have hp : (∫ t in (0 : ℝ)..2, endpointWeight β t *
      Complex.exp ((c * (R : ℂ)) * (t : ℂ))) = endpointAmplitude β c R := by
    unfold endpointAmplitude
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    congr 1
    congr 1
    ring
  calc
    _ = ∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ β : ℝ) : ℂ) *
        Complex.exp ((c * (R : ℂ)) * (z : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only
      push_cast
      congr 1
      congr 1
      ring
    _ = _ := (endpoint_decomposition hβ (c * (R : ℂ))).trans (by rw [hm, hp])

end Submission.Obl.br3_endpoint_expansion
