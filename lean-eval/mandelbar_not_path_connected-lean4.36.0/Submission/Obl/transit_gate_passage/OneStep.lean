import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.Interpolation

/-!
# The one-step logarithmic coordinate estimate

This combines the root-pair algebra and Cauchy bounds. The only remaining
branch condition is the pair of logarithmic increment identities; no lower
bound on the separation of the fixed points is required.
-/

open Complex Metric

namespace Submission.Obl.transit_gate_passage

/-- A logarithmic coordinate with arbitrary choices of the two logarithm branches. -/
noncomputable def logarithmicCoordinate (Ls Lt : ℂ → ℂ) (s t Rs Rt K : ℂ) (w : ℂ) : ℂ :=
  (Rs / (s - t) + 1 / 2) * Ls w + (-Rt / (s - t) + 1 / 2) * Lt w - K

/-- Normalizing the coordinate by an additive constant does not change its step. -/
theorem logarithmicCoordinate_step {F Ls Lt : ℂ → ℂ} {s t Rs Rt q K w : ℂ}
    (hs : Ls (F w) - Ls w = Complex.log (1 + (w - t) * q))
    (ht : Lt (F w) - Lt w = Complex.log (1 + (w - s) * q)) :
    logarithmicCoordinate Ls Lt s t Rs Rt K (F w) -
      logarithmicCoordinate Ls Lt s t Rs Rt K w = residueStep s t Rs Rt q w := by
  unfold logarithmicCoordinate residueStep
  linear_combination (Rs / (s - t) + 1 / 2) * hs + (-Rt / (s - t) + 1 / 2) * ht

/-- A common quadratic error bound for all nearby pairs of split fixed points. -/
theorem norm_residueStep_sub_one_le_of_analytic_unit
    {Q : ℂ → ℂ} {z s t w : ℂ} {R M K d : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hQ : ∀ v ∈ closedBall z (4 * R), DifferentiableAt ℂ (fun x => (Q x)⁻¹) v)
    (hb : ∀ v ∈ closedBall z (4 * R), ‖(Q v)⁻¹‖ ≤ M)
    (hs : s ∈ closedBall z R) (ht : t ∈ closedBall z R) (hw : w ∈ closedBall z R)
    (hst : s ≠ t) (hqw : Q w ≠ 0) (hQw : ‖Q w‖ ≤ K)
    (hws : ‖w - s‖ ≤ d) (hwt : ‖w - t‖ ≤ d) (hsmall : K * d ≤ 1 / 2) :
    ‖residueStep s t (Q s)⁻¹ (Q t)⁻¹ (Q w) w - 1‖ ≤
      ((3 + 2 * (K * (M / R ^ 2)) + 3 * (M / R)) * K ^ 2) * d ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hr : 0 ≤ K * d := mul_nonneg hK0 hd
  have hdK : d ≤ K * d := by nlinarith
  have hxs : ‖(w - s) * Q w‖ ≤ K * d := by
    rw [norm_mul]
    calc _ ≤ d * K := mul_le_mul hws hQw (norm_nonneg _) hd
      _ = K * d := by ring
  have hxt : ‖(w - t) * Q w‖ ≤ K * d := by
    rw [norm_mul]
    calc _ ≤ d * K := mul_le_mul hwt hQw (norm_nonneg _) hd
      _ = K * d := by ring
  obtain ⟨hB, hE⟩ := reciprocal_interpolation_bounds hR hQ hb hs ht hw hst hqw
  have hE' : ‖Q w * reciprocalInterpolant (Q s)⁻¹ (Q t)⁻¹ s t w - 1‖ ≤
      (K * (M / R ^ 2)) * (K * d) ^ 2 := by
    apply hE.trans
    calc ‖Q w‖ * (M / R ^ 2) * ‖w - s‖ * ‖w - t‖
        ≤ K * (M / R ^ 2) * d * d := by gcongr
      _ ≤ K * (M / R ^ 2) * (K * d) * (K * d) := by gcongr
      _ = (K * (M / R ^ 2)) * (K * d) ^ 2 := by ring
  have he := norm_residueStep_sub_one_le hst hqw hr hsmall hxt hxs hE' hB
  convert he using 1
  ring

/-- One-step control for any compatible pair of logarithm branches. -/
theorem norm_logarithmicCoordinate_step_sub_one_le
    {F Q Ls Lt : ℂ → ℂ} {z s t w Kin : ℂ} {R M K d : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hQ : ∀ v ∈ closedBall z (4 * R), DifferentiableAt ℂ (fun x => (Q x)⁻¹) v)
    (hb : ∀ v ∈ closedBall z (4 * R), ‖(Q v)⁻¹‖ ≤ M)
    (hs : s ∈ closedBall z R) (ht : t ∈ closedBall z R) (hw : w ∈ closedBall z R)
    (hst : s ≠ t) (hqw : Q w ≠ 0) (hQw : ‖Q w‖ ≤ K)
    (hws : ‖w - s‖ ≤ d) (hwt : ‖w - t‖ ≤ d) (hsmall : K * d ≤ 1 / 2)
    (hLs : Ls (F w) - Ls w = Complex.log (1 + (w - t) * Q w))
    (hLt : Lt (F w) - Lt w = Complex.log (1 + (w - s) * Q w)) :
    ‖logarithmicCoordinate Ls Lt s t (Q s)⁻¹ (Q t)⁻¹ Kin (F w) -
      logarithmicCoordinate Ls Lt s t (Q s)⁻¹ (Q t)⁻¹ Kin w - 1‖ ≤
      ((3 + 2 * (K * (M / R ^ 2)) + 3 * (M / R)) * K ^ 2) * d ^ 2 := by
  rw [logarithmicCoordinate_step hLs hLt]
  exact norm_residueStep_sub_one_le_of_analytic_unit hR hM hK hd hQ hb hs ht hw
    hst hqw hQw hws hwt hsmall

end Submission.Obl.transit_gate_passage
