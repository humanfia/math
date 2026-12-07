/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Norming/Renewal/GradientFreeze.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Norming/Renewal/GradientFreeze.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 23022db7e1a44e089049bfac1345f6a5127a1a96,
-- file Submission/Obl/k4_original_potential_reference_completion/Renewal/GradientFreeze.lean. Existing source attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, commit
   58fc2869, file Submission/Obl/k4_uniform_sampled_isotropic_branches/GradientFreeze.lean.
   Earlier source attributions are retained below. -/
-- Adapted from this LOT tree, o204, session x0747, commit7ddecf81.
-- Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/GradientFreeze.lean; existing source attributions retained.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Norming.Renewal.SpacetimeGradient

/-! # Freeze actual derivatives using the second jet on the comparison ball -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Norming.Renewal

open MeasureTheory Set

noncomputable section

/-- The second iterated derivative and the derivative of the derivative
have exactly the same operator norm. -/
theorem norm_second_derivative (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
  simpa only [norm_iteratedFDeriv_one] using
    (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (n := 1) (x := z))

/-- The comparison-domain second-jet bound supplies the actual derivative
freeze error between any two used base points, by the mean value theorem. -/
theorem derivative_freeze_of_second_jet
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hconvex : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    {M : ℝ} (hsecond : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) (hy : y ∈ U) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ := by
  have hdf : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hdf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
    (fun z hz => by rw [norm_second_derivative]; exact hsecond z hz) hconvex hx hy

/-- A fine base bin of radius `r` freezes the actual spatial gradient.
Both the directional tests and the strip cap are charged to the same
original law, so the result also applies to the residual `f - Q`. -/
theorem gradient_bound_from_second_jet_and_original_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Ω → EuclideanSpace ℝ (Fin 2)) (hV : Measurable V) (S : Set Ω)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (z : Ω → EuclideanSpace ℝ (Fin 3))
    (z₀ : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hconvex : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (hz₀ : z₀ ∈ U) (hz : ∀ ω ∈ S, z ω ∈ U) (W : Ω → ℝ)
    {δ K E M r B : ℝ} {threshold : ENNReal}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hE : 0 ≤ E) (hM : 0 ≤ M) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hsecond : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (hnear : ∀ ω ∈ S, ‖z ω - z₀‖ ≤ r)
    (hbreadth : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      μ (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤ threshold)
    (hmass : threshold < μ S)
    (hspeed : ∀ ω ∈ S, ‖V ω‖ ≤ B)
    (hhidden : ∀ ω ∈ S, |W ω| ≤ K)
    (htest : ∀ ω ∈ S, |fderiv ℝ f (z ω) (spacetimeDirection (V ω)) - W ω| ≤ E) :
    let R := K + E + M * r + B * (2 * (M * r))
    ‖derivativeSpatialRow (fderiv ℝ f z₀)‖ ≤ R / δ ∧
      ‖fderiv ℝ f z₀‖ ≤ R + (B + 2) * (R / δ) := by
  apply derivative_bound_from_original_tests μ V hV S (fun ω => fderiv ℝ f (z ω))
    (fderiv ℝ f z₀) W hδ hK hE (show 0 ≤ M * r by positivity) hB
    hbreadth hmass hspeed hhidden htest
  intro ω hω
  exact (derivative_freeze_of_second_jet f U hU hconvex hf hsecond hz₀ (hz ω hω)).trans
    (mul_le_mul_of_nonneg_left (hnear ω hω) hM)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Norming.Renewal
