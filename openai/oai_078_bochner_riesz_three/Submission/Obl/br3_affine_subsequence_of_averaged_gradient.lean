import Mathlib
import ChallengeDeps
import Submission.Obl.br3_affine_subsequence_of_averaged_gradient.Selection
import Submission.Obl.br3_affine_subsequence_of_averaged_gradient.Blowup
set_option linter.unusedVariables false

/-!
# `Submission.br3_affine_subsequence_of_averaged_gradient`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_affine_subsequence_of_averaged_gradient`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_affine_subsequence_of_averaged_gradient/`
belong to this obligation.
-/

theorem Submission.br3_affine_subsequence_of_averaged_gradient : ∀ m:ℕ,∀ (C:Set (Fin m → ℝ)),IsClosed C → Convex ℝ C → (0:Fin m → ℝ) ∈ C → (interior C).Nonempty → ∀ (K:NNReal) (f:(Fin m → ℝ) → ℝ),LipschitzWith K f → ∀ (W:Set (ℝ × ℝ)),IsOpen W → ∀ (P:(ℝ × ℝ) → Fin m → ℝ),Continuous P → ∀ (d:Fin m → ℝ) (A:Fin m → (ℝ × ℝ) → ℝ),(∀ α,Measurable (A α)) → (∀ α q,0 ≤ A α q ∧ A α q ≤ d α) → (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∀ R:ℝ,0 < R → Filter.Tendsto (fun h:ℝ => ∫ q in Q,∫ ξ in C ∩ Metric.closedBall 0 R,∑ α:Fin m,|(fderiv ℝ f (P q+h • ξ)) (Pi.single α 1)-A α q|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0:ℝ))) → ∃ h:ℕ → ℝ,(∀ l,0 < h l) ∧ Filter.Tendsto h Filter.atTop (nhds (0:ℝ)) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,∀ R ε:ℝ,0 < R → 0 < ε → ∀ᶠ l in Filter.atTop,∀ ξ:Fin m → ℝ,ξ ∈ C → ‖ξ‖ ≤ R → |(f (P q+h l • ξ)-f (P q))/h l-(∑ α:Fin m,A α q*ξ α)| ≤ ε) := by
  intro m C hC hconv h0 hint K f hf W hW P hP d A hA hbound hlim
  obtain ⟨h, hpos, htend, hae⟩ :=
    Submission.Obl.br3_affine_subsequence_of_averaged_gradient.select_gradient_scales
      m C hC K f hf W hW P hP d A hA hbound hlim
  refine ⟨h, hpos, htend, ?_⟩
  filter_upwards [hae] with q hq
  exact Submission.Obl.br3_affine_subsequence_of_averaged_gradient.pointwise_affine
    hC hconv h0 hint hf (P q) (fun α => A α q) h hpos hq
