import Mathlib
import ChallengeDeps
import Submission.Obl.incircle_touchpoints
import Submission.Obl.tangent_at_antipode
import Submission.Obl.tangent_points_on_bc
import Submission.Obl.bisector_foot_position
import Submission.Obl.homothety_and_power
set_option linter.unusedVariables false

/-!
# `Submission.xy_homothety`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.xy_homothety`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/xy_homothety/`
belong to this obligation.
-/

theorem Submission.xy_homothety : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y : Pt) (ω : EuclideanGeometry.Sphere Pt) (hABC : AffineIndependent ℝ ![A, B, C]), (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).incenter = I → (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).insphere = ω → X ∈ line[ℝ, B, C] → X ≠ C → ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction) → Y ∈ line[ℝ, B, C] → Y ≠ B → ω.IsTangent (AffineSubspace.mk' Y (line[ℝ, A, B]).direction) → ∃ Q : Pt, ∃ lam : ℝ, Q ∈ line[ℝ, B, C] ∧ Q ∈ line[ℝ, A, I] ∧ Sbtw ℝ B Q C ∧ lam < 0 ∧ Y -ᵥ Q = lam • (B -ᵥ Q) ∧ X -ᵥ Q = lam • (C -ᵥ Q) ∧ lam * dist Q B * dist Q C = - (dist Q I) ^ 2 := by
  intro V Pt _ _ _ _ _ A B C I X Y ω hABC hI hω hX hXne hXt hY hYne hYt
  have h1 := Submission.incircle_touchpoints A B C I X Y ω (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) hABC rfl hI hω hX hXne hXt hY hYne hYt
  have h2 := Submission.tangent_at_antipode A B C I X Y ω (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) hABC rfl hI hω hX hXne hXt hY hYne hYt
  have h3 := Submission.tangent_points_on_bc A B C I X Y ω (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) hABC rfl hI hω hX hXne hXt hY hYne hYt h2.1 h2.2 h1
  obtain ⟨Q, hQbc, hQai, hQpos⟩ := Submission.bisector_foot_position A B C I X Y ω (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) hABC rfl hI hω hX hXne hXt hY hYne hYt h1
  obtain ⟨lam, hneg, hsbtw, hYh, hXh, hpow⟩ := Submission.homothety_and_power A B C I X Y ω (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) hABC rfl hI hω hX hXne hXt hY hYne hYt Q hQbc hQai hQpos h3.1 h3.2
  exact ⟨Q, lam, hQbc, hQai, hsbtw, hneg, hYh, hXh, hpow⟩
