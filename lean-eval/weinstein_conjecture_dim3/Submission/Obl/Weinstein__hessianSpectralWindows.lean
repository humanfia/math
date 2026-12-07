import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__hessianSpectralWindows.WeakChart
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianFamilies
import Submission.Obl.Weinstein__hessianSpectralWindows.PhysicalSections

open Submission.Obl.Weinstein__hessianSpectralWindows
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.hessianSpectralWindows`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__hessianSpectralWindows`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__hessianSpectralWindows/`
belong to this obligation.
-/

theorem Submission.Weinstein.hessianSpectralWindows : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (r : ℝ) (u : ℝ × ℝ → Submission.Lib.FramedMonopole.Configuration I M) (k : ℝ × ℝ → ℝ), (∀ z : ℝ × ℝ, ContMDiff I (modelWithCornersSelf ℝ Submission.Lib.FramedMonopole.Spinor) ((⊤ : ENat) : WithTop ENat) (u z).spinor) → Continuous (fun z : (ℝ × ℝ) × M => g.frame.components (u z.1).potential z.2) → Continuous (fun z : (ℝ × ℝ) × M => (u z.1).spinor z.2) → Continuous k → (∀ z : ℝ × ℝ, ∃ w : ℝ, 0 < w ∧ Filter.Eventually (fun y : ℝ × ℝ => Submission.Lib.FramedMonopole.inGap g r (u y) (k y) w ∧ Submission.Lib.FramedMonopole.inGap g r (u y) (k y) (-w)) (nhds z)) ∧ ∀ (γ : ℝ → ℝ × ℝ) (s t l h : ℝ), Continuous γ → s ≤ t → 0 < l → 0 < h → (∀ x ∈ Set.Icc s t, Submission.Lib.FramedMonopole.inGap g r (u (γ x)) (k (γ x)) l ∧ Submission.Lib.FramedMonopole.inGap g r (u (γ x)) (k (γ x)) h) → (Submission.Lib.FramedMonopole.windowRank g r (u (γ s)) (k (γ s)) h : ℤ) - (Submission.Lib.FramedMonopole.windowRank g r (u (γ s)) (k (γ s)) l : ℤ) = (Submission.Lib.FramedMonopole.windowRank g r (u (γ t)) (k (γ t)) h : ℤ) - (Submission.Lib.FramedMonopole.windowRank g r (u (γ t)) (k (γ t)) l : ℤ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g r u k hu hB hΦ hk
  apply VariationHilbert.hessian_spectral_windows_of_resolution g r u k hu hB hΦ hk
  intro z
  apply VariationHilbert.hessian_resolution_of_weak_eigen g (hu z) r (k z)
  intro e w he
  exact weakEigen_smooth_rep g r (u z) (k z) e (hu z) he
