import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__finiteSampleFloerTransport
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.FromFiniteTransport

/-! Rational Floer levels from the finite-sample transport of a reference degree. -/

theorem Submission.Weinstein.rationalFloerSpectralLevels : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → (∀ (q : ℚ) (w : Submission.Lib.FramedMonopole.Configuration I M), 1 < (q : ℝ) → Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g (q : ℝ) w 1 0) → ∀ N : ℕ, ∃ (d : ℤ) (T : ℝ) (m : ℚ → ℝ), (N : ℤ) < |d| ∧ (∀ q : ℚ, T < (q : ℝ) → ∃ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w ∧ w.spinor ≠ 0 ∧ (∀ j : ℤ, Submission.Lib.FramedMonopole.HasGrading g (q : ℝ) w j → j = d) ∧ m q = (Submission.Lib.FramedMonopole.charge g h w - (q : ℝ) * Submission.Lib.FramedMonopole.energy g 0 w) / 2) ∧ ∀ r : ℝ, T < r → ∀ η : ℝ, 0 < η → ∃ U ∈ nhds r, ∀ p q : ℚ, (p : ℝ) ∈ U → (q : ℝ) ∈ U → |m p - m q| < η := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g ha
  exact Submission.Obl.Weinstein__rationalFloerSpectralLevels.rational_levels_from_transport g
    (Submission.Weinstein.finiteSampleFloerTransport E H I M a da c g ha)
