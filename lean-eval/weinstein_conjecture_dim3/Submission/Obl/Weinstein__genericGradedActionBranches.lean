import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__parametricIrreducibleTransversality
import Submission.Obl.Weinstein__genericGradedActionBranches.LocalLists

open Submission.Obl.Weinstein__genericGradedActionBranches
open Filter MeasureTheory

set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.genericGradedActionBranches`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__genericGradedActionBranches`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__genericGradedActionBranches/`
belong to this obligation.
-/

theorem Submission.Weinstein.genericGradedActionBranches : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ ε : ℝ, 0 < ε → ∃ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε ∧ (∀ (q : ℚ) (w : Submission.Lib.FramedMonopole.Configuration I M), 1 < (q : ℝ) → Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g (q : ℝ) w 1 0) ∧ ∀ d : ℤ, ∃ (S : Set ℝ) (T : ℝ), (∀ x y : ℝ, (S ∩ Set.Icc x y).Finite) ∧ ∀ r : ℝ, T < r → r ∉ S → ∃ (k : ℕ) (v : Fin k → ContinuousMap ℝ ℝ) (p : Fin k → Submission.Lib.FramedMonopole.Configuration I M), Function.Injective (fun i : Fin k => (v i) r) ∧ (∀ i : Fin k, Submission.Lib.FramedMonopole.Solves g h r (p i) ∧ (∀ j : ℤ, Submission.Lib.FramedMonopole.HasGrading g r (p i) j → j = d) ∧ (v i) r = (Submission.Lib.FramedMonopole.charge g h (p i) - r * Submission.Lib.FramedMonopole.energy g 0 (p i)) / 2 ∧ HasDerivAt (fun s : ℝ => (v i) s) (-(Submission.Lib.FramedMonopole.energy g 0 (p i)) / 2) r) ∧ ∃ U ∈ nhds r, ∀ q : ℚ, (q : ℝ) ∈ U → ∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.HasGrading g (q : ℝ) w d → ∃ i : Fin k, (Submission.Lib.FramedMonopole.charge g h w - (q : ℝ) * Submission.Lib.FramedMonopole.energy g 0 w) / 2 = (v i) (q : ℝ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g ha ε hε
  obtain ⟨h, hsmall, htrans, hae⟩ :=
    Submission.Weinstein.parametricIrreducibleTransversality E H I M a da c g ha (ε/2) (half_pos hε)
  have hreg : ∀ᵐ r : ℝ, 1 < r → RegularIrreducibles g h r :=
    hae.mono fun r hr hr1 w hw hn => hr hr1 w ⟨hw, hn⟩
  obtain ⟨k, hk, hq, htail⟩ :=
    rational_and_branches_of_ae g hε hsmall hreg (graded_tail_of_parameter_regular g htrans)
  refine ⟨k, hk, fun q w hq1 => hq q hq1 w, fun d => ?_⟩
  obtain ⟨S, T, hfin, hlists⟩ := htail d
  refine ⟨S, T, hfin, fun r hr hs => ?_⟩
  obtain ⟨n, v, p, hinj, hvalues, hcover⟩ := hlists r hr hs
  obtain ⟨U, hU, hu⟩ := hcover.exists_mem
  exact ⟨n, v, p, hinj, hvalues, U, hU, fun q hqU => hu (q : ℝ) hqU⟩
