import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FloerStationaryApproximation
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__spatialDefectActionApproximation.Limit
set_option linter.unusedVariables false

/-! # Approximation of stationary actions with spatial L² defects -/

open Submission.Obl.Weinstein__spatialDefectActionApproximation
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FloerStationaryApproximation
open Filter Set

theorem Submission.Weinstein.spatialDefectActionApproximation : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (r : ℝ) (d e : ℤ), 1 < r → (e = 1 ∨ e = -1) → Submission.Lib.FramedFloerTransport.ReducibleMargin g h r e (e * d) → (∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h r w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g r w 1 0) → ∀ K δ τ : ℝ, 0 ≤ K → 0 < δ → 0 < τ → ∀ᶠ n : ℕ in Filter.atTop, Submission.Lib.FiniteMorseApproximation.spatialValues g h r d K n ⊆ Metric.thickening τ (Submission.Lib.FloerStationaryApproximation.approximateValues g h r d K δ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _ h r d e hr sign hm reg K δ τ _ hδ hτ
  by_contra fail
  obtain ⟨k,hk,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp fail)
  choose b hb outside using fun n => Set.not_subset.mp (bad n)
  obtain ⟨v,hv,φ,_,lim⟩ := action_subsequence g h (zero_lt_one.trans hr) sign hm reg hδ.le
    k hk.tendsto_atTop b hb
  obtain ⟨n,hn⟩ := (lim.eventually (Metric.ball_mem_nhds v hτ)).exists
  exact outside (φ n) (Metric.mem_thickening_iff.mpr ⟨v,hv,hn⟩)
