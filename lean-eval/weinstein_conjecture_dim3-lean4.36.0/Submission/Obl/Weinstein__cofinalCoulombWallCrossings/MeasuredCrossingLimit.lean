-- Adapted from this LOT tree, o070/x0183 at fb27250, MeasuredCrossingLimit.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, MeasuredCrossingLimit.lean.
-- Adapted from this LOT tree, o060/x0156 at 41bfad9, MeasuredCrossingLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ForcedRowsLimit
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredForceTests
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ForcedLimit

/-! # Realizing a forced crossing from finite measured errors and collar budgets -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open VariationHilbert MeasureTheory Set Filter QuadraticTests
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Local physical L² compactness, measured errors and finite action budgets give
a genuine forced crossing at the limiting two levels with the same magnetic bound. -/
theorem forced_of_measured_limit (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW)))
    {l' v' ε η : ℕ → ℝ} {l v δ : ℝ}
    (hl : Tendsto l' atTop (𝓝 l)) (hv : Tendsto v' atTop (𝓝 v))
    (he : Tendsto ε atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (rows : ∀ s t : ℝ, s ≤ t → ∀ᶠ n in atTop, ∀ u ∈ Icc s t,
      MeasuredForce g (fun x => Extended.residual g h ρ (F n) (u,x)) δ (η n))
    (budget : ∀ s ≤ 0, ∀ t ≥ 1, ∀ᶠ n in atTop,
      (∫ u in s..t, ‖KineticTests.path g (KineticTests.smooth_velocity g (hF n)) u‖^2) ≤
        (1+ε n) * ((∫ u in s..t, contactPower g ρ (fun z => (F n z).1) u) - (v' n-l' n))) :
    ForcedCrossing g h ρ δ l v := by
  obtain ⟨mag,spin⟩ := forced_rows_limit g h hρ.continuous hF hW hc hη (δ := δ) (by
    intro z sz s t hst
    filter_upwards [rows s t hst] with n hn
    intro u hu
    obtain ⟨K,cK,bK,e,be,eqn⟩ := hn u hu
    exact measured_force_test g cK e be bK eqn z sz)
  exact forced_of_limit g h hρ hF hW hc hl hv he mag spin budget

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
