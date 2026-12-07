-- Adapted from this LOT tree, o070/x0183 at fb27250, ForcedLimit.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, ForcedLimit.lean.
-- Adapted from this LOT tree, o060/x0156 at 36a9027, ForcedLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PowerLimit
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WeakTrialEnergy

/-! # The finite collar budgets survive strong local physical convergence -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

open Submission.Lib.CoulombTrialData

/-- A sequence of finite actions may have different additive normalizations and a
vanishing relative kinetic error. Its limiting physical field has one entire
forced crossing at the limiting levels. -/
theorem forced_of_limit (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW)))
    {l' v' ε : ℕ → ℝ} {l v δ : ℝ}
    (hl : Tendsto l' atTop (𝓝 l)) (hv : Tendsto v' atTop (𝓝 v)) (he : Tendsto ε atTop (𝓝 0))
    (mag : ∀ t x j, |(Extended.residual g h ρ W (t,x)).1 j| ≤ δ)
    (spin : ∀ t x, (Extended.residual g h ρ W (t,x)).2.1 = 0)
    (budget : ∀ s ≤ 0, ∀ t ≥ 1, ∀ᶠ n in atTop,
      (∫ u in s..t, ‖KineticTests.path g (KineticTests.smooth_velocity g (hF n)) u‖^2) ≤
        (1+ε n) * ((∫ u in s..t, contactPower g ρ (fun z => (F n z).1) u) - (v' n-l' n))) :
    ForcedCrossing g h ρ δ l v := by
  apply forced_of_gauged_budget g h hρ hW δ l v mag spin
  intro s hs t ht
  have w := power_limit g hρ hF hW hc s t
  have e : Tendsto (fun n => 1+ε n) atTop (𝓝 1) := by simpa using (he.const_add 1)
  have lim := e.mul (w.sub (hv.sub hl))
  simp only [one_mul] at lim
  have cap := PhaseTests.energy_limit g hF hW hc s t (by linarith) lim (budget s hs t ht)
  exact add_le_of_le_sub_left cap

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
