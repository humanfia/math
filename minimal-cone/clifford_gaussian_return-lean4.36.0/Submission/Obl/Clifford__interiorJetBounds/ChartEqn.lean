import Submission.Obl.Clifford__interiorJetBounds.ChartEqn.Equation

/-!
# The graph equation on interior charts


The graph Hessian enters the residual through a positive sum of
tangential squares. Replacing the graph by its affine tangent gives
the lower order terms.
-/
open Submission.Lib.CliffordProfile Submission.Lib.CliffordInterior
  Submission.Lib.CliffordElliptic
open scoped ContDiff
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds
open ChartEqn

theorem interiorChartEquation : ∀ H : Profile, Admissible H → Solves 0 H →
    ∀ δ b : ℝ, 0 < b → ∀ C : Chart H δ b,
    ∃ Q : Eqn Y, Q.Regular C.U (b / 2) ∧
      ∀ (l t : ℝ) (y : Y), y ∈ C.U → ∀ f : Y → ℝ, ContDiffAt ℝ ∞ f y → |f y| < b →
        Submission.Lib.CliffordGauge.residual H l t (fun p => H p + C.R p * f (C.π p))
          (C.γ (y, -f y)) = Q.eval l y t (oneJet f y) (dd f y) := by
  intro H ha he δ b hb C
  exact ⟨chartEqn C,regular C ha he hb,evaluate C ha⟩

end Submission.Obl.Clifford__interiorJetBounds
