-- Adapted from this LOT tree, o064/x0160 at 021555a, FixedBorelChart.lean.
-- Adapted from this LOT tree, o060/x0158 at 4d37e99, FixedBorelChart.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedMorseCoordinates
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.LocalPairChart

/-! # Local Borel groups of the Hessian at a regular fixed field -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedBorelChart

open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open scoped ContDiff

variable {b c : ℕ}

/-- The given action and its Hessian at zero have identical positive-degree
local Borel vanishing and rank bounds, for any presentations of the state space. -/
theorem fixed_to_quadratic {N : ℕ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (B : Presentation b c N Y) (C : Presentation b c N Y') (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (u : Fin b → ℝ)
    (crit : critical f (u,0)) (reg : regularOrbit f (u,0)) (n : ℕ) :
    let g := fun v => Hess f (u,0) v v
    (B.localExact f (u,0) (n+1) ↔ C.localExact g 0 (n+1)) ∧
      (B.localRankAtMostOne f (u,0) (n+1) ↔ C.localRankAtMostOne g 0 (n+1)) := by
  obtain ⟨ginv,S,O,so,ho,ds,os,h,chart,eqv,center,level⟩ := fixed_coordinates f hf inv u crit reg
  let xi : S := ⟨(u,0),h⟩
  have loc := LocalPairChart.critical_groups B C so ho ds os chart eqv f (fun v => Hess f (u,0) v v)
    inv ginv xi level n
  change (chart xi).val = 0 at center
  rw [center] at loc
  exact loc

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedBorelChart
