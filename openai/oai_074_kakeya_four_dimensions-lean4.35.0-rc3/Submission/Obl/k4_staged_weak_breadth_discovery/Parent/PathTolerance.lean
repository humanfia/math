-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/PathTolerance.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.SourceBridge

set_option autoImplicit false

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.PathTolerance

open MeasureTheory
open ParentSource ParentSource.Native

/-- A path with a smaller actual slack exponent satisfies any larger
slack exponent with all its assignments and tests unchanged. -/
theorem mono {W : ℕ} {p : PathData W} {N L : ℝ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Ln} {E : Fin W → Set Ev} {B : Fin W → ℝ}
    {f : ℝ → ℝ} {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ} {δ₀ : ℝ}
    {Mp Dp : ℕ} {σ σ' : ℝ}
    (hp : p.Valid N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    (hN : 1 ≤ N) (hσ : σ ≤ σ') :
    p.Valid N L ω ν E B f κ₁ m s δ₀ Mp Dp σ' :=
  ⟨hp.1,hp.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hσ),hp.2.2⟩

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.PathTolerance
