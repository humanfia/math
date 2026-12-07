-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TerminalSpine.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CoverDomination
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalNeighborhoods

/-! All double covers split already on the exact finite image of the
terminal lifted disk. The conclusion passes to each region retracting
onto that image relative to the marked side. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (homotopy_equiv_of_strong_retraction)

theorem sections_of_spine {Y : Type} [TopologicalSpace Y] {S Z : Set Y}
    (split : DoubleCoversSplit S) (sub : S ⊆ Z)
    (H : unitInterval × Z → Z) (cont : Continuous H) (start : ∀ z, H (0,z) = z)
    (last : ∀ z, (H (1,z)).val ∈ S) (fixed : ∀ t z, z.val ∈ S → H (t,z) = z) :
    DoubleCoversSplit Z := by
  obtain ⟨e,_⟩ := homotopy_equiv_of_strong_retraction sub H cont start last fixed
  exact doubleCoversSplit_of_domination split e.toFun e.invFun e.right_inv

theorem AffineLevelDisk.terminal_spine {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)
    (openO : IsOpen O) :
    ∃ L : LiftedDisk A.baseMap, Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (A.start openO) L ∧
      DoubleCoversSplit (range L.disk) := by
  obtain ⟨L,reach,regular⟩ := A.terminal_collared openO
  obtain ⟨N,_,split⟩ := regular univ isOpen_univ (subset_univ _)
  obtain ⟨e,_⟩ := homotopy_equiv_of_strong_retraction (N.contains.trans interior_subset)
    N.deform N.continuous_deform N.at_zero N.at_one N.fixed
  exact ⟨L,reach,doubleCoversSplit_of_domination split e.invFun e.toFun e.left_inv⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
