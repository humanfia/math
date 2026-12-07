-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalTrim.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalTrim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TrimRetraction
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MarkedFrontier

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The terminal condition for neighborhoods of a lifted disk gives the
splitting property directly on its image. -/
theorem split_of_terminal_image {Y : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocalHomeomorph q) {S U : Set Y} (sheets : HasSheetPresentation q S)
    (op : IsOpen U) (sub : S ⊆ U)
    (term : ∀ O : Set Y, IsOpen O → S ⊆ O → O ⊆ U →
      (∃ e : ContinuousMap.HomotopyEquiv S O, ∀ s, (e s).val = s.val) → DoubleCoverSections O) :
    DoubleCoverSections S := by
  obtain ⟨n,P,rfl⟩ := sheets
  obtain ⟨N,_⟩ := lifted_polyhedron_neighborhood hq P op sub
  have split := term _ isOpen_interior N.contains (interior_subset.trans N.within) N.interiorEquiv
  obtain ⟨e,_⟩ := N.interiorEquiv
  exact double_covers_of_equiv e.symm split

/-- Run the covering tower with its complete protected annulus, then trim
the clean annulus only at the terminal stage. Every regular neighborhood
of the trimmed image inherits the terminal covering property. -/
theorem terminal_neighborhood_of_trimmed_image {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {q : Y → R3} (hq : IsLocalHomeomorph q) (f : C(X,Y))
    (sheets : HasSheetPresentation q (range f)) {U : Set Y} (op : IsOpen U) (sub : range f ⊆ U)
    (term : ∀ O : Set Y, IsOpen O → range f ⊆ O → O ⊆ U →
      (∃ e : ContinuousMap.HomotopyEquiv (range f) O, ∀ s, (e s).val = s.val) → DoubleCoverSections O)
    {D : Set X} (r : C(X,D)) (fix : ∀ d : D, r d.val = d)
    (clean : ∀ x ∉ D, ∀ y, f x = f y → x = y)
    {V : Set Y} (N : CollaredNeighborhood (f '' D) V) : DoubleCoverSections N.carrier := by
  have all := split_of_terminal_image hq sheets op sub term
  have trim := split_trimmed_image f all r fix clean
  obtain ⟨e,_⟩ := homotopy_equiv_of_strong_retraction (N.contains.trans interior_subset)
    N.deform N.continuous_deform N.at_zero N.at_one N.fixed
  exact double_covers_of_equiv e trim

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
