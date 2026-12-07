import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.TerminalPlanar
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ResolveTower

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.PolyhedralPairs Lib.PolyhedralRegions

/-- Resolve the compact curves of an embedded disk projected through a
single double covering. Only the given finite affine and transverse disks
of the tetrahedral tower enter this assertion. -/
abbrev ResolvesPlacedDisks := ∀ {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
  (H : MeridianFrame D B) (hd : IsCompact D) (L : LiftedDisk (A.flatDisk.restrict D))
  (S : DoubleCoverStep L) {W : Set L.ambient}, IsOpen W → ∀ P : PlacedSpan S W, P.HasResolution H

/-- The terminal sphere construction, marked planar parametrization, generic
placement, tower induction and proper wall positioning reduce the meridian
theorem to localized resolution of the already transverse double curves. -/
theorem closed_meridians_of_resolution (resolve : ResolvesPlacedDisks) : Meridian.ClosedMeridianDisks := by
  intro t D h ind mid reg U op inU
  obtain ⟨A,top⟩ := tetrahedral_terminal_span t ind D h mid reg op inU
  obtain ⟨H⟩ := tetrahedral_meridian_frame t ind D mid
  let s : Finset R3 := {midpoint ℝ (t 0) (t 1),t 2,t 3}
  have domain : D = convexHull ℝ (s : Set R3) := by simpa [s] using mid
  have cuts : HasCutPlanes D := domain.symm ▸ cuts_convexHull s
  have hd : IsCompact D := domain.symm ▸ s.finite_toSet.isCompact_convexHull ℝ
  apply physical_span A
  apply downward_induction A _ top
  intro L S upper W opened inW
  obtain ⟨Q⟩ := protected_upper_disk hd S upper opened inW
  obtain ⟨P⟩ := protected_placement Q H hd cuts
  exact P.spans_of_resolution H hd (resolve A H hd L S opened P)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
