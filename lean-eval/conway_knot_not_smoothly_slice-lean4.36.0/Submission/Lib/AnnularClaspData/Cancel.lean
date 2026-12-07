-- Adapted from: here:o103
import Submission.Lib.AnnularClaspData.Disks
import Submission.Lib.KirbyMovieChecks.PolygonChecks

namespace Submission.Lib.AnnularClaspData.Hopf

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks

private def a : Point := ![0,0,100000000]
private def b : Point := ![0,0,-100000000]
private def c : Point := ![100000000,0,0]

private def cutParam (e : Edge) : ℚ := -e.1 1 / (e.2 1 - e.1 1)
private def hit (e : Edge) : Point := (1-cutParam e) • e.1 + cutParam e • e.2

private def weights (e : Edge) : Fin 3 → ℚ :=
  let s := (hit e) 0 / 100000000
  let t := (hit e) 2 / 100000000
  ![(1-s+t)/2,(1-s-t)/2,s]

@[mk_iff] structure CancellationTest (k p : Loop) (i : Fin (edges k).length) : Prop where
  transverse : (edges k)[i].1 1 * (edges k)[i].2 1 < 0
  insideEdge : cutParam (edges k)[i] ∈ Icc (0:ℚ) 1
  insideFace : ∀ j, 0 ≤ weights (edges k)[i] j
  sumWeights : ∑ j, weights (edges k)[i] j = 1
  spatial : ∑ j, weights (edges k)[i] j • ![a,b,c] j = hit (edges k)[i]
  otherEdges : ∀ j : Fin (edges k).length, j ≠ i →
    (Cell.triangle a b c).separated (Cell.edge (edges k)[j]) = true
  survivorMisses : diskMisses a b c p = true

scoped instance (k p : Loop) (i : Fin (edges k).length) : Decidable (CancellationTest k p i) :=
  decidable_of_iff' _ (cancellationTest_iff k p i)

theorem CancellationTest.sound {k p : Loop} {i : Fin (edges k).length}
    (h : CancellationTest k p i) : Cancels red k p := by
  refine ⟨a,b,c,AffineMap.proj 1,i,triangle_independent 0 2 (by decide +kernel),
    rfl,rfl,rfl,rfl,h.transverse,⟨hit (edges k)[i],?_,?_⟩,?_,disk_disjoint h.survivorMisses⟩
  · rw [←Cell.triangle_points]
    exact ⟨_,h.insideFace,h.sumWeights,h.spatial⟩
  · rw [segment_eq_image]
    exact ⟨_,h.insideEdge,rfl⟩
  · intro j hj
    simpa only [Cell.triangle_points, Cell.edge_points] using Cell.disjoint_of_separated (h.otherEdges j hj)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem cancel_conway_side :
    Cancels red onConwaySide.fixed (onConwaySide.survivor 9) :=
  CancellationTest.sound (i := ⟨onConwaySide.fixedHit,by decide +kernel⟩) (by decide +kernel)

theorem cancel_twisted_side :
    Cancels red onTwistedSide.fixed (onTwistedSide.survivor 9) :=
  CancellationTest.sound (i := ⟨onTwistedSide.fixedHit,by decide +kernel⟩) (by decide +kernel)

end Submission.Lib.AnnularClaspData.Hopf
