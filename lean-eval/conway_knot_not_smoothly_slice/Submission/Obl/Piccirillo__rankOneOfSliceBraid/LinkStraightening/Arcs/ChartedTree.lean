-- The connector signs and the page implication were checked against o154/x0408 at
-- 61b884a in this LOT tree, in ShellRim.lean and SurfacePolygonalization.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ChartedLevels
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellPolarGaps
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ExposedRim
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegionAssembly
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegionIntersections
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Arcs.PolygonalTiles

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection

open Set Function Geometry LeanEval.KnotTheory Axis
open Axis.BallPlaneFrame Axis.TileExchange
open Submission.Obl.Piccirillo__collarTriangulatedRegion (AffineCharts)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

variable {h : R3 ≃ₜ R3} {S : MeasurableShell h} {n : ℕ} (C : ShellCuts S n)

theorem true_pair_rim {i j : Fin n} (ij : i < j) :
    C.cuts.pairRim i j = polarRim h (C.m.level i) (C.m.level j)
      (C.cuts.path i '' Icc 0 1) (C.cuts.path j '' Icc 0 1) := by
  have le := (C.increasing ij).le
  have neg := C.neg.connector (by norm_num) le (C.center i).1 (C.center j).2
  have pos := C.pos.connector (by norm_num) le (C.center i).1 (C.center j).2
  simp only [neg_one_mul] at neg
  simp only [one_mul] at pos
  have lo : 0 ≤ C.m.level i := by linarith [(C.window (C.center i)).1.1,S.bounds.2]
  unfold SurfaceCuts.pairRim polarRim
  simp only [C.point_pole,ShellCuts.sign,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul]
  rw [← neg,← pos]
  congr 1
  ext x
  constructor
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · refine ⟨-t, ?_, rfl⟩
      change |-t| ∈ Icc (C.m.level i) (C.m.level j)
      rwa [abs_neg, abs_of_nonneg (lo.trans ht.1)]
    · refine ⟨t, ?_, rfl⟩
      change |t| ∈ Icc (C.m.level i) (C.m.level j)
      rwa [abs_of_nonneg (lo.trans ht.1)]
  · rintro ⟨t,ht,rfl⟩
    change |t| ∈ Icc (C.m.level i) (C.m.level j) at ht
    by_cases p : 0 ≤ t
    · exact Or.inr ⟨t,by simpa only [abs_of_nonneg p] using ht,rfl⟩
    · exact Or.inl ⟨-t,by simpa only [abs_of_neg (lt_of_not_ge p)] using ht,by simp⟩

/-- The actual tree component picked by the tile count admits a rectangle
chart with a PL germ on its lower sampled path. -/
theorem charted_levels {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    (dim : ∀ s ∈ S.mesh.faces, s.card ≤ 3)
    (polar : ∀ y ∈ S.boundary.space, h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖) :
    Nonempty (ChartedLevelPair S) := by
  classical
  let n := 2*(Nat.card (SurfaceCuts.TwoPage S.mesh) + 3*Nat.card (CoarseTriangle S.mesh)) + 3
  obtain ⟨C⟩ := S.surface_cuts dim polar n
  obtain ⟨L⟩ := C.polar_gaps false
  obtain ⟨R⟩ := C.polar_gaps true
  obtain ⟨P⟩ := C.cuts.parallel_region S.finite C.hit_pages L R (by dsimp [n]; omega)
  have ij : P.low < P.high := by
    have eq := congrArg Fin.val P.next
    change P.low.val+1 = P.high.val at eq
    exact Fin.lt_def.mpr (by omega)
  have pages (a : C.cuts.Hit) : C.cuts.hitTime a ∈ Ioo 0 1 →
      Nat.card (C.cuts.hitEdge a).Page = 2 := (C.hit_pages a).mp
  have common : C.cuts.intersectsAlongSeams P.component :=
    fun u v hu hv ne x hx => P.common_seam S.finite pages u v ne hu hv x hx.1 hx.2
  have level (k : Fin n) : MapsTo (C.cuts.path k) (Icc 0 1) (C.m.K.space ∩ C.m.height ⁻¹' {C.m.level k}) :=
    fun t ht => ⟨C.m.space.symm ▸ C.inside k ht,C.level k t ht⟩
  exact SurfaceCuts.charted_pair_of_region S C.m C.cuts ij C.start C.finish level P.component P.tree common
    ((P.exposed_eq S.finite pages).trans (true_pair_rim C ij))

/-- Polygonalize an axis with both caps fixed, using the two paths of the
corner-free tree in the measured shell. -/
theorem polygonalizes_supported_axis : PolygonalizesAxis :=
  polygonalization_of_charted_levels (fun _ S dim polar _ => charted_levels S dim polar)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection
