-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellRim.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.ShellPolarGaps
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.ChartedLevels
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.ExposedRim

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube

open Set Geometry LeanEval.KnotTheory
open scoped Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open BallPlaneFrame (modelRectangle)

namespace ShellCuts

variable {h : R3 ≃ₜ R3} {S : MeasurableShell h} {n : ℕ} (C : ShellCuts S n)

/-- The two old-edge segments bounding the selected component are exactly
the original axial polar intervals. -/
theorem pairRim_eq {i j : Fin n} (ij : i < j) :
    C.cuts.pairRim i j = polarRim h (C.m.level i) (C.m.level j)
      (C.cuts.path i '' Icc 0 1) (C.cuts.path j '' Icc 0 1) := by
  let a := C.m.level i
  let b := C.m.level j
  have apos : 0 < a := (sub_pos.mpr S.bounds.2).trans ((C.window (C.center i)).1.1)
  have ab : a ≤ b := (C.increasing ij).le
  have neg := C.neg.connector (by norm_num) ab (C.center i).1 (C.center j).2
  have pos := C.pos.connector (by norm_num) ab (C.center i).1 (C.center j).2
  simp only [neg_one_mul] at neg
  simp only [one_mul] at pos
  unfold SurfaceCuts.pairRim polarRim
  simp only [C.point_pole,sign,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul]
  rw [←neg,←pos]
  congr 1
  ext y
  constructor
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · refine ⟨-t,?_,rfl⟩
      change |-t| ∈ Icc a b
      simpa only [abs_neg,abs_of_nonneg (apos.le.trans ht.1)] using ht
    · refine ⟨t,?_,rfl⟩
      change |t| ∈ Icc a b
      simpa only [abs_of_nonneg (apos.le.trans ht.1)] using ht
  · rintro ⟨t,ht,rfl⟩
    by_cases h0 : 0 ≤ t
    · exact Or.inr ⟨t,abs_of_nonneg h0 ▸ ht,rfl⟩
    · exact Or.inl ⟨-t,abs_of_neg (lt_of_not_ge h0) ▸ ht,by simp⟩

/-- A spatial chart on the combinatorial pair, together with a single PL
point on its lower path, supplies all of the measured rectangular comparison. -/
theorem charted_pair {i j : Fin n} (ij : i < j) (q : R3 ≃ₜ R3)
    (rim : q '' modelRectangle = C.cuts.pairRim i j)
    (donor : ∃ y ∈ C.cuts.path i '' Icc 0 1, PLAt q (q.symm y)) :
    Nonempty (ChartedLevelPair S) := by
  have atLevel (k : Fin n) : MapsTo (C.cuts.path k) (Icc 0 1) (C.m.K.space ∩ C.m.height ⁻¹' {C.m.level k}) :=
    fun t ht => ⟨C.m.space.symm ▸ C.inside k ht,C.level k t ht⟩
  obtain ⟨F,form⟩ := C.cuts.polygonal i
  exact ⟨⟨n,C.m,i,j,ij,C.cuts.path i,C.cuts.path j,C.cuts.continuous i,C.cuts.injective i,
    ⟨F,fun t _ => form t⟩,C.start i,C.finish i,C.finish j,atLevel i,atLevel j,q,rim.trans (C.pairRim_eq ij),donor⟩⟩

end ShellCuts
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube
