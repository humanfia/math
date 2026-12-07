-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ChartedLevels.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MeasuredRim
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.DonorRim
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CoarseValence

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory BallPlaneFrame
open scoped Topology
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (thirds)

/-- Two measured crosscuts whose union with the two original polar connectors
has an ambient rectangle chart. One germ of that chart on the lower cut is PL. -/
structure ChartedLevelPair {h : R3 ≃ₜ R3} (S : MeasurableShell h) where
  n : ℕ
  levels : MeasuredLevels S.marks S.mesh.space (polarMark h S.width) (fun y => ‖h.symm y‖)
    S.radius S.vertexRadii (1-S.width) 1 n
  i : Fin n
  j : Fin n
  ordered : i < j
  f : ℝ → R3
  g : ℝ → R3
  continuous : Continuous f
  simple : InjOn f (Icc 0 1)
  polygon : TraceFormulasOn f (Icc 0 1)
  start : f 0 = h (axialPoint (-(levels.level i)))
  finish : f 1 = h (axialPoint (levels.level i))
  high : g 1 = h (axialPoint (levels.level j))
  lower_level : MapsTo f (Icc 0 1) (levels.K.space ∩ levels.height ⁻¹' {levels.level i})
  upper_level : MapsTo g (Icc 0 1) (levels.K.space ∩ levels.height ⁻¹' {levels.level j})
  q : R3 ≃ₜ R3
  rim : q '' modelRectangle = polarRim h (levels.level i) (levels.level j) (f '' Icc 0 1) (g '' Icc 0 1)
  donor : ∃ y ∈ f '' Icc 0 1, PLAt q (q.symm y)

theorem ChartedLevelPair.rectangular_comparison {h : R3 ≃ₜ R3} {S : MeasurableShell h}
    (C : ChartedLevelPair S)
    (tails : TraceFormulasOn (h ∘ axialPoint) {t | |t| ∈ Icc (1-S.width) 1})
    (regular : ∀ r ∈ Ioo (1-S.width) 1, PLAt h (axialPoint (-r)) ∧ PLAt h (axialPoint r)) :
    ∃ r ∈ Ioo (1-S.width) 1, Nonempty (MarkedRectangleAt h r) := by
  let m := C.levels
  have win (k : Fin C.n) : m.level k ∈ Ioo (1-S.width) 1 :=
    (m.window k (show m.level k ∈ Icc _ _ from ⟨by linarith [m.pos],by linarith [m.pos]⟩)).1
  obtain ⟨r,hr,sep,marked⟩ := S.radius_of_rim_pair m C.ordered C.f C.g C.continuous C.simple
    C.polygon C.start C.finish C.high C.lower_level C.upper_level tails
  have apart := S.lower_level_avoids_axis m C.i C.lower_level (win C.j).2.le
  obtain ⟨F,fs⟩ := tails
  have subset : TraceFormulasOn (h ∘ axialPoint) {t | |t| ∈ Icc (m.level C.i) (m.level C.j)} :=
    ⟨F,fun t ht => fs t ⟨(win C.i).1.le.trans ht.1,ht.2.trans (win C.j).2.le⟩⟩
  obtain ⟨Q,rim,left,right⟩ := chart_polarRim_from_one_germ h C.q
    ((sub_pos.mpr S.bounds.2).trans (win C.i).1) sep.1 sep.2 C.f C.continuous C.simple C.polygon
    C.start C.finish apart subset C.rim C.donor (regular r hr).1 (regular r hr).2
  exact ⟨r,hr,marked Q (rim.trans C.rim) left right⟩

/-- The two PL pole germs give a single collar with finite axial formulas and
ambient PL germs at every possible pair of dividing marks. -/
theorem polar_collar_formulas (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) :
    ∃ δ > 0, ∀ w ≤ δ, 0 < w →
      TraceFormulasOn (h ∘ axialPoint) {t | |t| ∈ Icc (1-w) 1} ∧
        ∀ r ∈ Ioo (1-w) 1, PLAt h (axialPoint (-r)) ∧ PLAt h (axialPoint r) := by
  classical
  obtain ⟨d,A,B,hd,form⟩ := straight_polar_segments h neg pos
  obtain ⟨e,he,reg⟩ := shell_inverse_PL_on_axis h neg pos
  refine ⟨min d e,lt_min hd.1 he.1,fun w bound _ => ⟨?_,?_⟩⟩
  · let L := A.comp (-AffineMap.id ℝ ℝ)
    refine ⟨{L,B},fun t ht => ?_⟩
    have hit : |t| ∈ Icc (1-d) 1 :=
      ⟨(sub_le_sub_left (bound.trans (min_le_left ..)) _).trans ht.1,ht.2⟩
    rcases le_or_gt 0 t with hp | hn
    · exact ⟨B,by simp,(abs_of_nonneg hp ▸ form |t| hit).2⟩
    · refine ⟨L,by simp,?_⟩
      have eq := (form |t| hit).1
      simp only [abs_of_neg hn,neg_neg] at eq
      exact eq
  · intro r hr
    have we := bound.trans (min_le_right d e)
    have hp : 0 < r := (sub_pos.mpr (we.trans_lt he.2)).trans hr.1
    have both (t : ℝ) (ht : |t| = r) : PLAt h (axialPoint t) := by
      have shell : axialPoint t ∈ radialShell e := by
        change ‖axialPoint t‖ ∈ Icc (1-e) (1+e)
        rw [axial_norm,ht]
        exact ⟨by linarith [hr.1],by linarith [hr.2,he.1]⟩
      simpa only [Homeomorph.symm_symm,h.symm_apply_apply] using inverse_PLAt
        (reg _ shell ((axisNormal_zero_iff _).mpr (mem_range_self _)))
    exact ⟨both _ (by rw [abs_neg,abs_of_pos hp]),both _ (abs_of_pos hp)⟩

/-- A charted pair on the clipped finite surface implies the complete
supported polygonalization. Clipping may be done after the collar is fixed. -/
theorem polygonalization_of_charted_levels
    (construct : ∀ (h : R3 ≃ₜ R3) (S : MeasurableShell h),
      (∀ s ∈ S.mesh.faces, s.card ≤ 3) →
      (∀ y ∈ S.boundary.space, h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖) →
      (∀ p q : R3, p ≠ q → ({p,q} : Finset R3) ∈ S.mesh.faces → (thirds S.mesh p q).ncard ≤ 2) →
      Nonempty (ChartedLevelPair S)) : PolygonalizesAxis := by
  apply polygonalization_of_collar_rectangles
  intro h neg pos η hη
  obtain ⟨δ,hδ,localForm⟩ := polar_collar_formulas h neg pos
  obtain ⟨original⟩ := exists_measurable_shell h neg pos
  obtain ⟨S,small,size,polar,valence⟩ := original.restrict_with_polar_valence
    (lt_min hδ (sub_pos.mpr hη.2))
  obtain ⟨C⟩ := construct h S size polar valence
  obtain ⟨tails,reg⟩ := localForm _ (small.trans (min_le_left ..)) S.bounds.1
  obtain ⟨r,hr,chart⟩ := C.rectangular_comparison tails reg
  have near := small.trans (min_le_right δ (1-η))
  exact ⟨r,⟨by linarith [hr.1],hr.2⟩,chart⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
