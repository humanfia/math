-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleGerms.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleDonor
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TwoPoleRepair

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Metric LeanEval.KnotTheory BallPlaneFrame
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

/-- Upgrade the two axial germs of a chart of the model rectangle to the
prescribed ambient germs, preserving the parametrization of the perimeter. -/
theorem rectangle_germs_of_axis_agreement (q h : R3 ≃ₜ R3)
    (qneg : PLAt q (axialPoint (-1))) (qpos : PLAt q (axialPoint 1))
    (hneg : PLAt h (axialPoint (-1))) (hpos : PLAt h (axialPoint 1))
    (neg : ∀ᶠ s in 𝓝 (-1:ℝ), q (axialPoint s) = h (axialPoint s))
    (pos : ∀ᶠ s in 𝓝 (1:ℝ), q (axialPoint s) = h (axialPoint s)) :
    ∃ Q : R3 ≃ₜ R3, EqOn Q q modelRectangle ∧ ⇑Q =ᶠ[𝓝 (axialPoint (-1))] h ∧
      ⇑Q =ᶠ[𝓝 (axialPoint 1)] h := by
  let g := h.trans q.symm
  have localGerm (t : ℝ) (eq : ∀ᶠ s in 𝓝 t, q (axialPoint s) = h (axialPoint s))
      (rh : PLAt h (axialPoint t)) (rq : PLAt q (axialPoint t)) :
      PLAt g (axialPoint t) ∧ ∀ᶠ s in 𝓝 t, g (axialPoint s) = axialPoint s := by
    have matchAt : q (axialPoint t) = h (axialPoint t) := mem_of_mem_nhds eq
    have inv : HasAffineFormulasAt q.symm (h (axialPoint t)) := matchAt ▸ inverse_PLAt rq
    exact ⟨inv.comp rh h.continuous.continuousAt,eq.mono fun s hs => q.symm_apply_eq.mpr hs.symm⟩
  obtain ⟨gn,fn⟩ := localGerm _ neg hneg qneg
  obtain ⟨gp,fp⟩ := localGerm _ pos hpos qpos
  obtain ⟨J,cJ,lJ,dJ⟩ := SquareClock.rectangle_mirror
  obtain ⟨X,cX,clear,cover⟩ := SquareClock.rectangle_obstacle (l := -2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have near (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∃ r > 0, modelRectangle ∩ ball (axialPoint t) r ⊆ range axialPoint := by
    have off := Set.disjoint_left.mp clear (mem_image_of_mem _ ht)
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (cX.isOpen_compl.mem_nhds off)
    refine ⟨r,hr,fun x hx => ?_⟩
    obtain ⟨v,_,eq⟩ := (cover hx.1).resolve_left (sub hx.2)
    exact ⟨v,eq⟩
  obtain ⟨r,hr,ar⟩ := near (-1) (by norm_num)
  obtain ⟨s,hs,bs⟩ := near 1 (by norm_num)
  obtain ⟨v,cv,vn,vp⟩ := repair_two_axis_germs g J cJ lJ dJ (by norm_num : (-1:ℝ) ≠ 1)
    (lt_min hr hs) gn gp fn fp
    (fun x hx => ar ⟨hx.1,ball_subset_ball (min_le_left r s) hx.2⟩)
    (fun x hx => bs ⟨hx.1,ball_subset_ball (min_le_right r s) hx.2⟩)
  have upgrade (x : R3) (matchG : ⇑v =ᶠ[𝓝 x] g) : ⇑(v.trans q) =ᶠ[𝓝 x] h :=
    matchG.mono fun y hy => (congrArg q hy).trans (q.apply_symm_apply _)
  exact ⟨v.trans q,fun x hx => congrArg q (cv hx),upgrade _ vn,upgrade _ vp⟩

/-- A setwise chart with one known PL germ yields the fully marked and
parametrized rectangle chart. Its incoming extended polygonal subarc is
specified by a global PL model, for example a straightened free arc. -/
theorem marked_rectangle_chart_of_donor (q P h : R3 ≃ₜ R3) (cP : AffineCharts P)
    {l t r : ℝ} (lo : -5 ≤ l) (la : l < -1) (br : 1 < r) (hi : r ≤ 3)
    (mark : t ∈ Icc (-1:ℝ) 1)
    (rim : ∀ s ∈ Icc l r, P (axialPoint s) ∈ q '' modelRectangle)
    (donor : PLAt q (q.symm (P (axialPoint t))))
    (hneg : PLAt h (axialPoint (-1))) (hpos : PLAt h (axialPoint 1))
    (neg : ∀ᶠ s in 𝓝 (-1:ℝ), P (axialPoint s) = h (axialPoint s))
    (pos : ∀ᶠ s in 𝓝 (1:ℝ), P (axialPoint s) = h (axialPoint s)) :
    ∃ Q : R3 ≃ₜ R3, Q '' modelRectangle = q '' modelRectangle ∧
      (∀ u ∈ Icc l r, Q (axialPoint u) = P (axialPoint u)) ∧
      ⇑Q =ᶠ[𝓝 (axialPoint (-1))] h ∧ ⇑Q =ᶠ[𝓝 (axialPoint 1)] h := by
  obtain ⟨U,im,act,pl⟩ := rectangle_chart_of_donor q P cP lo la br hi mark rim donor
  have clock (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : ∀ᶠ u in 𝓝 s, U (axialPoint u) = P (axialPoint u) :=
    mem_of_superset (Icc_mem_nhds (la.trans_le hs.1) (hs.2.trans_lt br)) (fun u hu => act u hu)
  obtain ⟨Q,eq,qn,qp⟩ := rectangle_germs_of_axis_agreement U h (pl (-1) (by norm_num)) (pl 1 (by norm_num))
    hneg hpos (by filter_upwards [clock (-1) (by norm_num),neg] with u hu hn using hu.trans hn)
      (by filter_upwards [clock 1 (by norm_num),pos] with u hu hp using hu.trans hp)
  refine ⟨Q,eq.image_eq.trans im,fun u hu => ?_,qn,qp⟩
  have mem : axialPoint u ∈ modelRectangle := by
    rw [← SquareClock.rectangle_rim,← SquareClock.sheet_axial]
    exact mem_image_of_mem _ (SquareClock.axial_in_rim ⟨lo.trans hu.1,hu.2.trans hi⟩)
  exact (eq mem).trans (act u hu)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
