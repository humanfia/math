-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleDonor.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleFrame
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TraceTransport

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Metric LeanEval.KnotTheory BallPlaneFrame
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Prescribe a polygonal trace on the extended left side of the reference
rectangle and transport one PL germ to both interior poles. -/
theorem rectangle_chart_of_donor (q P : R3 ≃ₜ R3) (cP : AffineCharts P)
    {l t r : ℝ} (lo : -5 ≤ l) (la : l < -1) (br : 1 < r) (hi : r ≤ 3)
    (mark : t ∈ Icc (-1:ℝ) 1)
    (rim : ∀ s ∈ Icc l r, P (axialPoint s) ∈ q '' modelRectangle)
    (donor : PLAt q (q.symm (P (axialPoint t)))) :
    ∃ Q : R3 ≃ₜ R3, Q '' modelRectangle = q '' modelRectangle ∧
      (∀ s ∈ Icc l r, Q (axialPoint s) = P (axialPoint s)) ∧
      ∀ s ∈ Icc (-1:ℝ) 1, PLAt Q (axialPoint s) := by
  open SquareClock in
  let f (u : ℝ) := SquareClock.axialCoord (l+(r-l)*u)
  let γ (u : ℝ) := l+(r-l)*u
  have hG : 0 < r-l := by linarith
  have bounds {u : ℝ} (hu : u ∈ unitInterval) : γ u ∈ Icc l r := by
    change l ≤ l+(r-l)*u ∧ l+(r-l)*u ≤ r
    constructor <;> nlinarith [mul_nonneg hG.le hu.1,mul_nonneg hG.le (sub_nonneg.mpr hu.2)]
  have pre (s : ℝ) (hs : s ∈ Icc l r) : ∃ u ∈ unitInterval, γ u = s := by
    refine ⟨(s-l)/(r-l),⟨div_nonneg (sub_nonneg.mpr hs.1) hG.le,(div_le_one hG).mpr (by linarith [hs.2])⟩,?_⟩
    change l+(r-l)*((s-l)/(r-l)) = s
    field_simp
    ring
  have it : t ∈ Icc l r := ⟨la.le.trans mark.1,mark.2.trans br.le⟩
  obtain ⟨u,iu,gu⟩ := pre t it
  have gu0 : γ 0 = l := by simp [γ]
  have gu1 : γ 1 = r := by simp [γ]
  have uOpen : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne iu.1 (fun h => (la.trans_le mark.1).ne
      (gu0.symm.trans (h ▸ gu))),lt_of_le_of_ne iu.2 (fun h => (mark.2.trans_lt br).ne
      (gu.symm.trans (h ▸ gu1)))⟩
  have sf (u : ℝ) : SquareClock.sheet SquareClock.rectangleFrame (f u) = axialPoint (γ u) := SquareClock.sheet_axial _
  have cf : Continuous f := by
    dsimp [f,SquareClock.axialCoord]
    fun_prop
  have fi : InjOn f unitInterval := by
    intro x _ y _ eq
    have val := congrFun eq 1
    change (l+(r-l)*x+1)/4 = (l+(r-l)*y+1)/4 at val
    exact mul_left_cancel₀ hG.ne' (by linarith : (r-l)*x = (r-l)*y)
  have reg : PLAt q (q.symm (P (SquareClock.sheet SquareClock.rectangleFrame (f u)))) := by
    rw [sf,gu]; exact donor
  obtain ⟨U,img,onU,germ⟩ := SquareClock.realize_rim_arc SquareClock.rectangleFrame q P cP
    f cf.continuousOn fi (fun s hs => SquareClock.axial_in_rim ⟨lo.trans (bounds hs).1,(bounds hs).2.trans hi⟩)
    (fun s hs => by rw [sf,SquareClock.rectangle_rim]; exact rim _ (bounds hs)) uOpen reg
  rw [SquareClock.rectangle_rim] at img
  rw [sf,gu] at germ
  have matchU (s : ℝ) (hs : s ∈ Icc l r) : U (axialPoint s) = P (axialPoint s) := by
    obtain ⟨v,hv,rfl⟩ := pre s hs
    simpa only [sf] using onU v hv
  obtain ⟨X,closed,clear,covers⟩ := SquareClock.rectangle_obstacle lo la br hi
  obtain ⟨Q,matchQ,regQ⟩ := transport_polygonal_interval_germ U P cP la br mark matchU germ closed clear
  refine ⟨Q,(matchQ.mono covers).image_eq.trans img,fun s hs => ?_,regQ⟩
  exact (matchQ (Or.inr (mem_image_of_mem _ hs))).trans (matchU s hs)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
