-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiamondExterior.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/DiamondExterior.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.PlacedExterior
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.AffineArcs
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SlabDiamond

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function LeanEval.KnotTheory
open Lib.BandedUnlink Lib.RibbonSurface
open Piccirillo__polygonalClosureOfBoundaryClass
open Piccirillo__inscribedPolygonRoundings (period period_pos)
open PolyhedralWindows PolygonalArcs
open SaddleGerm (slabDiamond slabDiamond_flat slabDiamond_line flatStrip)
open Lib.BraidSaddleMoves.SaddleBox (mk_ext)

noncomputable section

variable {d : ℕ} {B : Presentation d}

/-- Placement of a chosen band in the stationary saddle chart. Every other
resolved band arc stays straight. The exterior arcs on the physical rims have
finite affine subdivisions in their original oriented unit parameters. -/
structure DiamondPlacement (L : Listing B) (j : Fin B.bands) where
  motion : TopAmbientIsotopy
  band : ∀ p ∈ strip, motion.H 1 (B.spatial (B.band j p)) = flatStrip (reverseBandWindow B j) p
  gaps : ∀ q : Side B, Chain 0 1 (motion.H 1 ∘ B.spatial ∘ L.gapPath q)
  sides : ∀ T (q : Side B) t, t ∈ Icc (0:ℝ) 1 →
    motion.H 1 (B.spatial (bandPath B T q t)) =
      AffineMap.lineMap (motion.H 1 (B.spatial (bandPath B T q 0)))
        (motion.H 1 (B.spatial (bandPath B T q 1))) t

private def stripSide (B : Presentation d) (T : Finset (Fin B.bands)) (q : Side B) (t : ℝ) : Plane :=
  if q.1 ∈ T then (sideLevel (backward B q.1 q.2),orientedParam q.2 t)
  else (orientedParam (backward B q.1 q.2) t,sideLevel q.2)

private theorem stripSide_mem (T : Finset (Fin B.bands)) (q : Side B) {t : ℝ} (ht : t ∈ Icc 0 1) :
    stripSide B T q t ∈ strip := by
  unfold stripSide
  split_ifs
  · exact ⟨sideLevel_mem _,orientedParam_mem _ ht⟩
  · exact ⟨orientedParam_mem _ ht,sideLevel_mem _⟩

private theorem flat_side_line (r : Bool) (T : Finset (Fin B.bands)) (q : Side B) (t : ℝ) :
    flat q.1 r (stripSide B T q t) =
      AffineMap.lineMap (flat q.1 r (stripSide B T q 0)) (flat q.1 r (stripSide B T q 1)) t := by
  rw [AffineMap.lineMap_apply_module]
  rcases q with ⟨i,s⟩
  by_cases h : i ∈ T <;> cases r <;> cases s <;> cases b : reverseBandWindow B i <;>
    apply mk_ext <;> simp [flat,stripSide,orientedParam,backward,sideLevel,height,h,b,LeanEval.KnotTheory.BraidClosure.mkR3] <;> ring

theorem Listing.diamond_placement (L : Listing B) (j : Fin B.bands) : Nonempty (DiamondPlacement L j) := by
  let rev := reverseBandWindow B
  let D := slabDiamond (radius j) (page j) (rev j)
  obtain ⟨H,rect,edge⟩ := polygonal_exterior_map B rev D
    (fun p => p.map_line _ (slabDiamond_line _ _ _ 1)) (owner B) (finish B) L.nextTime
    L.finish_lt_nextTime (fun q => (L.nextTime_le_period q).trans_lt (by linarith [L.base_le_start q,start_lt_finish B q]))
    L.physical_gap L.gap_intervals_disjoint
  have strips (T : Finset (Fin B.bands)) (q : Side B) {t : ℝ} (ht : t ∈ Icc 0 1) :
      H.H 1 (B.spatial (bandPath B T q t)) = D.H 1 (flat q.1 (rev q.1) (stripSide B T q t)) := by
    have eq : bandPath B T q t = B.band q.1 (stripSide B T q t) := by
      by_cases h : q.1 ∈ T <;> simp [bandPath,sidePath,footPath,stripSide,h]
    rw [eq]
    exact rect _ _ (stripSide_mem T q ht)
  have gaps (q : Side B) : Nonempty (Chain 0 1 (H.H 1 ∘ B.spatial ∘ L.gapPath q)) := by
    let a := finish B q*period
    let b := L.nextTime q*period
    have ord : a < b := mul_lt_mul_of_pos_right (L.finish_lt_nextTime q) period_pos
    have ret := (edge q).retime a (b-a) (l := 0) (r := 1) (by
      intro t ht
      constructor
      · change a ≤ a+(b-a)*t
        linarith [mul_nonneg (sub_nonneg.mpr ord.le) ht.1]
      · change a+(b-a)*t ≤ b
        linarith [mul_nonneg (sub_nonneg.mpr ord.le) (sub_nonneg.mpr ht.2)])
    apply has_chain zero_lt_one
    · exact (H.continuous.uncurry_left 1).comp (B.smooth.continuous.comp
        ((rimParameter_continuous _).comp (by unfold Listing.gapTime; fun_prop)))
    · apply ret.congr_on
      intro t _
      change H.H 1 (B.spatial (rimParameter _ (L.gapTime q t))) =
        H.H 1 (B.spatial (rimParameter _ ((a+(b-a)*t)/period)))
      congr 3
      dsimp [a,b,Listing.gapTime]
      field_simp [period_pos.ne']

  refine ⟨⟨H,fun p hp => (rect j p hp).trans (slabDiamond_flat _ _ _ p),fun q => (gaps q).some,?_⟩⟩
  intro T q t ht
  rw [strips T q ht,strips T q (t := 0) (by simp),strips T q (t := 1) (by simp),flat_side_line (rev q.1) T q t]
  exact slabDiamond_line _ _ _ _ _ _ _

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
