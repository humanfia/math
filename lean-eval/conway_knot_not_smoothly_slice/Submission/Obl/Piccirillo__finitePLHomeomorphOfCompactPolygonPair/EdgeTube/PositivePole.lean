-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PositivePole.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.AffinePoleMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.AxisFrames

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

theorem affine_germ_fixes_endpoints (a b : R3) (k : R3 ≃ₜ R3) (A : R3 ≃ᵃ[ℝ] R3)
    (fixed : EqOn k id (segment ℝ a b)) (near : ⇑k =ᶠ[𝓝 a] A) : A a = a ∧ A b = b := by
  have Aa : A a = a := near.eq_of_nhds.symm.trans (fixed (left_mem_segment ..))
  let f := AffineMap.lineMap (k := ℝ) a b
  have tend : Tendsto f (𝓝 0) (𝓝 a) := by
    simpa only [f,AffineMap.lineMap_apply_zero] using f.continuous_of_finiteDimensional.tendsto 0
  have little : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds zero_lt_one
  obtain ⟨t,ht,lt,eq⟩ := (little.and (near.comp_tendsto tend)).exists_gt
  have same : A (f t) = f t := eq.symm.trans (fixed (lineMap_mem_segment ℝ a b ⟨ht.le,lt.le⟩))
  change A.toAffineMap (AffineMap.lineMap a b t) = AffineMap.lineMap a b t at same
  rw [AffineMap.apply_lineMap] at same
  change AffineMap.lineMap (A a) (A b) t = AffineMap.lineMap a b t at same
  simp only [Aa,AffineMap.lineMap_apply_module',add_left_inj] at same
  exact ⟨Aa,sub_left_inj.mp (smul_right_injective R3 ht.ne' same)⟩

/-- Realize a positive affine map fixing the two endpoints by an ambient PL
map fixing the segment, with the prescribed affine germ only at the first pole. -/
theorem positive_pole_extension (a b : R3) (ne : a ≠ b) (A : R3 ≃ᵃ[ℝ] R3)
    (Aa : A a = a) (Ab : A b = b) (positive : 0 < A.linear.toLinearMap.det) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ EqOn G id (segment ℝ a b) ∧
      ⇑G =ᶠ[𝓝 a] A ∧ ⇑G =ᶠ[𝓝 b] id := by
  have linear (x : R3) : A.linear (x-a)+a = A x := by
    have eq := A.map_vadd a (x-a)
    simpa only [vadd_eq_add,sub_add_cancel,Aa] using eq.symm
  have fixed : A.linear (b-a) = b-a := eq_sub_iff_add_eq.mpr ((linear b).trans Ab)
  obtain ⟨C,cc,start,stop,axis⟩ := fixed_vector_frame_path (b-a) (sub_ne_zero.mpr ne.symm) A.linear fixed positive
  let E := AffineEquiv.constVAdd ℝ R3 a
  let L (t : unitInterval) := (E.symm.trans (C t).toAffineEquiv).trans E
  have act (t : unitInterval) (x : R3) : L t x = C t (x-a)+a := by
    change a+C t (-a+x) = _
    rw [add_comm (-a) x,← sub_eq_add_neg,add_comm]
  have continuous : Continuous (fun p : unitInterval × R3 => L p.1 p.2) := by
    simp only [act]
    exact (cc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const
  obtain ⟨G,cG,fix,near,last⟩ := affine_motion_at_pole a b ne L continuous
    (fun x => by rw [act,start,sub_add_cancel]) (fun t => by
      rw [segment_eq_image_lineMap]
      rintro _ ⟨u,_,rfl⟩
      simp only [id_eq,act,AffineMap.lineMap_apply_module',add_sub_cancel_right,map_smul,axis])
  exact ⟨G,cG,fix,near.mono fun x hx => hx.trans (by rw [act,stop,linear]),last⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
