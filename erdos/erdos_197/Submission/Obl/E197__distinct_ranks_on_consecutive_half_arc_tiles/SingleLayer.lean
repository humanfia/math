import Submission.Lib.AngularTileGeometry
import Submission.Lib.LayerTileRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.IntervalRank

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerTileRanks
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Lib.AngularTileGeometry

noncomputable section

/-- A supported rank on a pure alternating line has different ranks on consecutive
tiles. The interval-constancy theorem applies to the whole interior of each tile. -/
theorem labels_on_supported_tiles (o w : ℝ) (hw : 0 < w) (rank : ℝ → ℝ)
    (hR : Measurable rank) (support : Set ℝ)
    (hgeom : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ support ↔ t ∈ ⋃ k, tile o w k)
    (hvar : ¬ ∃ v, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ support → rank t = v)
    (hrule : ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ support → z.2 ∈ support → 2*z.2-z.1 ∈ support →
        IsExtremalOrConstant (rank z.1) (rank z.2) (rank (2*z.2-z.1))) :
    ∃ L : ℤ → ℝ, (∀ k, L k ≠ L (k+1)) ∧
      ∀ k, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tile o w k → t ∈ support ∧ rank t = L k := by
  let U := ⋃ k, tile o w k
  have hQ : QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ 2*z.2-z.1)
      ((volume : Measure ℝ).prod volume) volume := QuasiMeasurePreserving.prod_of_left
    (by fun_prop) (Eventually.of_forall (fun y ↦ (volume.measurePreserving_sub_left (2*y)).quasiMeasurePreserving))
  have htileRule : ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ U → z.2 ∈ U → 2*z.2-z.1 ∈ U →
        IsExtremalOrConstant (rank z.1) (rank z.2) (rank (2*z.2-z.1)) := by
    filter_upwards [hrule,Measure.quasiMeasurePreserving_fst.ae hgeom,
      Measure.quasiMeasurePreserving_snd.ae hgeom,hQ.ae hgeom] with z hz h₁ h₂ h₃ hx hy hd
    exact hz (h₁.mpr hx) (h₂.mpr hy) (h₃.mpr hd)
  have hconst (k : ℤ) : ∃ v, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tile o w k → rank t = v := by
    obtain ⟨v,hv⟩ := ae_eq_const_of_ae_reflection_rank (lt_add_of_pos_right (tileStart o w k) hw)
      hR (htileRule.mono (fun _ h hx hy hd ↦ h (mem_iUnion.mpr ⟨k,hx⟩) (mem_iUnion.mpr ⟨k,hy⟩)
        (mem_iUnion.mpr ⟨k,hd⟩)))
    exact ⟨v, (ae_restrict_iff' measurableSet_Ioo).mp hv⟩
  obtain ⟨L,hne,heq⟩ := distinct_labels_of_tile_constancy hw rank hconst (fun ⟨v,hv⟩ ↦
    hvar ⟨v,(hgeom.and hv).mono fun _ h ht ↦ h.2 (h.1.mp ht)⟩) (by
      filter_upwards [htileRule] with z hz hx hy hd he
      rcases hz hx hy hd with h | h | h
      · exact (he.trans h.2).symm
      · exact (h.1.ne he.symm).elim
      · exact (h.1.ne he).elim)
  exact ⟨L,hne,fun k ↦ (hgeom.and (heq k)).mono fun _ h ht ↦
    ⟨h.1.mpr (mem_iUnion.mpr ⟨k,ht⟩), h.2 ht⟩⟩

end
end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
