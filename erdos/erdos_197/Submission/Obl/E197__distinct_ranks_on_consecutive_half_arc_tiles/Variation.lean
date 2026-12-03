import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.DenseVisits
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.TileRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.RankDisintegration

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open Submission.Obl.E197__half_arc_at_two_varying_ranks

/-- Constancy on a typical line implies constancy on the whole ordinary
fibre, even when the proposed value depends on the line and layer. -/
theorem ae_chart_rank_const {m : Model} {s : Phase} (μ : Measure ℝ) [SFinite μ]
    {K : AddSubgroup Phase} (hK : IsClosed (K : Set Phase))
    [CompactSpace K] [SecondCountableTopology K]
    (H : Measure K) [H.IsAddHaarMeasure] [IsProbabilityMeasure H]
    (a : Phase) (chart : MeasurePreserving (fun k : K ↦ a + (k : Phase)) H (fibreLaw m s))
    {u : ℝ →+ Phase} (v : ℝ →+ K) (hv : Continuous v) (hd : DenseRange v)
    (hvu : ∀ t, (v t : Phase) = u t) (c : Bool) :
    ∀ᵐ z ∂μ.prod (fibreLaw m s), ∀ r : ℝ,
      (∀ᵐ t ∂(volume : Measure ℝ), 0 < weight m.law m.haar c (lineSite u z t) →
        phaseRank m c (lineSite u z t) = r) →
      ∀ᵐ p ∂fibreLaw m s, 0 < weight m.law m.haar c (z.1,p) → phaseRank m c (z.1,p) = r := by
  let φ (k : K) := a + (k : Phase)
  let Φ := Prod.map (id : ℝ → ℝ) φ
  have he : MeasurableEmbedding φ :=
    (MeasurableEquiv.addLeft a).measurableEmbedding.comp
      (MeasurableEmbedding.subtype_coe hK.measurableSet)
  have he' : MeasurableEmbedding Φ := MeasurableEmbedding.id.prodMap he
  have HΦ := (MeasurePreserving.id μ).prod chart
  let S := {y : ℝ × K | 0 < weight m.law m.haar c (Φ y)}
  let R := phaseRank m c ∘ Φ
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_phaseWeight m c).comp he'.measurable)
  have hR : Measurable R := (measurable_phaseRank m c).comp he'.measurable
  rw [← HΦ.map_eq, he'.ae_map_iff]
  filter_upwards [ae_rank_const_on_fibre_of_line μ H v hv hd hS hR] with y hy r h
  rw [← chart.map_eq, he.ae_map_iff]
  apply hy r
  have eqsite (t : ℝ) : Φ (y.1,y.2+v t) = lineSite u (Φ y) t := by
    change (y.1,a + ((y.2+v t : K) : Phase)) = (y.1, (a + (y.2 : Phase)) + u t)
    rw [AddSubgroup.coe_add, hvu, add_assoc]
  filter_upwards [h] with t ht
  change 0 < weight m.law m.haar c (Φ _) → phaseRank m c (Φ _) = _
  rwa [eqsite]

end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
