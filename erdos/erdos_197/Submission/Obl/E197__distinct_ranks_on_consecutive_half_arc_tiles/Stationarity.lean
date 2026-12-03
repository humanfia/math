import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.FibreFlow
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.TileRanks

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.LayerTileRanks
open Submission.Lib.AngularTileGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks

noncomputable section

/-- Disintegrate the supported Dirac rank and the angular reflection rule
together, so that both hold on the same typical ordinary fibre. -/
theorem ae_ranked_and_reflection {m : Model} {e : Bool → ℕ → ℕ} (ha : AvoidingPartition e)
    (hm : m.Full e) (u : ℝ →+ Phase) (hu : Continuous u) (hG : ∀ t, u t ∈ m.group) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ z ∂(expMeasure 1).prod (fibreLaw m s),
      rankedSite m z ∧ ∀ c, reflectionOnLine m u z c := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  have hsum := ae_phaseWeight_false_add_phaseWeight_true_eq_one
    (model := m) hm.1.2.2.2.2.2.2.2.2.2.2.1
  have hdirac (c : Bool) := (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull ha.2 hm c).1
  have hrefl (c : Bool) : ∀ᵐ z ∂(expMeasure 1).prod m.haar, reflectionOnLine m u z c :=
    ae_isExtremalOrConstant_on_flow_of_isFull ha.2 hm c u hu hG
  apply ae_fibre_prod hm
  filter_upwards [hsum, ae_all_iff.mpr hdirac, ae_all_iff.mpr hrefl] with z hs hd hr
  exact ⟨⟨hs,fun c hp ↦ ⟨hp,hd c hp⟩⟩,hr⟩

/-- Apply the line argument at typical origins. Stationarity tests the ranks
and all admissible cuts both at the origin and for almost every flow time. -/
theorem ae_tiles_of_line_variation {m : Model} {s : Phase} {μ : Measure ℝ} [SFinite μ]
    (u : ℝ →+ Phase) (hu : Continuous u)
    (hpres : ∀ t, MeasurePreserving (fun p : Phase ↦ p+u t) (fibreLaw m s) (fibreLaw m s))
    (hsite : ∀ᵐ z ∂μ.prod (fibreLaw m s), rankedSite m z ∧ ∀ c, reflectionOnLine m u z c)
    (hvar : ∀ᵐ z ∂μ.prod (fibreLaw m s), BothVary m s z.1 → ∀ c,
      ¬ ∃ r, ∀ᵐ t ∂(volume : Measure ℝ), 0 < weight m.law m.haar c (lineSite u z t) →
        phaseRank m c (lineSite u z t) = r) :
    ∀ᵐ p ∂fibreLaw m s, ∀ᵐ x ∂μ, BothVary m s x →
      ∀ (γ : ℕ →₀ ℤ) (θ : Angle) (w : ℝ), 0 < w →
        (∀ t, characterValue γ (u t) = ((t/(2*w) : ℝ) : Angle)) →
        ArcAt m s x γ θ → ∀ c, HasTileRanks m u p x w γ θ c := by
  let ν := fibreLaw m s
  let : IsProbabilityMeasure ν := by dsimp only [ν, fibreLaw]; infer_instance
  have hflow : Measurable (fun q : (ℝ × Phase) × ℝ ↦ lineSite u q.1 q.2) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hu.measurable.comp measurable_snd))
  have hadd (z : ℝ × Phase) (t v : ℝ) : lineSite u (lineSite u z t) v = lineSite u z (t+v) := by
    simp only [lineSite, map_add, add_assoc]
  have hp (t : ℝ) : MeasurePreserving (fun z ↦ lineSite u z t) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (hpres t)
  have htimes : QuasiMeasurePreserving (fun q : (ℝ × Phase) × ℝ ↦ lineSite u q.1 q.2)
      ((μ.prod ν).prod volume) (μ.prod ν) :=
    QuasiMeasurePreserving.prod_of_left hflow.aemeasurable
      (Eventually.of_forall fun t ↦ (hp t).quasiMeasurePreserving)
  have hcuts := ae_admissibleCutsAt m s μ u hpres
  have halong := Measure.ae_ae_of_ae_prod (htimes.ae (hsite.and hcuts))
  have horigin (c : Bool) : ∀ᵐ z ∂μ.prod ν, rankAtOrigin m u z c :=
    ae_rank_at_origin (lineSite u) hflow hadd hp (phaseRank m c) (measurable_phaseRank m c)
  have hall : ∀ᵐ z ∂μ.prod ν, BothVary m s z.1 →
      ∀ (γ : ℕ →₀ ℤ) (θ : Angle) (w : ℝ), 0 < w →
        (∀ t, characterValue γ (u t) = ((t/(2*w) : ℝ) : Angle)) →
        ArcAt m s z.1 γ θ → ∀ c, HasTileRanks m u z.2 z.1 w γ θ c := by
    filter_upwards [hsite,hcuts,halong,hvar,ae_all_iff.mpr horigin] with z hz hc ht hv hzero
    intro hboth γ θ w hw hvel harc c
    refine tileRanks_of_line hu hw hvel c hz.1 (hc γ θ w hw hvel harc) ?_
      (hv hboth c) (hz.2 c) (hzero c)
    exact ht.mono fun t h ↦ ⟨h.1.1, h.2 γ θ w hw hvel harc⟩
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall)

end
end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
