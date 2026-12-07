import Mathlib
import ChallengeDeps
import Submission.Lib.LayerHalfArcs
import Submission.Lib.RankedDilation
import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres.StableOrigins
import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres.TileComparison
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
import Submission.Obl.E197__tied_ranks_at_two_layers_on_a_common_flow_line

open MeasureTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.LayerTileRanks
open Submission.Lib.PhaseFlows Submission.Lib.RankInheritance
open Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

theorem Submission.E197.tile_reflections_at_jointly_stable_fibres : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → (∀ᵐ s ∂Submission.Lib.RankedDilation.Model.ordinaryHaar m, 0 < (MeasureTheory.Measure.map (Submission.Lib.RankedDilation.project m.ordinaryCoordinate) (m.haar.restrict (Submission.Lib.RankedDilation.stable m.law m.haar false Set.univ ∩ Submission.Lib.RankedDilation.stable m.law m.haar true Set.univ))).rnDeriv (Submission.Lib.RankedDilation.Model.ordinaryHaar m) s) → ∀ᵐ s ∂Submission.Lib.RankedDilation.Model.ordinaryHaar m, (∀ᵐ x ∂ProbabilityTheory.expMeasure 1, Submission.Lib.LayerHalfArcs.BothVary m s x ∧ (∃ (γ : ℕ →₀ ℤ) (θ : AddCircle (1 : ℝ)), Submission.Lib.LayerHalfArcs.NontrivialOnConnected m γ ∧ Submission.Lib.LayerHalfArcs.ArcAt m s x γ θ)) → Nonempty (Submission.Lib.LayerHalfArcs.ReflectedLayers m s) := by
  intro e m he hm hpositive
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  obtain ⟨v, hdense, horiented⟩ := exists_model_oriented_arcs hm μ
  let u := slopeFlow v
  have hu (t : ℝ) : u t ∈ m.group := by
    apply connectedComponentIn_subset (m.group : Set Phase) 0
    rw [← hdense]
    exact subset_closure (mem_range_self t)
  have hlines := E197.distinct_ranks_on_consecutive_half_arc_tiles e m he hm u
    (continuous_slopeFlow v) hdense
  have hties := ae_fibre_of_ae hm (E197.tied_ranks_at_two_layers_on_a_common_flow_line
    e m he hm u (continuous_slopeFlow v) hu)
  have hranks := ae_fibre_of_ae hm (ae_stable_layer_rank hm)
  let J := stable m.law m.haar false univ ∩ stable m.law m.haar true univ
  have hmass := rnDeriv_project_restrict hm (J := J) (measurableSet_stable.inter measurableSet_stable)
  filter_upwards [hpositive, hmass, horiented, hlines, hties, hranks]
    with s hs hmass_s hchoose ht hr hstable hlayers
  have hpos : 0 < fibreLaw m s J := hmass_s ▸ hs
  obtain ⟨p, hpJ, hpTiles, hpTies, hpStable⟩ :=
    ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually (ht.and (hr.and hstable))).exists
  have hl := ae_positive_ray_of_ae_exp hlayers
  obtain ⟨width, cut, rep, hw, hc, _, hrep⟩ := hchoose (hl.mono fun _ h ↦ h.2)
  have hlabel : ∀ᵐ x ∂μ, ∀ c, HasTileRanks m u p x (width x) (rep (width x)) (cut x) c := by
    filter_upwards [hpTiles, hl, hrep] with x hx hvar h
    apply hx hvar.1 _ _ _ h.1 _ h.2.2.2
    intro t
    rw [characterValue_slopeFlow]
    change ((t * velocity v (rep (width x)) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [h.2.1, div_eq_mul_inv]
  exact ⟨{
    width := width
    cut := cut
    characterOfWidth := rep
    colour := presentColour m p
    measurable_width := hw
    measurable_cut := hc
    measurable_colour := measurable_presentColour m p
    represents := hrep.mono fun _ h ↦ ⟨h.1, h.2.2⟩
    reflects := reflects_of_tile_ranks (hrep.mono fun _ h ↦ h.1) hlabel (fun c ↦
      hpStable c (by cases c with | false => exact hpJ.1 | true => exact hpJ.2)) hpTies }⟩
