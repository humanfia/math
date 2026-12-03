import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.ArcTests
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.SingleLayer

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.LayerTileRanks
open Submission.Lib.AngularTileGeometry
open Submission.Lib.PhaseFlows (characterValue_add_phase)
open Submission.Obl.E197__half_arc_at_two_varying_ranks

noncomputable section

/-- A full-phase site at which the two weights sum to one and every supported
colour has its conditional rank. -/
def rankedSite (m : Model) (z : ℝ × Phase) : Prop :=
  weight m.law m.haar false z + weight m.law m.haar true z = 1 ∧
    ∀ c, 0 < weight m.law m.haar c z → HasRank m c z (phaseRank m c z)

def lineSite (u : ℝ →+ Phase) (z : ℝ × Phase) (t : ℝ) : ℝ × Phase :=
  (z.1, z.2 + u t)

def reflectionOnLine (m : Model) (u : ℝ →+ Phase) (z : ℝ × Phase) (c : Bool) : Prop :=
  ∀ᵐ v ∂(volume : Measure ℝ).prod volume,
    0 < weight m.law m.haar c (lineSite u z v.1) →
    0 < weight m.law m.haar c (lineSite u z v.2) →
    0 < weight m.law m.haar c (lineSite u z (2*v.2-v.1)) →
    IsExtremalOrConstant (phaseRank m c (lineSite u z v.1)) (phaseRank m c (lineSite u z v.2))
      (phaseRank m c (lineSite u z (2*v.2-v.1)))

def rankAtOrigin (m : Model) (u : ℝ →+ Phase) (z : ℝ × Phase) (c : Bool) : Prop :=
  ∀ a b r : ℝ, a < 0 → 0 < b →
    (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo a b → phaseRank m c (lineSite u z t) = r) →
    phaseRank m c z = r

/-- The circle cut fixes the origin of the real tiles. The label on the tile
containing zero agrees with the rank at the phase itself. -/
theorem tileRanks_of_line {m : Model} {u : ℝ →+ Phase} (hu : Continuous u) {z : ℝ × Phase}
    {γ : ℕ →₀ ℤ} {θ : Angle} {w : ℝ} (hw : 0 < w)
    (hvel : ∀ t, characterValue γ (u t) = ((t / (2*w) : ℝ) : Angle)) (c : Bool)
    (hsite : rankedSite m z) (harc : arcSite m γ θ z)
    (ht : ∀ᵐ t ∂(volume : Measure ℝ), rankedSite m (lineSite u z t) ∧ arcSite m γ θ (lineSite u z t))
    (hvar : ¬ ∃ r, ∀ᵐ t ∂(volume : Measure ℝ), 0 < weight m.law m.haar c (lineSite u z t) →
      phaseRank m c (lineSite u z t) = r)
    (hrule : reflectionOnLine m u z c) (hzero : rankAtOrigin m u z c) :
    HasTileRanks m u z.2 z.1 w γ θ c := by
  let δ := characterValue γ z.2 - θ - colourOffset c
  let a := angleOrigin w δ
  let S := {t : ℝ | 0 < weight m.law m.haar c (lineSite u z t)}
  let R (t : ℝ) := phaseRank m c (lineSite u z t)
  have hR : Measurable R := (measurable_phaseRank m c).comp
    (measurable_const.prodMk (measurable_const.add hu.measurable))
  have hgeom : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S ↔ t ∈ ⋃ k, tile a w k := by
    filter_upwards [ht] with t h
    have he : characterValue γ (lineSite u z t).2 - θ - colourOffset c =
        δ + ((t/(2*w) : ℝ) : Angle) := by
      dsimp only [lineSite, δ]
      rw [characterValue_add_phase, hvel]
      abel
    rw [mem_iUnion, ← mem_openHalf_iff_tile hw δ, ← he]
    exact (arcSite_colours h.2 h.1.1 c).1
  obtain ⟨L,hne,hL⟩ := labels_on_supported_tiles a w hw R hR S hgeom hvar hrule
  refine ⟨a,L,cut_of_angleOrigin hw _ _ _,hne,?_,?_⟩
  · intro k
    change ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tile a w k → HasRank m c (lineSite u z t) (L k)
    filter_upwards [ht,hL k] with t hs hlabel hmem
    obtain ⟨hpos,he⟩ := hlabel hmem
    rw [← he]
    exact hs.1.2 c hpos
  · intro hc
    obtain ⟨hs,hpresent⟩ := arcSite_colours harc hsite.1 c
    have hpos := hpresent hc
    have hmem : (0:ℝ) ∈ Ioo a (a+w) := by
      simpa [tile,tileStart] using (mem_openHalf_iff_zero_in_tile hw δ).mp (hs.mp hpos)
    refine ⟨hmem, ?_⟩
    have he := hzero a (a+w) (L 0) hmem.1 hmem.2 (by
      filter_upwards [hL 0] with t h ht
      exact (h (by simpa [tile,tileStart] using ht)).2)
    rw [← he]
    exact hsite.2 c hpos

end
end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
