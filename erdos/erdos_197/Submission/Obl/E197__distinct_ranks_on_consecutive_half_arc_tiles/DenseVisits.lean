import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankSupport

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Function
open Submission.Obl.E197__half_arc_at_two_varying_ranks
noncomputable section

variable {X K : Type*} [MeasurableSpace X] [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]
  (μ : Measure X) (H : Measure K) [H.IsAddHaarMeasure] [IsProbabilityMeasure H]
  (u : ℝ →+ K) (hu : Continuous u) (hd : DenseRange u)

set_option maxHeartbeats 800000 in
include hu hd in
/-- A measurable region depending on the layer can be tested on a typical line.
Its section has Haar measure zero whenever the line visits it for a null set of times. -/
theorem ae_null_section_of_line_null {B : Set (X × K)} (hB : MeasurableSet B) :
    ∀ᵐ z ∂μ.prod H, (∀ᵐ t ∂(volume : Measure ℝ), (z.1,z.2+u t) ∉ B) →
      ∀ᵐ k ∂H, (z.1,k) ∉ B := by
  let visit (z : X × K) := {t : ℝ | (z.1,z.2+u t) ∈ B}
  have hmFlow : Measurable (fun y : (X × K) × ℝ ↦ (y.1.1,y.1.2+u y.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hu.measurable.comp measurable_snd))
  have hm : Measurable (fun z ↦ volume (visit z)) :=
    measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) (hmFlow hB)
  have hsect : Measurable (fun x : X ↦ H (Prod.mk x ⁻¹' B)) :=
    measurable_measure_prodMk_left (ν := H) hB
  have h : ∀ᵐ z ∂μ.prod H, volume (visit z) = 0 → H (Prod.mk z.1 ⁻¹' B) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := H) ((hm (measurableSet_singleton 0)).imp
      ((hsect.comp measurable_fst) (measurableSet_singleton 0)))).mpr
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hz : H (Prod.mk x ⁻¹' B) = 0
    · exact Eventually.of_forall fun _ _ ↦ hz
    · filter_upwards [ae_measure_pos_Ioi_inter_preimage_add_flow H u hu hd
        (measurable_prodMk_left hB) (pos_iff_ne_zero.mpr hz)] with k hk hnull
      exact False.elim (((hk 0).trans_le (measure_mono inter_subset_right)).ne' hnull)
  filter_upwards [h] with z hz ht
  exact measure_eq_zero_iff_ae_notMem.mp (hz (measure_eq_zero_iff_ae_notMem.mpr ht))

include hu hd in
/-- Constancy of the supported rank on a typical line implies constancy on the
whole fibre. Countably many rational rank cuts suffice simultaneously for every
proposed constant. -/
theorem ae_rank_const_on_fibre_of_line {S : Set (X × K)} (hS : MeasurableSet S)
    {R : X × K → ℝ} (hR : Measurable R) :
    ∀ᵐ z ∂μ.prod H, ∀ v : ℝ,
      (∀ᵐ t ∂(volume : Measure ℝ), (z.1,z.2+u t) ∈ S → R (z.1,z.2+u t) = v) →
      ∀ᵐ k ∂H, (z.1,k) ∈ S → R (z.1,k) = v := by
  have low (q : ℚ) := ae_null_section_of_line_null μ H u hu hd
    (hS.inter (hR (measurableSet_Iio (a := (q:ℝ)))))
  have high (q : ℚ) := ae_null_section_of_line_null μ H u hu hd
    (hS.inter (hR (measurableSet_Ioi (a := (q:ℝ)))))
  filter_upwards [ae_all_iff.mpr low, ae_all_iff.mpr high] with z hl hh v hv
  have hlo (q : ℚ) : ∀ᵐ k ∂H, (q:ℝ) ≤ v → (z.1,k) ∈ S → ¬ R (z.1,k) < q := by
    by_cases h : (q:ℝ) ≤ v
    · have he := hl q (hv.mono (fun t ht ⟨hs,hr⟩ ↦ (not_lt_of_ge h) (ht hs ▸ hr)))
      exact he.mono fun k hk _ hsk hrk ↦ hk ⟨hsk,hrk⟩
    · exact Eventually.of_forall fun k h' ↦ (h h').elim
  have hhi (q : ℚ) : ∀ᵐ k ∂H, v ≤ (q:ℝ) → (z.1,k) ∈ S → ¬ (q:ℝ) < R (z.1,k) := by
    by_cases h : v ≤ (q:ℝ)
    · have he := hh q (hv.mono (fun t ht ⟨hs,hr⟩ ↦ (not_lt_of_ge h) (ht hs ▸ hr)))
      exact he.mono fun k hk _ hsk hrk ↦ hk ⟨hsk,hrk⟩
    · exact Eventually.of_forall fun k h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr hlo, ae_all_iff.mpr hhi] with k h₁ h₂ hk
  rcases lt_trichotomy (R (z.1,k)) v with h | h | h
  · obtain ⟨q,hq,hv⟩ := exists_rat_btwn h
    exact (h₁ q hv.le hk hq).elim
  · exact h
  · obtain ⟨q,hv,hq⟩ := exists_rat_btwn h
    exact (h₂ q hv.le hk hq).elim

end
end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
