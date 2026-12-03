/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherenceInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/CoherenceInformation.lean. Written in this workspace by x0501; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.KernelCoherence

/-!
The common/intersection information comparison below is adapted from this
LOT tree, o103, x0376 at 89c19fe76ccd:
`br3_critical_aspect_plane_certificate/CommonInformation.lean`, with its
mutual-information replacement lemma from `InformationProfile.lean`.
Both were written from the accepted finite entropy API in this workspace.

The same-time score consequence is written here for o059. All its quantities
are evaluated on the same law, including any earlier restriction.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceInformation

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

variable {Ω T X Y C J K : Type*}
  [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace J] [MeasurableSpace K]
  [Fintype T] [Fintype X] [Fintype Y] [Fintype C] [Fintype J] [Fintype K]
  [MeasurableSingletonClass T] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
  [MeasurableSingletonClass J] [MeasurableSingletonClass K]

private theorem mutual_information_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Ω → T) (x : Ω → X) (y : Ω → Y)
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    mutualInformation μ t x - mutualInformation μ t y ≤ conditional μ x y := by
  have h := conditional_comparison μ ht hy hx
  unfold conditional mutualInformation at *
  linarith

/-- The common label pays for the conditional dependence of the two
original observations; the three decoding costs remain explicit. -/
theorem common_intersection_information_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (left : Ω → X) (right : Ω → Y)
    (common : Ω → C) (intersection : Ω → J)
    (ht : Measurable particle) (hl : Measurable left) (hr : Measurable right)
    (hc : Measurable common) (hi : Measurable intersection)
    (error : ℝ)
    (hdependence : information μ left right particle ≤
      conditional μ common particle + error) :
    mutualInformation μ particle intersection + mutualInformation μ particle common ≤
      mutualInformation μ particle left + mutualInformation μ particle right +
        conditional μ intersection (fun ω => (left ω, right ω)) +
        conditional μ common left + conditional μ common right + error := by
  have hcommon : entropy μ common ≤ mutualInformation μ left right +
      conditional μ common left + conditional μ common right := by
    have hs := entropy_submodular μ hl hr hc
    have hd := entropy_comp_le μ (hl.prodMk (hr.prodMk hc))
      (fun q : X × Y × C => (q.1, q.2.1))
    have hcl := entropy_swap μ hc hl
    have hcr := entropy_swap μ hc hr
    unfold mutualInformation conditional
    change entropy μ (fun ω => (left ω, right ω)) ≤
      entropy μ (fun ω => (left ω, right ω, common ω)) at hd
    linarith
  have hcycle : entropy μ (fun ω => (left ω, right ω, particle ω)) =
      entropy μ (fun ω => (particle ω, (left ω, right ω))) := by
    symm
    apply entropy_comp_injective μ (hl.prodMk (hr.prodMk ht))
      (fun q : X × Y × T => (q.2.2, (q.1, q.2.1)))
    intro a b h
    exact Prod.ext (congrArg (fun q : T × (X × Y) => q.2.1) h)
      (Prod.ext (congrArg (fun q : T × (X × Y) => q.2.2) h)
        (congrArg (fun q : T × (X × Y) => q.1) h))
  have hpair : mutualInformation μ particle (fun ω => (left ω, right ω)) =
      mutualInformation μ particle left + mutualInformation μ particle right -
        mutualInformation μ left right + information μ left right particle := by
    have htl := entropy_swap μ ht hl
    have htr := entropy_swap μ ht hr
    unfold mutualInformation information
    linarith
  have hdecode := mutual_information_comparison μ particle intersection
    (fun ω => (left ω, right ω)) ht hi (hl.prodMk hr)
  have hicommon : mutualInformation μ particle common =
      entropy μ common - conditional μ common particle := by
    have hs := entropy_swap μ ht hc
    unfold mutualInformation conditional
    linarith
  linarith only [hcommon, hpair, hdecode, hicommon, hdependence]

/-- A common aperture that records the original prefix has at least that
prefix's conditional entropy, under the current law. -/
theorem conditional_time_le_common (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (time : Ω → K) (common : Ω → C)
    (ht : Measurable particle) (hk : Measurable time) (hc : Measurable common)
    (decode : C → K) (hdecode : ∀ ω, decode (common ω) = time ω) :
    conditional μ time particle ≤ conditional μ common particle := by
  have hzero : conditional μ time common ≤ 0 := by
    simpa only [Nat.cast_one, Real.log_one] using
      conditional_le_log_card_of_code μ (fun _ => (0 : Fin 1))
        measurable_const hc (fun c _ => decode c) hdecode
  have hcmp := conditional_comparison μ hk ht hc
  linarith

noncomputable def score (μ : Measure Ω) (ell weight : ℝ)
    (particle : Ω → T) (observation : Ω → X) (time : Ω → K) : ℝ :=
  weight - mutualInformation μ particle observation / ell +
    2 * conditional μ time particle / ell

/-- At a common time, the aperture weight gain survives in the sum of
the actual scores, up to the three finite decoding costs and dependence. -/
theorem score_gain (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ell : ℝ} (hell : 0 < ell)
    (particle : Ω → T) (left : Ω → X) (right : Ω → Y)
    (common : Ω → C) (intersection : Ω → J) (time : Ω → K)
    (ht : Measurable particle) (hl : Measurable left) (hr : Measurable right)
    (hc : Measurable common) (hi : Measurable intersection)
    (wleft wright wcommon wintersection error : ℝ)
    (hdependence : information μ left right particle ≤
      conditional μ common particle + error) :
    wintersection + wcommon - wleft - wright +
        score μ ell wleft particle left time + score μ ell wright particle right time ≤
      score μ ell wintersection particle intersection time +
        score μ ell wcommon particle common time +
        (conditional μ intersection (fun ω => (left ω, right ω)) +
          conditional μ common left + conditional μ common right + error) / ell := by
  have hinfo := common_intersection_information_le μ particle left right common intersection
    ht hl hr hc hi error hdependence
  have hdiv := div_le_div_of_nonneg_right hinfo hell.le
  simp only [add_div] at hdiv
  simp only [score, add_div]
  linarith

/-- Universal upper estimates for the two constructed apertures and near
saturation of the originals bound the geometric weight gain. -/
theorem weight_gain_le_defects (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ell : ℝ} (hell : 0 < ell)
    (particle : Ω → T) (left : Ω → X) (right : Ω → Y)
    (common : Ω → C) (intersection : Ω → J) (time : Ω → K)
    (ht : Measurable particle) (hl : Measurable left) (hr : Measurable right)
    (hc : Measurable common) (hi : Measurable intersection)
    (wleft wright wcommon wintersection error : ℝ)
    (hdependence : information μ left right particle ≤
      conditional μ common particle + error)
    {H ηleft ηright κcommon κintersection : ℝ}
    (hleft : H - ηleft ≤ score μ ell wleft particle left time)
    (hright : H - ηright ≤ score μ ell wright particle right time)
    (hcommon : score μ ell wcommon particle common time ≤ H + κcommon)
    (hintersection : score μ ell wintersection particle intersection time ≤ H + κintersection) :
    wintersection + wcommon - wleft - wright ≤ ηleft + ηright + κcommon + κintersection +
      (conditional μ intersection (fun ω => (left ω, right ω)) +
        conditional μ common left + conditional μ common right + error) / ell := by
  have hgain := score_gain μ hell particle left right common intersection time
    ht hl hr hc hi wleft wright wcommon wintersection error hdependence
  linarith only [hgain, hleft, hright, hcommon, hintersection]

end Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceInformation
