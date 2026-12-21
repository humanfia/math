import Submission.Obl.k4_raw_critical_segment_forests.CappedDepth
import Submission.Obl.k4_raw_critical_segment_forests.CoarsenedHorizon
import Submission.Obl.k4_finite_width_output_exclusion.RebaseTransfer

namespace Submission.Obl.k4_raw_critical_segment_forests

open MeasureTheory Filter Set
open Submission.Obl.k4_finite_width_output_exclusion

noncomputable section

/-- Every close near-maximizer has an interior coarsening which is again near
maximal after length normalization, and hence carries the uniformly available
relative width. This uses the actual depth of that coarsening. -/
theorem coarsened_narrow (hc : Composition) (hi : Initial)
    {ds kr S η w s e a : ℝ} (hes : Extremal ds kr S η)
    (hunif : UniformWidth ds kr S η w)
    (hs : 0 < s) (hs1 : s < 1) (he : 0 < e) (ha : 0 < a) :
    ∃ t : ℝ, 0 < t ∧ ∀ p : Data, Valid p → p.L = 1 → p.S = S → p.η = η →
      p.d < ds + t → kr - t < Horizon p →
      ∃ (r d : ℝ), ∃ G, 0 < r ∧ r ≤ s ∧ |r - s| ≤ e ∧
        Valid {p with L := r, d := d, G := G} ∧
        Narrow {p with L := r, d := d, G := G} (kr * r + a) (w * r) := by
  rcases hes with ⟨hds, hds1, hkr, hkr1, hex, hupper, hlinear⟩
  obtain ⟨tw, htw, hwidth⟩ := hunif a ha
  let tilt : ℝ := min tw (1 - ds) / 4
  have htilt : 0 < tilt := by dsimp [tilt]; positivity
  have htilttw : tilt < tw := by
    have := min_le_left tw (1 - ds)
    dsimp [tilt]
    linarith
  have htilt1 : ds + tilt < 1 := by
    have := min_le_right tw (1 - ds)
    dsimp [tilt]
    linarith
  let ep : ℝ := min e (s / 2)
  have hep : 0 < ep := by dsimp [ep]; positivity
  have hepe : ep ≤ e := min_le_left _ _
  have heps : ep ≤ s / 2 := min_le_right _ _
  have heps' : ep < s := by linarith
  let u : ℝ := tw * s / 16
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨td, htd, hupper⟩ := hupper u hu
  obtain ⟨tl, htl, hlinear⟩ := hlinear (tilt * ep / 4) (by positivity)
  let t := min td (min tl u)
  have ht : 0 < t := by dsimp [t]; positivity
  have httd : t ≤ td := min_le_left _ _
  have httl : t ≤ tl := (min_le_right _ _).trans (min_le_left _ _)
  have htu : t ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, ht, ?_⟩
  intro p hp hpL hpS hpη hpd hpH
  have hlinear' := hlinear p hp hpS hpη (by linarith : p.d < ds + tl)
    (by rw [hpL]; linarith : (kr - tl) * p.L < Horizon p)
  have hprofile : ∀ x : ℝ, 0 ≤ x → x ≤ p.L →
      |p.f x - p.f 0 - ds * x| ≤ tilt * ep / 4 := by
    intro x hx hxL
    simpa only [hpL, mul_one] using hlinear' x hx hxL
  have hreg : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ p.L →
      0 ≤ p.f y - p.f x ∧ p.f y - p.f x ≤ y - x := hp.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨r, hr, hrs, hrse, hcap⟩ := capped_depth_near hreg htilt hep heps'
    (by rw [hpL]; exact hs1.le) hprofile
  have hrL : r < p.L := by rw [hpL]; exact hrs.trans_lt hs1
  have hr1 : r ≤ 1 := hrs.trans hs1.le
  obtain ⟨G, hout⟩ := valid_coarsened hp hr hrL.le (by linarith : 0 < ds + tilt) htilt1 hcap
  let out : Data := {p with L := r, d := ds + tilt, G := G}
  have houtV : Valid out := hout
  have hbound : Horizon p ≤ Horizon out + (kr + u) * (p.L - r) := by
    apply horizon_coarsened_lower hc hi hp hr.le hrL hout
    intro q hq hqd hqS hqη
    apply hupper q hq (hqS.trans hpS) (hqη.trans hpη)
    rw [hqd]
    linarith
  have hrslo : s / 2 ≤ r := by
    have hdist := (abs_le.mp hrse).1
    linarith
  have hrem : 0 ≤ 1 - r := by linarith
  have hrem1 : 1 - r ≤ 1 := by linarith
  have humul : u * (1 - r) ≤ u := mul_le_of_le_one_right hu.le hrem1
  have hratio : 2 * u < tw * r := by
    have hmul := mul_le_mul_of_nonneg_left hrslo htw.le
    dsimp [u]
    nlinarith [mul_pos htw hs]
  obtain ⟨q, hq, hqL, hqd, hqS, hqη, hnorm, hnormN⟩ := unit_normalization hi houtV
  have hnear : kr - tw < Horizon q := by
    have hscaled : (kr - tw) * r < Horizon out := by
      rw [hpL] at hbound
      nlinarith
    have hnorm' : Horizon out ≤ r * Horizon q := hnorm
    exact (mul_lt_mul_iff_right₀ hr).mp (by nlinarith : r * (kr - tw) < r * Horizon q)
  have hqn := hwidth q hq hqL (hqS.trans hpS) (hqη.trans hpη)
    (by rw [hqd]; change ds + tilt < ds + tw; linarith) hnear
  have houtn := hnormN (kr + a) w hqn
  refine ⟨r, ds + tilt, G, hr, hrs, hrse.trans hepe, hout, ?_⟩
  have haLen : r * a ≤ a := mul_le_of_le_one_left ha.le hr1
  apply narrow_mono houtV (hn := houtn)
  · change r * (kr + a) ≤ kr * r + a
    nlinarith
  · change w * r ≤ r * w
    exact (mul_comm w r).le

end
end Submission.Obl.k4_raw_critical_segment_forests
