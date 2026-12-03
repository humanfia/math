import Mathlib
import ChallengeDeps
import Submission.Lib.LinkedPhaseSections
import Submission.Lib.RankedDilation
import Submission.Obl.E197__full_phases_linked_at_origin.FullSections
set_option linter.unusedVariables false

/-! Link the two real sections after putting them on the same real scale. -/

namespace Submission.Obl.E197__full_phases_linked_at_origin

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation Submission.Lib.LinkedPhaseSections Submission.Lib.FullRankSections

private theorem scaled_tests {S : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ≠ 0) (h : RealTests S f) :
    RealTests ((fun x : ℝ ↦ t*x) ⁻¹' S) (fun x ↦ f (t*x)) := by
  have hscale : QuasiMeasurePreserving (fun x : ℝ ↦ t*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul ht
  obtain ⟨⟨A, hA, hatoms⟩, hties⟩ := h
  refine ⟨⟨A, hA, hscale.ae hatoms⟩, ?_⟩
  filter_upwards [(hscale.prodMap hscale).ae hties] with z hz ha hb hc
  change t*z.1 ∈ S → t*z.2 ∈ S → 2*(t*z.2)-t*z.1 ∈ S →
    (f (t*z.1) = f (t*z.2) ↔ f (t*z.2) = f (2*(t*z.2)-t*z.1)) at hz
  rw [show 2*(t*z.2)-t*z.1 = t*(2*z.2-z.1) by ring] at hz
  exact hz ha hb hc

private theorem stable_from_scaled_band {m : Model} {p : Phase} (hp : GoodPhase m p)
    {c : Bool} {t b r : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 b), t*x ∈ phaseSites m c p →
      sectionRank m c p (t*x) = r) :
    ∃ q : ℚ, 0 < q ∧ p ∈ stable m.law m.haar c (Ioo 0 (q : ℝ)) := by
  obtain ⟨q,hq,hbq⟩ := exists_rat_btwn (mul_pos ht hb)
  refine ⟨q, by exact_mod_cast hq, hp.2.2 c q ⟨r, ?_⟩⟩
  have hscale : QuasiMeasurePreserving (fun x : ℝ ↦ t⁻¹*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul (inv_ne_zero ht.ne')
  have hrow := (ae_restrict_iff' measurableSet_Ioo).mp hr
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hscale.ae hrow] with x hx hband hsite
  have hsmall : t⁻¹*x < b := calc
    t⁻¹*x < t⁻¹*(t*b) := mul_lt_mul_of_pos_left (hband.2.trans hbq) (inv_pos.mpr ht)
    _ = b := by simp [ht.ne']
  have h := hx ⟨mul_pos (inv_pos.mpr ht) hband.1, hsmall⟩
  simpa only [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using
    h (by simpa only [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using hsite)

private theorem weight_pair {m : Model} {p : Phase} (hp : GoodPhase m p) (c : Bool) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < x →
      weight m.law m.haar c (x,p) + weight m.law m.haar (!c) (x,p) = 1 := by
  cases c
  · exact hp.2.1
  · simpa only [Bool.not_true, add_comm] using hp.2.1

theorem linked_of_good {m : Model} {v w : Phase} (hv : GoodPhase m v) (hw : GoodPhase m w) :
    LinkedAtOrigin m v w := by
  intro c d t ht hsum
  let S : Bool → Set ℝ := fun i ↦ if i then
    (fun x : ℝ ↦ t*x) ⁻¹' phaseSites m (!d) w else phaseSites m (!c) v
  let f : Bool → ℝ → ℝ := fun i x ↦ if i then sectionRank m (!d) w (t*x) else sectionRank m (!c) v x
  have hmul : Measurable (fun x : ℝ ↦ t*x) := measurable_const.mul measurable_id
  have hS (i : Bool) : MeasurableSet (S i) := by
    cases i
    · exact measurable_phaseSites m (!c) v
    · exact hmul (measurable_phaseSites m (!d) w)
  have hf (i : Bool) : Measurable (f i) := by
    cases i
    · exact measurable_sectionRank m (!c) v
    · exact (measurable_sectionRank m (!d) w).comp hmul
  have htests (i : Bool) : RealTests (S i) (f i) := by
    cases i
    · exact hv.1 (!c)
    · exact scaled_tests (S := phaseSites m (!d) w) (f := sectionRank m (!d) w) ht.ne' (hw.1 (!d))
  have hscale : QuasiMeasurePreserving (fun x : ℝ ↦ t*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul ht.ne'
  have hsum' := (ae_restrict_iff' measurableSet_Ioi).mp
    (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le hsum)
  have hcover : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ∈ S false ∪ S true := by
    filter_upwards [weight_pair hv c, hscale.ae (weight_pair hw d), hsum'] with x hx hy hs hpos
    change (0 < x ∧ 0 < weight m.law m.haar (!c) (x,v)) ∨
      (0 < t*x ∧ 0 < weight m.law m.haar (!d) (t*x,w))
    by_cases h : 0 < weight m.law m.haar (!c) (x,v)
    · exact Or.inl ⟨hpos,h⟩
    · refine Or.inr ⟨mul_pos ht hpos, ?_⟩
      linarith [hx hpos, hy (mul_pos ht hpos), hs hpos]
  obtain ⟨i,b,r,hb,hr⟩ := linked_real_sections S f hS hf hcover
    (fun i ↦ (htests i).2) (fun i ↦ (htests i).1)
  cases i
  · have hfirst : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 1*x ∈ phaseSites m (!c) v →
        sectionRank m (!c) v (1*x) = r := by simpa [S, f] using hr
    obtain ⟨q, hq, hstable⟩ := stable_from_scaled_band (c := !c) (r := r) hv zero_lt_one hb hfirst
    exact ⟨q, hq, Or.inl hstable⟩
  · obtain ⟨q, hq, hstable⟩ := stable_from_scaled_band (c := !d) (r := r) hw ht hb hr
    exact ⟨q, hq, Or.inr hstable⟩

end Submission.Obl.E197__full_phases_linked_at_origin

open Submission.Obl.E197__full_phases_linked_at_origin in
theorem Submission.E197.full_phases_linked_at_origin : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∃ G : Set Submission.Lib.RankedDilation.Phase, (∀ᵐ p ∂m.haar, p ∈ G) ∧ (∀ v ∈ G, ∀ w ∈ G, Submission.Lib.LinkedPhaseSections.LinkedAtOrigin m v w) := by
  intro e m he hm
  exact ⟨{p | GoodPhase m p}, ae_goodPhase he hm, fun _ hv _ hw ↦ linked_of_good hv hw⟩
