-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/RateEnvelope.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/RateEnvelope.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Conclusion
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Elementary
import Submission.Obl.br3_rw_classical

/-!
The classical estimate fills the lower gap in the supplied parameter window
as soon as `κ / 2 ≤ γ`. Consequently a fixed pencil exponent has one concave
rate envelope over all positive point dimensions. The formula is also the
envelope studied by this LOT tree's o151, session x0819, in
`br3_rw_ahlfors_preprojection_chart/ConcaveHalfScale.lean`; the availability
from the frozen incidence hypotheses is established here.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- Classical, critical and middle exponents in a single concave formula. -/
noncomputable def rateEnvelope (s γ d : ℝ) : ℝ :=
  min d (min 1 ((d + s) / 2 - γ))

/-- When the deficiency covers the window width, the classical and Wolff
estimates extend the middle rate to every strict pair. This uses no gain
hypothesis and no endpoint estimate outside the original window. -/
theorem global_middle_bound_of_window {κ γ : ℝ} (hκ : 0 < κ) (hκγ : κ ≤ γ)
    (hR : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ))
    {s d : ℝ} (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d ≤ 2 - s) :
    IncidenceBound s d ((d + s) / 2 - γ) := by
  by_cases hsmall : s < κ
  · apply (wolff_incidence_bound hs (hs.trans hsd)).mono
    linarith
  by_cases hlarge : 1 - κ < s
  · apply (classical_incidence_bound hs.le hs1.le hsd).mono
    linarith
  by_cases hgap : d < s + κ
  · apply (classical_incidence_bound hs.le hs1.le hsd).mono
    linarith
  exact hR s d (le_of_not_gt hsmall) (le_of_not_gt hlarge) (le_of_not_gt hgap) hd

/-- The extension is also available at the literal frozen rate interface. -/
theorem global_frozen_middle_bound_of_window {κ γ : ℝ} (hκ : 0 < κ)
    (hκγ : κ ≤ γ)
    (hR : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      MI.RFrozen s d ((d + s) / 2 - γ))
    {s d : ℝ} (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d ≤ 2 - s) :
    MI.RFrozen s d ((d + s) / 2 - γ) :=
  frozenR_iff_incidenceBound.mpr (global_middle_bound_of_window hκ hκγ
    (fun s d hlow hupp hsep htop =>
      frozenR_iff_incidenceBound.mp (hR s d hlow hupp hsep htop)) hs hs1 hsd hd)

/-- Every nonclassical strict-core pair is already strictly inside a
narrow window. In particular the homogeneous gain family needs no
extension at newly chosen chart dimensions. -/
theorem strict_core_mem_window {κ γ s d : ℝ} (hκ : 0 < κ) (hκγ : κ ≤ γ)
    (hd : d < 2 - s) (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    κ ≤ s ∧ s < 1 - κ ∧ s + κ < d := by
  constructor
  · linarith
  constructor <;> linarith

/-- The given rates apply at every positive point dimension, including the
artificial gap below `s + κ`. No enlarged rate window is assumed. -/
theorem incidenceBound_rateEnvelope {κ γ s : ℝ} (hκ : 0 < κ)
    (hκγ : κ / 2 ≤ γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hR : ∀ d : ℝ, s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ))
    (hend : IncidenceBound s (2 - s) 1) {d : ℝ} (hd : 0 < d) :
    IncidenceBound s d (rateEnvelope s γ d) := by
  have hs0 : 0 < s := hκ.trans_le hs
  have hsone : s ≤ 1 := by linarith
  have henvd : rateEnvelope s γ d ≤ d := min_le_left _ _
  have henvone : rateEnvelope s γ d ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have henvmid : rateEnvelope s γ d ≤ (d + s) / 2 - γ :=
    (min_le_right _ _).trans (min_le_right _ _)
  by_cases hds : d ≤ s
  · have hclassical : MI.RFrozen s d d := by
      intro α hα
      obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
        Submission.br3_rw_classical s d α hs0 hsone hd hds hα
      refine ⟨η, D, c, hη, hD, hc, ?_⟩
      intro ρ hρ hρD P m T hcfg
      apply hbound ρ hρ hρD P hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2.1 m T
      intro x hx
      obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := hcfg.2.2.2.2.2 x hx
      refine ⟨?_, ?_, hbox, hsep, hnc, hinc⟩
      · exact_mod_cast hcard.ge
      · rw [hcard]
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        linarith
    exact (frozenR_iff_incidenceBound.mp hclassical).mono henvd
  by_cases hgap : d < s + κ
  · apply (classical_incidence_bound hs0.le hsone (lt_of_not_ge hds)).mono
    exact henvmid.trans (by linarith)
  by_cases htop : d ≤ 2 - s
  · exact (hR d (le_of_not_gt hgap) htop).mono henvmid
  · exact (hend.mono_dimensions le_rfl (le_of_not_ge htop)).mono henvone

/-- Specialization to the exact frozen `R` predicate. -/
theorem frozen_rateEnvelope {κ γ s : ℝ} (hκ : 0 < κ)
    (hκγ : κ / 2 ≤ γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hR : ∀ d : ℝ, s + κ ≤ d → d ≤ 2 - s →
      MI.RFrozen s d ((d + s) / 2 - γ))
    (hend : MI.RFrozen s (2 - s) 1) {d : ℝ} (hd : 0 < d) :
    MI.RFrozen s d (rateEnvelope s γ d) :=
  frozenR_iff_incidenceBound.mpr (incidenceBound_rateEnvelope hκ hκγ hs hs1
    (fun d hlow hupp => frozenR_iff_incidenceBound.mp (hR d hlow hupp))
    (frozenR_iff_incidenceBound.mp hend) hd)

end Submission.Obl.br3_ren_wang.Narrow
