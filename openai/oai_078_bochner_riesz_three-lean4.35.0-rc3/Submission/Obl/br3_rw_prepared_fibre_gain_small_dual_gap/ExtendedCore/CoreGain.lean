-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoreGain.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles.CoarseControlled
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReverseGainAssembly

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore

open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning (mesh_rpow_eq)

/-- The checked finest reverse engine and actual complementary-cell zooms
give the regular estimate required by the original-rate normalization.
The engine was adapted from o005/x0114, with its earlier attributions
retained, and its scalar dual rate extended using `DualRate`. -/
theorem regularReverseGain_on_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσlo : κ ≤ d - ((d + s) / 2 - γ)) (hγs : γ ≤ s / 2)
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ)
    (hθ : 0 < θ) (hR : CoreR κ γ) :
    RegularReverseGain s d ((d + s) / 2 - γ) θ := by
  obtain ⟨e, η, ψ, ν, he, hη, hψ, hν, hcoarse⟩ :=
    CoreEngine.SoftProfiles.coarse_controlled_gain_on_core
      hκ hγ hs hs1 hsd hd hgap hσlo hγs hσhi hθ hR
  refine ⟨e, η, ψ, ν, he, hη, hψ, hν, ?_⟩
  intro N _
  obtain ⟨D, hD, hbound⟩ := hcoarse N
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hcfg hmcap hregP hregT hprefix hreverse hexcess
  have hmodel : Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Configuration
      ρ η s d m P T :=
    { toConfiguration :=
        Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Cfg.configuration hcfg
      card_eq := fun x hx => (hcfg.2.2.2.2.2 x hx).1 }
  apply hbound ρ hρ hρD hρ1 n hscale hprev P m T hcfg.2.2.2.2.1
    hmodel
    hmcap hregP hregT _ hreverse hexcess
  intro k hk
  simpa only [mesh_rpow_eq, neg_neg] using hprefix k hk

/-- The full chosen-allowance conclusion in the actual dual core.
No additional lower bound on `s-2*gamma` is required. -/
theorem chosenGain_on_dual_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hγs : γ ≤ s / 2) (hσlo : κ ≤ d - ((d + s) / 2 - γ))
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ)
    (hθ : 0 < θ) (hR : CoreR κ γ) : ChosenGain s d γ θ := by
  apply chosenGain_of_regular_reverse_gain (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hθ
    (hR s d hs hs1 hsd hd.le)
  exact regularReverseGain_on_core hκ hγ hs hs1 hsd hd hgap hσlo hγs hσhi
    (show 0 < θ / 2 by positivity) hR


end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore
