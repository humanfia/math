/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/NoSmallSlopes.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.CoverRates
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Main
import Submission.Obl.br3_rw_small_slope_preprojection_extraction
import Submission.Obl.br3_rw_original_marginal_robust_completion
import Submission.Lib.BR3TwoSided.Normalization

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs

open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- The exact-cardinality incidence-rate interfaces agree. -/
theorem incidence_iff_two_sided_rate {s d b : ℝ} :
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound s d b ↔
      Submission.Lib.BR3TwoSided.Rate s d b := by
  constructor
  · intro h α hα
    obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := h α hα
    refine ⟨η, D, c, hη, hD, hc, ?_⟩
    intro ρ hρ hρD P m T hcfg
    exact hbound ρ hρ hρD P m T hcfg.2.2.2.2.1
      ⟨hcfg.toIncidence, fun x hx => (hcfg.2.2.2.2.2 x hx).1⟩
  · intro h α hα
    obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := h α hα
    refine ⟨η, D, c, hη, hD, hc, ?_⟩
    intro ρ hρ hρD P m T hm hcfg
    exact hbound ρ hρ hρD P m T
      ⟨hcfg.nonempty, hcfg.point_bound, hcfg.point_sep, hcfg.point_nc,
        hm, hcfg.frozen_fibers⟩

/-- The two-scale exclusion in the accepted original-marginal chart. -/
def ChartExclusion (a b g : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ →
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ r : ℝ, 0 < r → r < D → r < 1 →
      ∀ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ)
        (w ω : ℕ → ℝ) (F : ℕ → Finset Plane),
      Submission.Obl.br3_rw_original_marginal_robust_completion.Chart
        a b g h ε r X μ B w ω F →
      Submission.Obl.br3_rw_original_marginal_robust_completion.Robust
        a h ζ r X μ B w ω F → False

/-- The accepted two-scale theorem supplies chart exclusion at every
admissible triple once the weighted ABC theorem is supplied. -/
theorem chart_exclusion_of_ABC
    (hABC : Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC)
    {a b g : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha1 : a < 1)
    (hgap : a - b < g) (hg1 : g ≤ 1) : ChartExclusion a b g := by
  obtain ⟨h, hh, hrest⟩ :=
    Submission.Obl.br3_rw_two_scale_projection_exclusion.two_scale_exclusion
      hABC a b g hb hba ha1 hgap hg1
  refine ⟨h, hh, ?_⟩
  intro ζ hζ
  obtain ⟨ε, D, hε, _, _, hD, hexclude⟩ := hrest ζ hζ
  refine ⟨ε, D, hε, hD, ?_⟩
  intro r hr hrD hr1 X μ B w ω F HF HR
  rcases HF with ⟨hX, hμ, hB, hω, hdense, hfine, hlong, hang⟩
  rcases HR with ⟨hcoarse, hlocal⟩
  exact hexclude r hr hrD hr1 (r * r) rfl X μ B w ω F
    hX hμ hB hω hdense hcoarse hlocal hfine hlong hang

-- Adapted from this tree, o141, branch x0512, commitcc6db45,
-- Submission/Obl/br3_rw_ahlfors_two_scale_gain/SmallSlopeExclusion.lean.
-- The parameter-pair weighted input is now derived from the incidence rate.
/-- Original-marginal completion and chart exclusion forbid a pre-chart
below a common threshold. The exclusion tolerance precedes the density loss. -/
theorem prechart_exclusion {s d a b g : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 < d) (hd2 : d ≤ 2)
    (ha : 0 < a) (ha1 : a < 1)
    (HW : Submission.Obl.br3_rw_original_marginal_robust_completion.Weighted s d a)
    (HS : ChartExclusion a b g) :
    ∃ h θ D : ℝ, 0 < h ∧ 0 < θ ∧ 0 < D ∧
      ∀ r : ℝ, 0 < r → r < D → r < 1 →
      ∀ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ)
        (w ω : ℕ → ℝ) (F : ℕ → Finset Plane),
      Submission.Obl.br3_rw_original_marginal_robust_completion.Chart
        a b g (h / 2) θ r X μ B w ω F →
      Submission.Obl.br3_rw_original_marginal_robust_completion.NC
        s d θ r X μ B w ω → False := by
  obtain ⟨h, hh, HS⟩ := HS
  obtain ⟨ζ, hζ, complete⟩ :=
    Submission.Obl.br3_rw_original_marginal_robust_completion.completion
      s d a b g hs hs1 hd hd2 ha ha1 HW h hh
  obtain ⟨ε, Dₛ, hε, hDₛ, exclude⟩ := HS ζ hζ
  obtain ⟨θ, D𝓌, hθ, hD𝓌, finish⟩ := complete ε hε
  refine ⟨h, θ, min Dₛ D𝓌, hh, hθ, lt_min hDₛ hD𝓌, ?_⟩
  intro r hr hrD hr1 X μ B w ω F HF HN
  obtain ⟨G, _, HG, HR⟩ := finish r hr (hrD.trans_le (min_le_right _ _))
    hr1 X μ B w ω F HF HN
  exact exclude r hr (hrD.trans_le (min_le_left _ _)) hr1 X μ B w ω G HG HR

/-- An original-pair incidence rate and weighted ABC forbid small total
slope support in a two-sided near-extremizer. -/
theorem small_slope_exclusion_of_ABC {s d γ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s) (hγ : 0 < γ)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2)
    (HR : Submission.Lib.BR3TwoSided.Rate s d ((d + s) / 2 - γ))
    (hABC : Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC) :
    ¬ Submission.Lib.BR3TwoSided.SmallSlope s d ((d + s) / 2 - γ) := by
  intro Hsmall
  have hd0 : 0 < d := by linarith
  have hd2 : d ≤ 2 := by linarith
  have ht : 0 < (d + s) / 2 - γ := by linarith
  have ht1 : (d + s) / 2 - γ < 1 := by linarith
  have HW := weighted_cover_of_incidence (incidence_iff_two_sided_rate.mpr HR)
    hs hs1.le hd0 hd2
  have HS : ChartExclusion ((d + s) / 2 - γ)
      (d - ((d + s) / 2 - γ) - γ / 10) (s - γ / 10) :=
    chart_exclusion_of_ABC hABC (by linarith) (by linarith)
      ht1 (by linarith) (by linarith)
  obtain ⟨h, θ, D, hh, hθ, hD, exclude⟩ :=
    prechart_exclusion hs hs1.le hd0 hd2 ht ht1 HW HS
  have HR' : Submission.Obl.br3_rw_small_slope_preprojection_extraction.IncidenceBound
      s d ((d + s) / 2 - γ) := HR
  have Hsmall' : Submission.Obl.br3_rw_small_slope_preprojection_extraction.NearExtremizers
      s d ((d + s) / 2 - γ) := Hsmall
  obtain ⟨r, hr, hrD, hr1, X, μ, B, w, ω, F, HF, HN⟩ :=
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.prepared_statement
      s d γ hs hs1 hd hγ hgap hγs HR' Hsmall'
      (h / 2) θ D (by positivity) hθ hD
  exact exclude r hr hrD hr1 X μ B w ω F HF HN

/-- The actual fine-slope collision family is also excluded. -/
theorem collision_exclusion_of_ABC {s d γ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s) (hγ : 0 < γ)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2)
    (HR : Submission.Lib.BR3TwoSided.Rate s d ((d + s) / 2 - γ))
    (hABC : Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC) :
    ¬ Submission.Lib.BR3TwoSided.CollisionFamily s d ((d + s) / 2 - γ) := by
  intro HC
  apply small_slope_exclusion_of_ABC hs hs1 hd hγ hgap hγs HR hABC
  exact Submission.Lib.BR3TwoSided.smallSlope_of_collisionFamily
    hs.le (by linarith) (by linarith) (by linarith) HC

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs
