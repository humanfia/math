/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/BlowupConeLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/BlowupConeLimits.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticBasic
import Submission.Lib.BR3CharacteristicTools.Geometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open Finset Filter Topology Set

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

/-- Adding a nonnegative cone displacement to the characteristic plane
only requires checking its new label time. -/
theorem plane_add_smul_mem_domain_iff (q : ℝ × ℝ) {ξ : Fin (σ.n + 1) → ℝ}
    (hξ : ξ ∈ σ.cone) {t : ℝ} (ht : 0 ≤ t) :
    σ.plane q + t • ξ ∈ σ.domain ↔
      q.2 + t * ξ (Fin.last σ.n) ∈ Ioo (0 : ℝ) 1 := by
  have hh := Submission.Lib.BR3CharacteristicTools.planeMap_add_smul_mem_depthDomain_iff
    σ.c σ.E q hξ ht
  simpa only [Submission.Lib.BR3CharacteristicTools.planeMap_eq_snoc,
    ClockSetting.plane, ClockSetting.domain, ClockSetting.cone,
    Submission.Lib.BR3CharacteristicTools.depthDomain,
    Submission.Lib.BR3CharacteristicTools.depthCone] using hh

end ClockSetting

/-- All fixed cone directions share the original blow-up scale sequence.
Differences of two inward offsets therefore have their affine limit even
when their difference is itself outside the cone. -/
theorem IsBlowup.exists_increment_limits {m : ℝ} {σ : ClockSetting m}
    {f : (Fin (σ.n + 1) → ℝ) → ℝ} {z : Fin (σ.n + 1) → ℝ}
    {a : Fin σ.n → ℝ} {D : ℝ} (H : IsBlowup σ f z a D) :
    ∃ h : ℕ → ℝ, (∀ l, 0 < h l) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ ξ η : Fin (σ.n + 1) → ℝ, ξ ∈ σ.cone → η ∈ σ.cone →
        Tendsto (fun l => (f (z + h l • ξ) - f (z + h l • η)) / h l) atTop
          (𝓝 (((∑ j, a j * ξ j.castSucc) + D * ξ (Fin.last σ.n)) -
            ((∑ j, a j * η j.castSucc) + D * η (Fin.last σ.n)))) := by
  obtain ⟨h, hpos, hlim, hblow⟩ := H
  have hpoint (ξ : Fin (σ.n + 1) → ℝ) (hξ : ξ ∈ σ.cone) :
      Tendsto (fun l => (f (z + h l • ξ) - f z) / h l) atTop
        (𝓝 ((∑ j, a j * ξ j.castSucc) + D * ξ (Fin.last σ.n))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hblow (‖ξ‖ + 1) (ε / 2) (by positivity) (half_pos hε)] with l hl
    have hh := hl ξ hξ (by linarith only [norm_nonneg ξ] : ‖ξ‖ ≤ ‖ξ‖ + 1)
    rw [Real.dist_eq]
    exact hh.trans_lt (half_lt_self hε)
  refine ⟨h, hpos, hlim, ?_⟩
  intro ξ η hξ hη
  apply ((hpoint ξ hξ).sub (hpoint η hη)).congr
  intro l
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
