/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticAffineCapacity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineCapacity
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalAmbient

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Filter Topology Set AnalyticCertificate
open Submission.Lib.BR3CharacteristicTools

/-- The actual ambient coordinate bounds control EVERY inward affine
tuple. This uses the sequential boundary-capacity theorem, and applies
equally to the distinct and grouped clock presentations. -/
theorem AmbientPresentation.certRate_mem_Icc
    {m τ : ℝ} {g : (Fin 5 → ℝ) → ℝ} (P : AmbientPresentation m g τ)
    {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (0 : ℝ) 1)
    {a : Fin P.σ.n → ℝ} {D : ℝ} (H : IsBlowup P.σ P.f (P.σ.plane q) a D) :
    ∀ j, P.σ.certRate a j ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h, hpos, hlim, hblow⟩ := H
  have hinc : ∀ z j t, z ∈ depthDomain P.σ.c P.σ.E → 0 ≤ t →
      z + t • Pi.single j 1 ∈ depthDomain P.σ.c P.σ.E →
      0 ≤ P.f (z + t • Pi.single j 1) - P.f z ∧
        P.f (z + t • Pi.single j 1) - P.f z ≤ P.σ.d j * t := P.inc
  have hseq : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in atTop,
      ∀ ξ ∈ depthCone P.σ.c P.σ.E, ‖ξ‖ ≤ R →
        |(P.f (planeMap P.σ.c q + h l • ξ) - P.f (planeMap P.σ.c q)) / h l -
          ((∑ j, a j * ξ j.castSucc) + D * ξ (Fin.last P.σ.n))| ≤ ε := by
    simpa only [planeMap_eq_snoc, ClockSetting.plane, ClockSetting.cone, depthCone] using hblow
  have hcap := frozen_affine_capacity P.σ.c P.σ.mono P.σ.E P.σ.E_lt P.σ.d P.f
    hinc q hq h hpos hlim a D hseq
  intro j
  constructor
  · exact mul_nonneg (P.σ.weight_nonneg j) (hcap.1 (P.σ.ι j)).1
  · exact (mul_le_mul_of_nonneg_left (hcap.1 (P.σ.ι j)).2
      (P.σ.weight_nonneg j)).trans (P.σ.weight_cap j)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
