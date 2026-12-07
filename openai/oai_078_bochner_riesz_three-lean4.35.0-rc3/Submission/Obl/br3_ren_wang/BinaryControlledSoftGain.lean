import Submission.Obl.br3_ren_wang.SoftProfiles.ActualControlled
import Submission.Obl.br3_ren_wang.SoftProfiles.ActualCore
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledUniform
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge

/-!
Uncapped controlled soft improvements with the exact binary-prefix point
interface. Pencil profiles are arbitrary. The compact version fixes one
set of constants for point dimensions allowed to follow the source.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The actual real-pencil B estimate needed on a point window with a
small upper-profile error. No lower pencil law, sparse cap, or exact
multiscale regularity is assumed. -/
theorem binary_controlled_soft_gain_real {γ s d : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        Submission.Lib.BR3Incidence.Configuration ρ η s d M P T →
        BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-(((d + s) / 2 - γ) + e)) * M ≤ ((P.biUnion T).card : ℝ) := by
  have hdpos : 0 < d := by linarith only [hs, hγ, hgap]
  obtain ⟨eB, heB, hB⟩ := controlled_gain actual_prepared_core hγ hbase s d hs hs1 hd hgap hγs
  have hB' := MI.b_of_bfrozen hB
  obtain ⟨ψ, η, D, c, hψ, hη, hD, hc, hbound⟩ :=
    B.controlled_estimate_real hB' hs (by linarith only [hs1]) hdpos
      (by linarith only [hs, hd]) (show 0 < eB / 2 by positivity)
  refine ⟨eB / 2, ψ, η, D, c, by positivity, hψ, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P M T hM cfg hprefix
  have hh := hbound ρ hρ hρD hρ1 P M T hM cfg hprefix
  have heq : -(((d + s) / 2 - γ) + eB) + eB / 2 =
      -(((d + s) / 2 - γ) + eB / 2) := by ring
  simpa only [heq] using hh

/-- One gain, prefix allowance, tolerance, cutoff and coefficient work
for every point dimension in a fixed closed interior interval. There is
no block-length parameter in either the constants or the hypotheses. -/
theorem uniform_binary_controlled_soft_gain {γ s lo hi : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hγs : γ ≤ s / 2)
    (hlo : s + 2 * γ < lo) (hlohi : lo ≤ hi) (hhi : hi < 2 - s) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ d ∈ Set.Icc lo hi,
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  have hlo0 : 0 < lo := by linarith only [hs, hγ, hlo]
  have hgain (d : ℝ) (hd : d ∈ Set.Icc lo hi) :
      ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e) := by
    obtain ⟨e, he, hB⟩ := controlled_gain actual_prepared_core hγ hbase s d hs hs1
      (hd.2.trans_lt hhi) (by linarith only [hlo, hd.1]) hγs
    exact ⟨e, he, MI.b_of_bfrozen hB⟩
  obtain ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, hbound⟩ :=
    uniform_controlledB_on_interval hs (by linarith only [hs1]) hlo0 hlohi
      (by linarith only [hhi, hs]) hgain
  exact ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, hbound⟩

end Submission.Obl.br3_ren_wang.SoftProfiles
