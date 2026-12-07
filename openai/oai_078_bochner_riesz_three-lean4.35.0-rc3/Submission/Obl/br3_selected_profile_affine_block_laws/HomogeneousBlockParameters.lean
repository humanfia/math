/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousBlockParameters.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousBlockParameters.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.BlockParameterRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarObservationAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousBoundedRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω P : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Fintype (P l)]

/-- The original independently selected scalar prefixes give homogeneous
prefixes of the actual signed block parameter, over the same coarse
parent and on the same probability laws. -/
theorem homogeneous_block_parameter (ε : ℕ → ℝ)
    (hε : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l < 1) (hlim : Tendsto ε atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (parent : ∀ l, Ω l → P l) (value parameter : ∀ l, Ω l → ℝ) (origin : ∀ l, P l → ℝ)
    {a b d σ α : ℝ} (hd : 0 ≤ d) (hdb : d ≤ b) (hσ : |σ| = 1)
    (hparameter : ∀ l ω, parameter l ω =
      σ * (scalarDepthRepresentative (ε l) b (value l ω) - origin l (parent l ω)) / (4 * (ε l) ^ a))
    (H : Homogeneous ε p parent (fun l => scalarGridObservation (ε l) d (value l)) α) :
    Homogeneous ε p parent
      (fun l => rawObservationCode (fun ω => (⌊parameter l ω / (ε l) ^ (d - a)⌋ : ℤ))) α := by
  let target := fun l => rawObservationCode (fun ω => (⌊parameter l ω / (ε l) ^ (d - a)⌋ : ℤ))
  let source := fun l => scalarGridObservation (ε l) d (value l)
  apply homogeneous_same_parent_of_bounded_recovery ε hε hε1 hlim p hp hp1 parent target source H
    (C := Real.log 3 + Real.log 17)
  apply Eventually.of_forall
  intro l
  have hraw := block_parameter_prefix_recovery (p l) (hp l) (hp1 l) (parent l) (value l)
    (parameter l) (origin l) (hε l) (hε1 l).le hd hdb hσ (hparameter l)
  have hx (ω ω' : Ω l) : (parent l ω', target l ω') = (parent l ω, target l ω) ↔
      (parent l ω', (⌊parameter l ω' / (ε l) ^ (d - a)⌋ : ℤ)) =
        (parent l ω, (⌊parameter l ω / (ε l) ^ (d - a)⌋ : ℤ)) := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hparent, hcode⟩
      exact ⟨hparent, congrArg Subtype.val hcode⟩
    · rintro ⟨hparent, hcode⟩
      exact ⟨hparent, Subtype.ext hcode⟩
  have hy (ω ω' : Ω l) : (parent l ω', source l ω') = (parent l ω, source l ω) ↔
      (parent l ω', scalarDepthBin (ε l) d (value l ω')) =
        (parent l ω, scalarDepthBin (ε l) d (value l ω)) := by
    simp only [source, Prod.mk.injEq, scalarGridObservation_eq_iff]
  have hf := Obs.condEnt_congr (p l)
    (fun ω => (parent l ω, target l ω))
    (fun ω => (parent l ω, (⌊parameter l ω / (ε l) ^ (d - a)⌋ : ℤ)))
    (fun ω => (parent l ω, source l ω))
    (fun ω => (parent l ω, scalarDepthBin (ε l) d (value l ω))) hx hy
  have hb := Obs.condEnt_congr (p l)
    (fun ω => (parent l ω, source l ω))
    (fun ω => (parent l ω, scalarDepthBin (ε l) d (value l ω)))
    (fun ω => (parent l ω, target l ω))
    (fun ω => (parent l ω, (⌊parameter l ω / (ε l) ^ (d - a)⌋ : ℤ))) hy hx
  dsimp only at hraw
  simp only [obs_condEnt_canonical] at hf hb hraw ⊢
  linarith only [hf, hb, hraw.1, hraw.2]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
