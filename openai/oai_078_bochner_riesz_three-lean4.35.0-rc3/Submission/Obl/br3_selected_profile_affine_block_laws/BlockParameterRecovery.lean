/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/BlockParameterRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/BlockParameterRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineGridConditional
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarRepresentatives

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3SpatialTrees (affineGrid)
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [DecidableEq P]

/-- An actual block parameter is a signed rescaling of a refined scalar
representative about an origin known to the coarse parent. Its prefix
and the original scalar prefix have bounded two-way joint recovery,
uniformly over all original labels and every current probability law. -/
theorem block_parameter_prefix_recovery
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (value parameter : Ω → ℝ) (origin : P → ℝ)
    {ε a b d σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ d) (hdb : d ≤ b)
    (hσ : |σ| = 1)
    (hparameter : ∀ ω, parameter ω =
      σ * (scalarDepthRepresentative ε b (value ω) - origin (parent ω)) / (4 * ε ^ a)) :
    let δ := ε ^ (d - a)
    Obs.condEnt p (fun ω => (parent ω, (⌊parameter ω / δ⌋ : ℤ)))
        (fun ω => (parent ω, scalarDepthBin ε d (value ω))) ≤ Real.log 3 ∧
      Obs.condEnt p (fun ω => (parent ω, scalarDepthBin ε d (value ω)))
        (fun ω => (parent ω, (⌊parameter ω / δ⌋ : ℤ))) ≤ Real.log 17 := by
  intro δ
  let u := (2 : ℝ) ^ parameterDepthLevel ε d
  let s := σ / (4 * ε ^ a * δ)
  let x := fun ω => scalarDepthRepresentative ε b (value ω)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
  have hpow : ε ^ a * δ = ε ^ d := by
    dsimp only [δ]
    rw [← Real.rpow_add hε]
    congr 1
    ring
  have hsabs : |s| = ε ^ (-d) / 4 := by
    dsimp only [s]
    rw [abs_div, hσ, abs_of_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hε a)) hδ),
      mul_assoc, hpow, Real.rpow_neg hε.le]
    field_simp [(Real.rpow_pos_of_pos hε d).ne']
  have hs : s ≠ 0 := abs_pos.mp (by rw [hsabs]; positivity)
  have hc := parameterDepthLevel_precision_comparison hε hε1 hd
  have hforwardScale : |s| ≤ (1 : ℕ) * |u| := by
    rw [Nat.cast_one, one_mul, abs_of_pos hu, hsabs]
    change ε ^ (-d) / 4 ≤ (2 : ℝ) ^ parameterDepthLevel ε d
    nlinarith only [hc.1, (Real.rpow_pos_of_pos hε (-d))]
  have hbackScale : |u| ≤ (8 : ℕ) * |s| := by
    rw [Nat.cast_ofNat, abs_of_pos hu, hsabs]
    change (2 : ℝ) ^ parameterDepthLevel ε d ≤ 8 * (ε ^ (-d) / 4)
    nlinarith only [hc.2]
  have horiginal (ω : Ω) : affineGrid u 0 (x ω) = scalarDepthBin ε d (value ω) := by
    dsimp only [affineGrid, u, x]
    rw [add_zero]
    change scalarDepthBin ε d (scalarDepthRepresentative ε b (value ω)) = _
    exact scalarDepthBin_nesting hε hε1 hdb (scalarDepthBin_representative ε b (value ω))
  have hparam (ω : Ω) : affineGrid s (-s * origin (parent ω)) (x ω) =
      (⌊parameter ω / δ⌋ : ℤ) := by
    rw [hparameter ω]
    unfold affineGrid
    apply congrArg Int.floor
    dsimp only [s, x]
    field_simp [(Real.rpow_pos_of_pos hε a).ne', hδ.ne']
    ring
  have hf := signed_affineGrid_joint_recovery_le p hp hp1 parent x hu.ne'
    (fun _ => 0) (fun q => -s * origin q) 1 hforwardScale
  have hb := signed_affineGrid_joint_recovery_le p hp hp1 parent x hs
    (fun q => -s * origin q) (fun _ => 0) 8 hbackScale
  simp only [horiginal, hparam, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hf hb
  exact ⟨hf, hb⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
