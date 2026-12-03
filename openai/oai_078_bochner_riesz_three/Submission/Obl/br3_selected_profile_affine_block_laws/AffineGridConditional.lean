/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/AffineGridConditional.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AffineGridConditional.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Lib.BR3SpatialTrees
import Submission.Obl.br3_selected_profile_affine_block_laws.TupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3SpatialTrees (affineGrid signed_affineGrid_cell_image_card)
open scoped Classical

variable {Ω P X Y : Type*} [Fintype Ω] [DecidableEq P] [DecidableEq X] [DecidableEq Y]

/-- A shared exact parent is already known on both sides of recovery. -/
theorem obs_condEnt_shared_first_eq (p : Ω → ℝ) (parent : Ω → P) (x : Ω → X) (y : Ω → Y) :
    Obs.condEnt p (fun ω => (parent ω, x ω)) (fun ω => (parent ω, y ω)) =
      Obs.condEnt p x (fun ω => (parent ω, y ω)) := by
  unfold Obs.condEnt
  congr 1
  apply Obs.ent_congr
  intro ω ω'
  simp only [Prod.mk.injEq]
  tauto

omit [DecidableEq X] [DecidableEq Y] in
/-- Two signed affine grids recover one another with a cost controlled
only by their scale ratio. Both translations may depend on an arbitrary
known parent; its alphabet size and entropy are not charged. -/
theorem signed_affineGrid_condEnt_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (parent : Ω → P) (x : Ω → ℝ)
    {u s : ℝ} (hu : u ≠ 0) (v t : P → ℝ) (M : ℕ) (hscale : |s| ≤ M * |u|) :
    Obs.condEnt p (fun ω => affineGrid s (t (parent ω)) (x ω))
      (fun ω => (parent ω, affineGrid u (v (parent ω)) (x ω))) ≤ Real.log (2 * M + 1 : ℕ) := by
  have hcard (ω : Ω) (_hω : 0 < p ω) :
      (((univ.filter fun ω' => 0 < p ω' ∧
        (parent ω', affineGrid u (v (parent ω')) (x ω')) =
          (parent ω, affineGrid u (v (parent ω)) (x ω))).image
        (fun ω' => affineGrid s (t (parent ω')) (x ω'))).card : ℝ) ≤ (2 * M + 1 : ℕ) := by
    let F := univ.filter fun ω' => 0 < p ω' ∧
      (parent ω', affineGrid u (v (parent ω')) (x ω')) =
        (parent ω, affineGrid u (v (parent ω)) (x ω))
    let U := F.image x
    have hU (z : ℝ) (hz : z ∈ U) : affineGrid u (v (parent ω)) z =
        affineGrid u (v (parent ω)) (x ω) := by
      obtain ⟨ω', hω', rfl⟩ := mem_image.mp hz
      have hh := (mem_filter.mp hω').2.2
      have hpar : parent ω' = parent ω := congrArg Prod.fst hh
      have hgrid : affineGrid u (v (parent ω')) (x ω') =
          affineGrid u (v (parent ω)) (x ω) := congrArg Prod.snd hh
      simpa only [hpar] using hgrid
    have hsub : F.image (fun ω' => affineGrid s (t (parent ω')) (x ω')) ⊆
        U.image (affineGrid s (t (parent ω))) := by
      intro z hz
      obtain ⟨ω', hω', rfl⟩ := mem_image.mp hz
      have hpar : parent ω' = parent ω := congrArg Prod.fst (mem_filter.mp hω').2.2
      exact mem_image.mpr ⟨x ω', mem_image_of_mem x hω', by rw [hpar]⟩
    have hcap := signed_affineGrid_cell_image_card U (u := u) (v := v (parent ω))
      (s := s) (t := t (parent ω)) hu M hscale _ hU
    exact_mod_cast (card_le_card hsub).trans hcap
  have hh := Obs.condEnt_le_log_of_card hp
    (fun ω => affineGrid s (t (parent ω)) (x ω))
    (fun ω => (parent ω, affineGrid u (v (parent ω)) (x ω))) hcard
  simpa only [hp1, mul_one] using hh

omit [DecidableEq X] [DecidableEq Y] in
theorem signed_affineGrid_joint_recovery_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (parent : Ω → P) (x : Ω → ℝ)
    {u s : ℝ} (hu : u ≠ 0) (v t : P → ℝ) (M : ℕ) (hscale : |s| ≤ M * |u|) :
    Obs.condEnt p (fun ω => (parent ω, affineGrid s (t (parent ω)) (x ω)))
      (fun ω => (parent ω, affineGrid u (v (parent ω)) (x ω))) ≤ Real.log (2 * M + 1 : ℕ) := by
  rw [obs_condEnt_shared_first_eq]
  exact signed_affineGrid_condEnt_le p hp hp1 parent x hu v t M hscale

end Submission.Obl.br3_selected_profile_affine_block_laws
