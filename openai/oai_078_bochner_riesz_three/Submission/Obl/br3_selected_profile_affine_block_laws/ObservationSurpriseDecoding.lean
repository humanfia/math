/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationSurpriseDecoding.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1f58462985d4b9d2b58c676ecedd552b60e057fd.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationSurpriseDecoding.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open scoped Classical

variable {Ω P Q : Type*} [Fintype Ω] [Fintype P] [DecidableEq Q]

theorem rawObservationSurprise_of_finite [Fintype Q] (ε : ℝ) (p : Ω → ℝ)
    (parent : Ω → P) (child : Ω → Q) (ω : Ω) :
    rawObservationSurprise ε p parent child ω = surprise ε p parent child ω := by
  rw [rawObservationSurprise_eq]
  unfold surprise Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row]
  rfl

/-- An injective decoding of a finite observation preserves its sampled
surprise exactly, even when the decoded alphabet is infinite. -/
theorem rawObservationSurprise_injective_decode {S : Type*} [Fintype S] [DecidableEq S]
    (ε : ℝ) (p : Ω → ℝ) (parent : Ω → P) (code : Ω → S) (decode : S → Q)
    (hinj : Function.Injective decode) (ω : Ω) :
    rawObservationSurprise ε p parent (fun v => decode (code v)) ω = surprise ε p parent code ω := by
  calc
    _ = rawObservationSurprise ε p parent code ω :=
      rawObservationSurprise_congr_partitions ε p parent _ parent code
        (fun _ _ => Iff.rfl) (fun _ _ => hinj.eq_iff) ω
    _ = _ := rawObservationSurprise_of_finite ε p parent code ω

theorem rawObservationSurprise_gridTag {d : ℕ} (ε : ℝ) (p : Ω → ℝ)
    (parent : Ω → P) (grid : Ω → Fin d → ℤ) (ω : Ω) :
    rawObservationSurprise ε p parent grid ω = surprise ε p parent (finiteGridTag grid) ω := by
  exact rawObservationSurprise_injective_decode ε p parent (finiteGridTag grid)
    Subtype.val Subtype.val_injective ω

/-- Scalar real-depth observations in the initial homogeneous family
use the same exact surprise as their raw integer prefix symbols. -/
theorem rawObservationSurprise_scalarGridTag (ε : ℝ) (p : Ω → ℝ)
    (parent : Ω → P) (grid : Ω → ℤ) (ω : Ω) :
    rawObservationSurprise ε p parent grid ω =
      surprise ε p parent (finiteGridTag (fun v (_ : Fin 1) => grid v)) ω := by
  let f := fun v (_ : Fin 1) => grid v
  have hinj : Function.Injective (fun q : (Finset.univ.image f) => q.val 0) := by
    intro a b h
    apply Subtype.ext
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    simpa only [hk] using h
  exact rawObservationSurprise_injective_decode ε p parent (finiteGridTag f)
    (fun q => q.val 0) hinj ω

lemma block_log_precision {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    Real.log (1 / ε ^ h) = h * Real.log (1 / ε) := by
  simp only [one_div, Real.log_inv, Real.log_rpow hε]
  ring

theorem rawObservationSurprise_block_scale {ε : ℝ} (hε : 0 < ε) (h : ℝ)
    (p : Ω → ℝ) (parent : Ω → P) (child : Ω → Q) (ω : Ω) :
    rawObservationSurprise (ε ^ h) p parent child ω = rawObservationSurprise ε p parent child ω / h := by
  rw [rawObservationSurprise_eq, rawObservationSurprise_eq, block_log_precision hε, div_div, mul_comm h]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
