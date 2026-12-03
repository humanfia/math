/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CriticalStart.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LevelBounds
import Submission.Lib.BR3RootSupremum
import Submission.Obl.br3_finite_cap_regularization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open Submission.Lib.BR3CapRoot Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum

/-- The finite starting systems carry actual stochastic root observations
on the same particle marginals, at the same precisions as the critical tests. -/
structure SaturatedCriticalInput (γ β m : ℝ) extends CriticalInput γ β m where
  root : ∀ l, RootObservation (seq.ρ l) γ (1 + seq.a l)
    (seq.data l).μ (seq.data l).V (seq.data l).A₀
  root_tendsto : Tendsto (fun l => (root l).score) atTop (𝓝 τ)

theorem exists_saturated_critical_input {γ β m : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : FiniteBound γ β m)
    (Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    Nonempty (SaturatedCriticalInput γ β m) := by
  obtain ⟨F⟩ := exists_critical_input hm Hbase Hcritical Hbelow
  obtain ⟨O, hgap⟩ := exists_saturated_root_observations
    Submission.br3_finite_cap_regularization hγ.le hγ1.le hm.le Hbase
    F.seq.data F.seq.precision_pos F.seq.precision_lt_one F.seq.precision_tendsto
    (fun l => (F.seq.aspect_pos l).le) F.seq.aspect_le F.seq.excess_tendsto
  refine ⟨{ F with root := O, root_tendsto := ?_ }⟩
  have htend := F.level_tendsto.sub hgap
  simp only [sub_zero] at htend
  convert htend using 1
  ext l
  ring

theorem SaturatedCriticalInput.transport_score_tendsto {γ β m : ℝ}
    (F : SaturatedCriticalInput γ β m) :
    Tendsto (fun l => capScore γ (F.seq.ρ l) (F.seq.a l)
      (F.seq.data l).c (F.seq.data l).p) atTop (𝓝 (β + F.τ)) := by
  have heq : (fun l => capScore γ (F.seq.ρ l) (F.seq.a l)
      (F.seq.data l).c (F.seq.data l).p) =
      (fun l => (F.seq.data l).excess + (F.seq.data l).h) :=
    funext fun l => capScore_eq_excess (F.seq.data l)
  rw [heq]
  exact F.seq.excess_tendsto.add F.level_tendsto

end Submission.Obl.br3_selected_profile_affine_block_laws
