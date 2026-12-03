/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshBackward.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshBackward.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshIncoming
import Submission.Obl.br3_selected_profile_affine_block_laws.BackwardStep

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh MeshIncoming

/-- Construct the next earlier mesh observation from actual conditional
root near-maximizers. This supplies every reference law, including its
original time-prefix base, and every geometric nesting bound. -/
theorem uniform_mesh_incoming {I : Type} [Fintype I] {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min ρ₀ 1 →
      ∀ (n m : ℕ) (V A : Fin n → ℂ) (c : Fin m → ℝ)
        (p₀ : (Fin n × Fin m) → ℝ) (stages : I → Option ℕ) (L : ℝ), L ≤ K →
      ∀ (M : FiniteApertureMesh γ ρ L V A c p₀ stages) (i₀ : I) (N : ℕ),
      (∀ i, StageLT (some N) (stages i)) →
      (∀ i, i₀ = i ∨ StageLT (stages i₀) (stages i)) →
      0 < dyadicTimeDepth ρ N → τ ≤ stageDuration ρ (stages i₀) - dyadicTimeDepth ρ N →
      ∃ E : MeshIncoming M N,
        (M.observation i₀).score γ ≤ E.obs.score γ +
          β * (stageDuration ρ (stages i₀) - dyadicTimeDepth ρ N) + 2 * κ +
          Real.log 14641 / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_whole_backward_step hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall n m V A c p₀ stages L hLK M i₀ N hafter hfirst hNt hgap
  classical
  let F := M.observation i₀
  let T := F.obs.schedulingTable M.nonneg M.prob F.b_eq F.a_eq M.cap F.bounds.2.2
  let f := fun ω => ((M.source ω).1, F.obs.label ω)
  have hpush := F.obs.schedulingTable_push M.nonneg M.prob F.b_eq F.a_eq M.cap F.bounds.2.2
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  obtain ⟨O, hq, hq1, hold, hcap, hscore, hnest, htime⟩ :=
    Hρ ρ hρ hsmall M.Ω n M.p (fun ω => (M.source ω).1) V A _ L F.b F.a M.level
      F.obs M.nonneg M.prob F.b_eq F.a_eq M.cap F.bounds.2.2 hLK F.bounds.1 F.bounds.2.1 N hgap
  let q := wholePredecessorLaw T N O M.p f
  let G := (incomingObservation T N O M.p f M.nonneg M.prob hpush hρ hρ1
    F.bounds.1 F.obs.norm).extendHorizon F.bounds.2.2
  have hsupport (z : M.Ω × IncomingRootLabel T N O) (hz : 0 < q z) : 0 < M.p z.1 := by
    have hh : 0 < Obs.push q Prod.fst z.1 := hz.trans_le (le_fiberMass q Prod.fst hq z)
    exact hh.trans_eq (congrFun hold z.1)
  have hanchor (i : I) : (M.observation i).b ≤ F.b ∧ F.a + stageDuration ρ (stages i₀) ≤
      (M.observation i).a + stageDuration ρ (stages i) := by
    rcases hfirst i with hi | hi
    · subst i
      exact ⟨le_rfl, le_rfl⟩
    · exact M.nesting i₀ i hi
  let R (i : I) := wholePredecessorReference T N O M.p f M.nonneg M.prob hpush
    (fun ω => c (M.source ω).2) (stages i₀) (StageLT.prefix (hafter i₀))
    (fun ω hω => M.clock i₀ ω hω) (M.observation i).obs.label
  let E : MeshIncoming M N := {
    D := IncomingRootLabel T N O
    q := q
    nonneg := hq
    old_push := hold
    after := hafter
    duration := ⟨hNt, (show dyadicTimeDepth ρ N ≤ stageDuration ρ (stages i₀) by
      linarith [hτ]).trans (M.time_range i₀).2⟩
    obs := G
    b₀ := F.b
    L₀ := F.a + stageDuration ρ (stages i₀)
    b₀_nonneg := F.bounds.1
    min_depth := fun j => (hnest j).1
    max_depth := fun j => (hnest j).2
    anchor := hanchor
    clock := by
      intro z hz
      have hh := htime z hz
      rw [M.clock i₀ z.1 (hsupport z hz)] at hh
      exact hh.trans (dyadicTimeRep_stage (StageLT.prefix (hafter i₀)) (c (M.source z.1).2))
    reference := R
    reference_bound := by
      intro i
      exact M.one_le_density }
  exact ⟨E, hscore⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
