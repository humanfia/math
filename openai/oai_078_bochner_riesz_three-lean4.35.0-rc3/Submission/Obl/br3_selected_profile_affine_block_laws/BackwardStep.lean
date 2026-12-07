/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/BackwardStep.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/BackwardStep.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScheduledPredecessor

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- Use the endpoint's smallest horizon for the backward construction. -/
noncomputable def schedulingTable (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) (hL : a + t ≤ L) :
    ApertureTable γ ρ t (a + t) b a :=
  (F.toConstantTable hp hp1 hb ha hcap).tightenHorizon hL

theorem schedulingTable_score (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) (hL : a + t ≤ L) :
    (F.schedulingTable hp hp1 hb ha hcap hL).score = F.score γ :=
  F.toConstantTable_score hp hp1 hb ha hcap

theorem schedulingTable_push (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) (hL : a + t ≤ L) :
    Obs.push p (fun ω => (particle ω, F.label ω)) =
      Function.uncurry (F.schedulingTable hp hp1 hb ha hcap hL).p := rfl

end ApertureObservation

/-- One universal precision cutoff constructs predecessors on the entire
retained sample. No bound on the old sample or any label alphabet enters
the cutoff. The endpoint uses its smallest horizon, so the new depths nest. -/
theorem uniform_whole_backward_step {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (n : ℕ) (p : Ω → ℝ) (particle : Ω → Fin n)
        (V A : Fin n → ℂ) (t L b a h : ℝ),
      ∀ (F : ApertureObservation ρ t L p particle V A)
        (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
        (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
        (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h),
      ∀ (hL : a + t ≤ L), L ≤ K → ∀ (hb0 : 0 ≤ b), b ≤ a → ∀ N : ℕ,
      τ ≤ t - dyadicTimeDepth ρ N →
      let T := F.schedulingTable hp hp1 hb ha hcap hL
      ∃ O : CoarseRootFamily T N,
        let f := fun ω => (particle ω, F.label ω)
        let q := wholePredecessorLaw T N O p f
        let G := (incomingObservation T N O p f hp hp1
          (F.schedulingTable_push hp hp1 hb ha hcap hL) hρ
          (hsmall.trans_le (min_le_right _ _)) hb0 F.norm).extendHorizon hL
        (∀ z, 0 ≤ q z) ∧ (∑ z, q z) = 1 ∧ Obs.push q Prod.fst = p ∧
        CapMassBound ρ γ L (fiberMass q (fun z => particle z.1)) V A h ∧
        F.score γ ≤ G.score γ + β * (t - dyadicTimeDepth ρ N) + 2 * κ +
          Real.log 14641 / Real.log (1 / ρ) ∧
        (∀ j, b ≤ G.b j ∧ G.a j + dyadicTimeDepth ρ N ≤ a + t) ∧
        (∀ z, 0 < q z → G.c (G.label z) = dyadicTimeRep N (F.c (F.label z.1))) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_exists_root_predecessor hγ hγ1 hτ hτK hκ hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall Ω _ _ n p particle V A t L b a h F hp hp1 hb ha hcap hL hLK hb0 hba N htime
  classical
  let T := F.schedulingTable hp hp1 hb ha hcap hL
  let f := fun ω => (particle ω, F.label ω)
  have hpush := F.schedulingTable_push hp hp1 hb ha hcap hL
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  obtain ⟨O, hO⟩ := Hρ ρ hρ hsmall t (a + t) b a hb0 hba le_rfl
    (hL.trans hLK) T N htime F.norm
  refine ⟨O, ?_⟩
  let q := wholePredecessorLaw T N O p f
  let G₀ := incomingObservation T N O p f hp hp1 hpush hρ hρ1 hb0 F.norm
  let G := G₀.extendHorizon hL
  have hspec := wholePredecessorLaw_spec T N O p f hp hp1 hpush
  have hold : Obs.push q Prod.fst = p :=
    wholePredecessorLaw_push_old T N O p f hp hp1 hpush
  have hparticle : fiberMass q (fun z => particle z.1) = fiberMass p particle := by
    funext i
    have hh := Obs.fiberMass_push q Prod.fst particle i
    rw [hold] at hh
    exact hh.symm
  have hcap' : CapMassBound ρ γ L (fiberMass q (fun z => particle z.1)) V A h := by
    rw [hparticle]
    exact hcap
  refine ⟨hspec.1, hspec.2.1, hold, hcap', ?_, ?_, ?_⟩
  · have hscore := F.schedulingTable_score hp hp1 hb ha hcap hL
    have hnew := incomingObservation_score T N O p f hp hp1 hpush hρ hρ1 hb0 F.norm
    change F.score γ ≤ G₀.score γ + β * (t - dyadicTimeDepth ρ N) + 2 * κ +
      Real.log 14641 / Real.log (1 / ρ)
    rw [hnew, ← hscore]
    convert hO using 1 <;> ring
  · intro j
    exact ⟨incomingObservation_min_depth T N O p f hp hp1 hpush hρ hρ1 hb0 F.norm j,
      (G₀.shape j).2.2.1⟩
  · intro z hz
    exact incomingObservation_time T N O p f hp hp1 hpush hρ hρ1 hb0 F.norm z hz

end Submission.Obl.br3_selected_profile_affine_block_laws
