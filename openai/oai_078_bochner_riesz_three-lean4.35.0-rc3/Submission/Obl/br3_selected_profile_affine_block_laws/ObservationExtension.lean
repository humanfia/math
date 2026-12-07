/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationExtension.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.PredecessorExtension

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem observationScore_push {Ω Ψ T J C : Type*} [Fintype Ω] [Fintype Ψ]
    [DecidableEq Ψ] [DecidableEq T] [DecidableEq J] [DecidableEq C]
    (p : Ω → ℝ) (f : Ω → Ψ) (particle : Ψ → T) (label : Ψ → J)
    (time : Ψ → C) (weight : Ψ → ℝ) (ell : ℝ) :
    observationScore (Obs.push p f) particle label time weight ell =
      observationScore p (fun ω => particle (f ω)) (fun ω => label (f ω))
        (fun ω => time (f ω)) (fun ω => weight (f ω)) ell := by
  unfold observationScore
  rw [Obs.score_push]
  unfold Obs.push
  rw [sum_fiberMass_mul_all]

namespace ApertureObservation

variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ] {n : ℕ}
  {ρ t L : ℝ} {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- Retain an observation when the whole sample is extended by a kernel. -/
def pullback (F : ApertureObservation ρ t L p particle V A)
    (q : Ψ → ℝ) (f : Ψ → Ω) (hsupport : ∀ ω, 0 < q ω → 0 < p (f ω)) :
    ApertureObservation ρ t L q (fun ω => particle (f ω)) V A where
  k := F.k
  label := fun ω => F.label (f ω)
  b := F.b
  a := F.a
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  norm := F.norm
  shape := F.shape
  sep := F.sep
  compat := fun ω hω => F.compat (f ω) (hsupport ω hω)

theorem pullback_score [DecidableEq Ω] (F : ApertureObservation ρ t L p particle V A)
    (q : Ψ → ℝ) (f : Ψ → Ω) (hsupport : ∀ ω, 0 < q ω → 0 < p (f ω))
    (hpush : Obs.push q f = p) (γ : ℝ) :
    (F.pullback q f hsupport).score γ = F.score γ := by
  have hh := observationScore_push q f particle F.label (fun ω => F.c (F.label ω))
    (fun ω => apertureWeight γ (F.b (F.label ω)) (F.a (F.label ω))) (Real.log (1 / ρ))
  rw [hpush] at hh
  exact hh.symm

end ApertureObservation

section WholeLaw

variable {Ω : Type*} [Fintype Ω] {γ ρ t L b a : ℝ}
  (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
  (p : Ω → ℝ) (f : Ω → Fin F.n × Fin F.m)

noncomputable def wholePredecessorBase (ω : Ω) :
    Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c :=
  ((f ω).1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c (f ω))

/-- The incoming root kernel is adjoined to the ENTIRE current sample,
using precisely its original particle/coarse-time partition. -/
noncomputable def wholePredecessorLaw : (Ω × IncomingRootLabel F N O) → ℝ := fun z =>
  adjoinedKernelLaw p (wholePredecessorBase F N f) (incomingCoarseKernel F N O) z.1 z.2

theorem wholePredecessorKernel_row
    (hpush : Obs.push p f = Function.uncurry F.p)
    (base : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :
    (∑ d, incomingCoarseKernel F N O base d) = fiberMass p (wholePredecessorBase F N f) base := by
  classical
  rw [incomingCoarseKernel_row, ← hpush, Obs.fiberMass_push]
  rfl

theorem wholePredecessorLaw_spec (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p) :
    (∀ z, 0 ≤ wholePredecessorLaw F N O p f z) ∧
    (∑ z, wholePredecessorLaw F N O p f z) = 1 ∧
    (∀ ω, (∑ d, wholePredecessorLaw F N O p f (ω, d)) = p ω) ∧
    (∀ base d, (∑ ω, if wholePredecessorBase F N f ω = base
      then wholePredecessorLaw F N O p f (ω, d) else 0) = incomingCoarseKernel F N O base d) ∧
    (∀ z, 0 < wholePredecessorLaw F N O p f z → 0 < p z.1 ∧
      0 < incomingCoarseKernel F N O (wholePredecessorBase F N f z.1) z.2) := by
  classical
  obtain ⟨hnonneg, hold, hnew, hfactor, hsupp⟩ := adjoinedKernelLaw_spec p
    (wholePredecessorBase F N f) (incomingCoarseKernel F N O) hp
    (incomingCoarseKernel_nonneg F N O) (wholePredecessorKernel_row F N O p f hpush)
  refine ⟨fun z => hnonneg z.1 z.2, ?_, hold, hnew, fun z => hsupp z.1 z.2⟩
  rw [Fintype.sum_prod_type]
  simp_rw [wholePredecessorLaw, hold]
  exact hp1

theorem wholePredecessorLaw_push_old [DecidableEq Ω]
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p) :
    Obs.push (wholePredecessorLaw F N O p f) Prod.fst = p := by
  classical
  funext ω
  unfold Obs.push fiberMass
  rw [Fintype.sum_prod_type, sum_eq_single ω]
  · simp only [ite_true]
    exact (wholePredecessorLaw_spec F N O p f hp hp1 hpush).2.2.1 ω
  · intro x _ hx
    simp [hx]
  · simp

/-- The precise conditional factorization holds for EVERY retained
observable of the entire old sample. -/
theorem wholePredecessorLaw_factorization {S : Type*} [DecidableEq S]
    (hp : ∀ ω, 0 ≤ p ω) (hpush : Obs.push p f = Function.uncurry F.p)
    (X : Ω → S) (s : S)
    (base : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) (d : IncomingRootLabel F N O) :
    (∑ ω, if X ω = s ∧ wholePredecessorBase F N f ω = base
      then wholePredecessorLaw F N O p f (ω, d) else 0) *
      fiberMass p (wholePredecessorBase F N f) base =
    (∑ ω, if X ω = s ∧ wholePredecessorBase F N f ω = base then p ω else 0) *
      incomingCoarseKernel F N O base d :=
  adjoinedKernelLaw_factorization p (wholePredecessorBase F N f) (incomingCoarseKernel F N O)
    hp (incomingCoarseKernel_nonneg F N O) (wholePredecessorKernel_row F N O p f hpush) X s base d

/-- All actual incoming particle/label marginals match the composed root
mixture, while the old sample may carry arbitrarily many retained labels. -/
theorem wholePredecessorLaw_incoming (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p) (i : Fin F.n) (d : IncomingRootLabel F N O) :
    (∑ ω, if (f ω).1 = i then wholePredecessorLaw F N O p f (ω, d) else 0) =
      coarseMass F N d.1 * (O d.1).q i d.2 := by
  classical
  have hh := (wholePredecessorLaw_spec F N O p f hp hp1 hpush).2.2.2.1 (i, d.1) d
  have heq : (∑ ω, if wholePredecessorBase F N f ω = (i, d.1)
      then wholePredecessorLaw F N O p f (ω, d) else 0) =
      ∑ ω, if (f ω).1 = i then wholePredecessorLaw F N O p f (ω, d) else 0 := by
    apply sum_congr rfl
    intro ω _
    by_cases hi : (f ω).1 = i
    · by_cases hc : coarseObservation N (ρ ^ b) F.V F.A₀ F.c (f ω) = d.1
      · simp only [wholePredecessorBase, hi, hc, ite_true]
      · simp only [wholePredecessorBase, Prod.mk.injEq, hi, true_and, hc, ite_false, ite_true]
        simp only [wholePredecessorLaw, adjoinedKernelLaw, wholePredecessorBase,
          incomingCoarseKernel, hc, ite_false, zero_div, mul_zero]
    · simp only [wholePredecessorBase, Prod.mk.injEq, hi, false_and, ite_false]
  rw [heq] at hh
  simpa only [incomingCoarseKernel, ite_true] using hh

theorem wholePredecessorLaw_push_incoming
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p) :
    Obs.push (wholePredecessorLaw F N O p f)
      (fun z => ((f z.1).1, Fintype.equivFin (IncomingRootLabel F N O) z.2)) =
      Function.uncurry (coarseRootPredecessor F hρ hρ1 hb N hnorm O).p := by
  classical
  funext x
  rcases x with ⟨i, l⟩
  let E := Fintype.equivFin (IncomingRootLabel F N O)
  unfold Obs.push fiberMass
  rw [Fintype.sum_prod_type, sum_comm, sum_eq_single (E.symm l)]
  · simp only [E, Equiv.apply_symm_apply, Prod.mk.injEq, and_true]
    exact wholePredecessorLaw_incoming F N O p f hp hp1 hpush i (E.symm l)
  · intro d _ hd
    have hdl : E d ≠ l := by
      intro hh
      apply hd
      exact E.injective (hh.trans (E.apply_symm_apply l).symm)
    dsimp only [E] at hdl
    simp only [Prod.mk.injEq, hdl, and_false, ite_false, sum_const_zero]
  · simp

noncomputable def wholePredecessorObservation
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p) :
    ApertureObservation ρ (dyadicTimeDepth ρ N) L (wholePredecessorLaw F N O p f)
      (fun z => (f z.1).1) F.V F.A₀ := by
  classical
  exact {
    k := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).m
    label := fun z => Fintype.equivFin (IncomingRootLabel F N O) z.2
    b := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).b
    a := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).a
    c := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).c
    r := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).r
    z := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).z
    w := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).w
    norm := hnorm
    shape := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).shape
    sep := (coarseRootPredecessor F hρ hρ1 hb N hnorm O).sep
    compat := by
      intro z hz
      have hnonneg := (wholePredecessorLaw_spec F N O p f hp hp1 hpush).1
      have hh := hz.trans_le (le_fiberMass (wholePredecessorLaw F N O p f)
        (fun z => ((f z.1).1, Fintype.equivFin (IncomingRootLabel F N O) z.2)) hnonneg z)
      change 0 < Obs.push (wholePredecessorLaw F N O p f)
        (fun z => ((f z.1).1, Fintype.equivFin (IncomingRootLabel F N O) z.2))
        ((f z.1).1, Fintype.equivFin (IncomingRootLabel F N O) z.2) at hh
      rw [wholePredecessorLaw_push_incoming F N O p f hρ hρ1 hb hnorm hp hp1 hpush] at hh
      exact (coarseRootPredecessor F hρ hρ1 hb N hnorm O).compat _ _ hh
  }

/-- The incoming observation on the full extended law has exactly the
score of the concrete predecessor, with no loss from the retained labels. -/
theorem wholePredecessorObservation_score
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p) :
    (wholePredecessorObservation F N O p f hρ hρ1 hb hnorm hp hp1 hpush).score γ =
      (coarseRootPredecessor F hρ hρ1 hb N hnorm O).score γ := by
  classical
  let G := coarseRootPredecessor F hρ hρ1 hb N hnorm O
  have hh := observationScore_push (wholePredecessorLaw F N O p f)
    (fun z => ((f z.1).1, Fintype.equivFin (IncomingRootLabel F N O) z.2))
    Prod.fst Prod.snd (fun z => G.c z.2)
    (fun z => apertureWeight γ (G.b z.2) (G.a z.2)) (Real.log (1 / ρ))
  rw [wholePredecessorLaw_push_incoming F N O p f hρ hρ1 hb hnorm hp hp1 hpush] at hh
  rw [ApertureData.score_eq_observationScore]
  exact hh.symm

end WholeLaw
end Submission.Obl.br3_selected_profile_affine_block_laws
