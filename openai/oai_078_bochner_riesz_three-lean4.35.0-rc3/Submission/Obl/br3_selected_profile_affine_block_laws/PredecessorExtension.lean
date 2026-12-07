/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PredecessorExtension.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RootPredecessor

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

abbrev IncomingRootLabel {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N) :=
  Sigma (fun q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c => Fin (O q).k)

noncomputable def incomingCoarseKernel {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
    (base : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (d : IncomingRootLabel F N O) : ℝ :=
  if base.2 = d.1 then coarseMass F N d.1 * (O d.1).q base.1 d.2 else 0

theorem incomingCoarseKernel_nonneg {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
    (base : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (d : IncomingRootLabel F N O) : 0 ≤ incomingCoarseKernel F N O base d := by
  unfold incomingCoarseKernel
  split_ifs
  · exact mul_nonneg (coarseMass_nonneg F N d.1) ((O d.1).nonneg base.1 d.2)
  · rfl

theorem incomingCoarseKernel_row {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
    (base : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :
    (∑ d, incomingCoarseKernel F N O base d) =
      fiberMass (Function.uncurry F.p)
        (fun ω => (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω)) base := by
  classical
  have hrow : (∑ d, incomingCoarseKernel F N O base d) =
      coarseMass F N base.2 * coarseParticleLaw F N base.2 base.1 := by
    unfold incomingCoarseKernel
    rw [Fintype.sum_sigma, sum_eq_single base.2]
    · simp only [ite_true, ← mul_sum, (O _).row]
    · intro q _ hq
      simp only [Ne.symm hq, ite_false, sum_const_zero]
    · simp
  rw [hrow]
  exact congrFun (coarseParticleLaw_joint F N) base

/-- The full old sample (and therefore every later label and the original
time) is kept when an incoming root observation is adjoined. -/
noncomputable def predecessorJointLaw {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N) :
    ((Fin F.n × Fin F.m) × IncomingRootLabel F N O) → ℝ :=
  fun z => adjoinedKernelLaw (Function.uncurry F.p)
    (fun ω => (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω))
    (incomingCoarseKernel F N O) z.1 z.2

theorem predecessorJointLaw_spec {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N) :
    (∀ z, 0 ≤ predecessorJointLaw F N O z) ∧
    (∑ z, predecessorJointLaw F N O z) = 1 ∧
    (∀ ω, (∑ d, predecessorJointLaw F N O (ω, d)) = F.p ω.1 ω.2) ∧
    (∀ base d, (∑ ω, if
        (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω) = base
        then predecessorJointLaw F N O (ω, d) else 0) = incomingCoarseKernel F N O base d) := by
  classical
  obtain ⟨hnonneg, hold, hnew, hfactor, hsupp⟩ := adjoinedKernelLaw_spec
    (Function.uncurry F.p)
    (fun ω => (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω))
    (incomingCoarseKernel F N O) (fun ω => F.nonneg ω.1 ω.2)
    (incomingCoarseKernel_nonneg F N O) (incomingCoarseKernel_row F N O)
  refine ⟨fun z => hnonneg z.1 z.2, ?_, hold, hnew⟩
  rw [Fintype.sum_prod_type]
  simp_rw [predecessorJointLaw, hold]
  rw [Fintype.sum_prod_type]
  exact F.prob

/-- The chosen base has exactly the partition of (particle, coarse time).
It does not carry a later-time observation. -/
theorem predecessor_base_partition {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (ω ω' : Fin F.n × Fin F.m) :
    (ω'.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω') =
        (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω) ↔
      (ω'.1, coarseTimeValue N F.c ω'.2) = (ω.1, coarseTimeValue N F.c ω.2) := by
  constructor
  · intro h
    have hi : ω'.1 = ω.1 := congrArg
      (fun z : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c => z.1) h
    refine Prod.ext hi ?_
    apply Subtype.ext
    exact congrArg (fun z => z.2.val.1) h
  · intro h
    have hi : ω'.1 = ω.1 := congrArg
      (fun z : Fin F.n × CoarseTimeCell N F.c => z.1) h
    exact Prod.ext hi
      (congrArg (coarseObservationDecode N (ρ ^ b) F.V F.A₀ F.c) h)

/-- Marginalizing the retained endpoint label gives exactly the incoming
root mixture used by the concrete predecessor construction. -/
theorem predecessorJointLaw_incoming {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
    (i : Fin F.n) (d : IncomingRootLabel F N O) :
    (∑ j, predecessorJointLaw F N O ((i, j), d)) =
      coarseMass F N d.1 * (O d.1).q i d.2 := by
  classical
  have hh := (predecessorJointLaw_spec F N O).2.2.2 (i, d.1) d
  have heq : (∑ ω, if
      (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω) = (i, d.1)
      then predecessorJointLaw F N O (ω, d) else 0) =
      ∑ j, predecessorJointLaw F N O ((i, j), d) := by
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · apply sum_congr rfl
      intro j _
      by_cases h : coarseObservation N (ρ ^ b) F.V F.A₀ F.c (i, j) = d.1
      · simp only [h, ite_true]
      · simp only [Prod.mk.injEq, true_and, h, ite_false]
        simp only [predecessorJointLaw, adjoinedKernelLaw, incomingCoarseKernel,
          h, ite_false, zero_div, mul_zero]
    · intro k _ hki
      simp only [Prod.mk.injEq, hki, false_and, ite_false, sum_const_zero]
    · simp
  rw [heq] at hh
  simpa only [incomingCoarseKernel, ite_true] using hh

theorem predecessorJointLaw_factorization {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
    {S : Type*} [DecidableEq S] (X : Fin F.n × Fin F.m → S)
    (s : S) (base : Fin F.n × CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (d : IncomingRootLabel F N O) :
    (∑ ω, if X ω = s ∧
        (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω) = base
        then predecessorJointLaw F N O (ω, d) else 0) *
      fiberMass (Function.uncurry F.p)
        (fun ω => (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω)) base =
    (∑ ω, if X ω = s ∧
        (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω) = base
        then F.p ω.1 ω.2 else 0) * incomingCoarseKernel F N O base d :=
  adjoinedKernelLaw_factorization (Function.uncurry F.p)
    (fun ω => (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω))
    (incomingCoarseKernel F N O) (fun ω => F.nonneg ω.1 ω.2)
    (incomingCoarseKernel_nonneg F N O) (incomingCoarseKernel_row F N O) X s base d

end Submission.Obl.br3_selected_profile_affine_block_laws
