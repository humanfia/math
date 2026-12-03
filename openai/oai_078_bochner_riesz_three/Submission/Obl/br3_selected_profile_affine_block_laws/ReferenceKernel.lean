/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ReferenceKernel.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ReferenceKernel.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/KernelCoherence.lean.
Only the fiber-factorization and dominated-dependence closure is retained;
the zero-information theorem is imported from the accepted library when needed.
-/

import Submission.Lib.BR3RootSupremum.KernelExtension
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3PacketCut.AlignmentEntropy

/-!
The incoming predecessor is sampled over its prescribed base while the entire
old sample is kept. The base may be `(particle, time prefix)` and the old
sample may carry all later stochastic observations. Later restrictions are
charged by their density increase, rather than being resampled again.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.ReferenceKernel

open Finset MeasureTheory
open Submission.Lib.BR3Transport (fiberMass)
open Submission.Lib.BR3RootSupremum

variable {O B D S : Type*} [Fintype O] [Fintype D]

noncomputable def joint [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ) : O × D → ℝ :=
  fun ω => adjoinedKernelLaw p base q ω.1 ω.2

theorem joint_nonneg [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) :
    ∀ ω, 0 ≤ joint p base q ω := by
  intro ω
  exact (adjoinedKernelLaw_spec p base q hp hq hrow).1 ω.1 ω.2

theorem joint_old_marginal [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) (o : O) :
    ∑ d, joint p base q (o, d) = p o :=
  (adjoinedKernelLaw_spec p base q hp hq hrow).2.1 o

theorem joint_sum [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) :
    ∑ ω, joint p base q ω = ∑ o, p o := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun o _ => joint_old_marginal p base q hp hq hrow o

/-- Every statistic of the old sample has exactly its old marginal. -/
theorem joint_old_fiber [DecidableEq B] [DecidableEq S]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b)
    (X : O → S) (s : S) :
    fiberMass (joint p base q) (fun ω => X ω.1) s = fiberMass p X s := by
  classical
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  by_cases h : X o = s
  · simp only [h, ite_true]
    exact joint_old_marginal p base q hp hq hrow o
  · simp only [h, ite_false, sum_const_zero]

/-- The incoming predecessor has the prescribed joint law with its base. -/
theorem joint_new_fiber [DecidableEq B] [DecidableEq D]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) (b : B) (d : D) :
    fiberMass (joint p base q) (fun ω => (ω.2, base ω.1)) (d, b) = q b d := by
  classical
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  convert (adjoinedKernelLaw_spec p base q hp hq hrow).2.2.1 b d using 1
  apply sum_congr rfl
  intro o _
  by_cases h : base o = b
  · simp [Prod.mk.injEq, h, joint]
  · simp [Prod.mk.injEq, h]

/-- Raw fiber factorization for any later label on the old sample and the
new predecessor, over their shared base. It includes zero-mass fibers. -/
theorem joint_factorization [DecidableEq B] [DecidableEq D] [DecidableEq S]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b)
    (X : O → S) (s : S) (b : B) (d : D) :
    fiberMass (joint p base q) (fun ω => (X ω.1, ω.2, base ω.1)) (s, d, b) *
        fiberMass (joint p base q) (fun ω => base ω.1) b =
      fiberMass (joint p base q) (fun ω => (X ω.1, base ω.1)) (s, b) *
        fiberMass (joint p base q) (fun ω => (ω.2, base ω.1)) (d, b) := by
  classical
  rw [joint_old_fiber p base q hp hq hrow base b,
    joint_old_fiber p base q hp hq hrow (fun o => (X o, base o)) (s, b),
    joint_new_fiber p base q hp hq hrow b d]
  have hfiber : fiberMass (joint p base q)
      (fun ω => (X ω.1, ω.2, base ω.1)) (s, d, b) =
      ∑ o, if X o = s ∧ base o = b then adjoinedKernelLaw p base q o d else 0 := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro o _
    by_cases hX : X o = s <;> by_cases hB : base o = b <;>
      simp [Prod.mk.injEq, hX, hB, joint]
  rw [hfiber]
  simpa only [fiberMass, Prod.mk.injEq] using
    adjoinedKernelLaw_factorization p base q hp hq hrow X s b d

section Information

open Submission.Lib.BR3PacketFinite.Information

/- The finite mass bridge also occurs in this tree's o054, x0253,
EntropyTables.lean. The equality instances are eliminated sample by sample. -/
private theorem packet_mass_eq {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (X : Ω → A) (a : A) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass p X a =
      Submission.Lib.BR3Transport.fiberMass p X a := by
  classical
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
    Submission.Lib.BR3Transport.fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases h : X ω = a <;> simp only [h, ↓reduceIte]

variable [Fintype B] [Fintype S] [DecidableEq B]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  [MeasurableSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Every subsequent normalized law with density at most `K` has at most
`log K` of conditional dependence over the same prescribed base. -/
theorem joint_information_le_log
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = Submission.Lib.BR3Transport.fiberMass p base b)
    (hp1 : ∑ o, p o = 1) (X : O → S)
    (v : O × D → ℝ) (hv : ∀ ω, 0 ≤ v ω) (hv1 : ∑ ω, v ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, v ω ≤ K * joint p base q ω) :
    information (tableMeasure v) (fun ω => X ω.1) Prod.snd
      (fun ω => base ω.1) ≤ Real.log K := by
  classical
  apply information_le_log_of_factorization_domination (joint p base q) v
    (joint_nonneg p base q hp hq hrow) hv
    ((joint_sum p base q hp hq hrow).trans hp1) hv1 hK hdom
  intro ω _
  simpa only [packet_mass_eq] using
    joint_factorization p base q hp hq hrow X (X ω.1) (base ω.1) ω.2

end Information

end Submission.Obl.br3_selected_profile_affine_block_laws.ReferenceKernel
