/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PredecessorReferences.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PredecessorReferences.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.KernelReferences
import Submission.Obl.br3_selected_profile_affine_block_laws.ClockStages
import Submission.Obl.br3_selected_profile_affine_block_laws.ScheduledPredecessor

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Every new predecessor supplies a reference kernel law for its relation
to every later observable of the complete old sample. Its base is exactly
the partition of the original particle and the original time prefix. -/
noncomputable def wholePredecessorReference {Ω Right : Type} [Fintype Ω]
    [DecidableEq Ω] {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
    (p : Ω → ℝ) (f : Ω → Fin F.n × Fin F.m)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p)
    (rawTime : Ω → ℝ) (stage : Option ℕ) (hN : PrefixBelow N stage)
    (hclock : ∀ ω, 0 < p ω → F.c (f ω).2 = stageTime stage (rawTime ω))
    (later : Ω → Right) :
    KernelPairReference (wholePredecessorLaw F N O p f)
      (fun z => (f z.1).1) (fun z => rawTime z.1) N
      (fun z => incomingRootCode F N O z.2) (fun z => later z.1) where
  toKernelReference := KernelReference.ofKernel p (wholePredecessorBase F N f)
    (incomingCoarseKernel F N O) hp hp1 (incomingCoarseKernel_nonneg F N O)
    (wholePredecessorKernel_row F N O p f hpush)
  oldParticle := fun ω => (f ω).1
  oldTime := rawTime
  oldLabel := later
  incomingLabel := incomingRootCode F N O
  particle_eq := fun _ _ => rfl
  time_eq := fun _ _ => rfl
  earlier_eq := fun _ _ => rfl
  later_eq := fun _ _ => rfl
  base_partition := by
    intro ω ω' hω hω'
    have hcell (v : Ω) (hv : 0 < p v) :
        (coarseTimeValue N F.c (f v).2).val = dyadicTimeCell N (rawTime v) := by
      change dyadicTimeCell N (F.c (f v).2) = _
      rw [hclock v hv]
      exact dyadicTimeCell_stage hN (rawTime v)
    change (wholePredecessorBase F N f ω = wholePredecessorBase F N f ω') ↔ _
    change ((f ω).1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c (f ω)) =
        ((f ω').1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c (f ω')) ↔ _
    rw [predecessor_base_partition F N (f ω') (f ω)]
    constructor
    · intro heq
      have hi : (f ω).1 = (f ω').1 := congrArg
        (fun z : Fin F.n × CoarseTimeCell N F.c => z.1) heq
      refine Prod.ext hi ?_
      have hh := congrArg
        (fun z : Fin F.n × CoarseTimeCell N F.c => z.2.val) heq
      simpa only [hcell ω hω, hcell ω' hω'] using hh
    · intro heq
      have hi : (f ω).1 = (f ω').1 := congrArg (fun z : Fin F.n × ℤ => z.1) heq
      refine Prod.ext hi (Subtype.ext ?_)
      rw [hcell ω hω, hcell ω' hω']
      exact congrArg Prod.snd heq

end Submission.Obl.br3_selected_profile_affine_block_laws
