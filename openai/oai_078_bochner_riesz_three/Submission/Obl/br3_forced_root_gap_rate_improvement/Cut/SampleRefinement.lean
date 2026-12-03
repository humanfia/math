-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/SampleRefinement.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568,
commit 52b339e, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/JointRefinement.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_packet_preliminary_rate.TableBridge
import Submission.Lib.BR3RootSupremum.RootScoreJoin

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3Transport

/-- A deterministic site/aperture refinement can be applied directly to
the original full sample carrier. Every old stochastic label stays on that
carrier, and the resulting physical joint table is exactly `refineTable`. -/
theorem observation_table_refine
    {Ω I D T : Type*} [Fintype Ω] [Fintype I] [Fintype D] [Fintype T]
    [DecidableEq T] (p : Ω → ℝ) (O : Ω → I) (ap : Ω → D) (tag : I → D → T)
    (i : I) (j : D × T) :
    Submission.Lib.BR3Homogenization.FiniteObservations.table p O
        (fun ω => (ap ω, tag (O ω) (ap ω))) i j =
      refineTable (Submission.Lib.BR3Homogenization.FiniteObservations.table p O ap) tag i j := by
  rcases j with ⟨d, t⟩
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.table
    Submission.Lib.BR3PacketFinite.Information.fiberMass refineTable
  split_ifs with htag
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases hO : O ω = i <;> by_cases hap : ap ω = d <;>
      simp [Prod.mk.injEq, hO, hap, htag]
  · apply Finset.sum_eq_zero
    intro ω _
    by_cases hO : O ω = i <;> by_cases hap : ap ω = d <;>
      simp [Prod.mk.injEq, hO, hap, htag]

/-- The parent aperture marginal of the actual encoded refinement is
the OLD JOINT site/aperture table, including zero entries. This follows
from the accepted finite time-fiber refinement theorem with time=id. -/
theorem encoded_refinement_parent_joint
    {I D T A : Type*} [Fintype D] [Fintype T] [Fintype A]
    [DecidableEq D] [DecidableEq T] (p : I → D → ℝ) (tag : I → D → T)
    (E : A ≃ D × T) (i : I) (j : D) :
    (∑ a, if (E a).1 = j then refineTable p tag i (E a) else 0) = p i j := by
  have hcode := Submission.Lib.BR3RootSupremum.fiberMass_comp_equiv E
    (refineTable p tag i) Prod.fst j
  have hrefine := fiberMass_refineTable p tag id i j
  change fiberMass (fun a => refineTable p tag i (E a)) (fun a => (E a).1) j = _
  rw [hcode]
  exact hrefine.trans (by simp [fiberMass])

/-- Finite re-encoding of a deterministic refined aperture still acts
on the same sample carrier and has the exact encoded physical joint law. -/
theorem observation_table_encoded_refine
    {Ω I D T A : Type*} [Fintype Ω] [Fintype I] [Fintype D] [Fintype T] [Fintype A]
    [DecidableEq T] (p : Ω → ℝ) (O : Ω → I) (ap : Ω → D) (tag : I → D → T)
    (E : A ≃ D × T) (i : I) (a : A) :
    Submission.Lib.BR3Homogenization.FiniteObservations.table p O
        (fun ω => E.symm (ap ω, tag (O ω) (ap ω))) i a =
      refineTable (Submission.Lib.BR3Homogenization.FiniteObservations.table p O ap) tag i (E a) := by
  rw [← observation_table_refine p O ap tag i (E a)]
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.table
    Submission.Lib.BR3PacketFinite.Information.fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Prod.mk.injEq, Equiv.symm_apply_eq]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
