/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalPairSurprise.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalPairSurprise.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalPairSurprise.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairPrefixes
import Submission.Lib.BR3Homogenization.FiniteObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open scoped Classical

variable {Ω J A B : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype A] [Fintype B] {np nl : ℕ}

omit [Fintype A] [Fintype B] in
lemma fiberMass_parent_child_assoc (p : Ω → ℝ) (base : Ω → J) (parent : Ω → A)
    (child : Ω → B) (e : J) (a : A) (b : B) :
    fiberMass p (fun ω => (base ω, (parent ω, child ω))) (e, (a, b)) =
      fiberMass p (fun ω => ((base ω, parent ω), child ω)) ((e, a), b) := by
  unfold fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases he : base ω = e <;> by_cases ha : parent ω = a <;> by_cases hb : child ω = b <;>
    simp only [Prod.mk.injEq, he, ha, hb, true_and, and_true, false_and, and_false, ite_true, ite_false]

/-- The surprise in an ORIGINAL conditional pair law is exactly a ratio
of original source fibers. This formula is defined on the canonical pair
itself, before either core restriction. -/
theorem completeFiberTable_surprise_formula (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (parent : Fin np × Fin nl → A) (child : Fin np × Fin nl → B) (e : J)
    (he : 0 < fiberMass p base e) (ε : ℝ) (u : Fin np × Fin nl) :
    surprise ε (Function.uncurry (completeFiberTable p base particle label e)) parent child u =
      -Real.log (fiberMass p
        (fun ω => ((base ω, parent (particle ω, label ω)), child (particle ω, label ω)))
        ((e, parent u), child u) /
          fiberMass p (fun ω => (base ω, parent (particle ω, label ω))) (e, parent u)) /
        Real.log (1 / ε) := by
  unfold surprise Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row]
  change -Real.log (fiberMass (Function.uncurry (completeFiberTable p base particle label e))
      (fun u => (parent u, child u)) (parent u, child u) /
      fiberMass (Function.uncurry (completeFiberTable p base particle label e)) parent (parent u)) /
        Real.log (1 / ε) = _
  rw [completeFiberTable_prefix_ratio p hp base particle label (fun u => (parent u, child u))
    parent e he (parent u, child u) (parent u), fiberMass_parent_child_assoc]

/-- On every actual positive source sample, conditional-pair surprise
equals original sampled surprise with the coarse cell in the parent.
No lower bound on the probability of that cell is used. -/
theorem completeFiberTable_surprise_at_source (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (parent : Fin np × Fin nl → A) (child : Fin np × Fin nl → B) (ε : ℝ)
    (ω : Ω) (hω : 0 < p ω) :
    surprise ε (Function.uncurry (completeFiberTable p base particle label (base ω)))
        parent child (particle ω, label ω) =
      surprise ε p (fun v => (base v, parent (particle v, label v)))
        (fun v => child (particle v, label v)) ω := by
  rw [completeFiberTable_surprise_formula p hp base particle label parent child (base ω)
    (fiber_mass_pos p hp base ω hω)]
  unfold surprise Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row]
  rfl

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
