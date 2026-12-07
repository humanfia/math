/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalPairRawSurprise.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalPairRawSurprise.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalPairRawSurprise.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω J A B : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype A] [DecidableEq B] {np nl : ℕ}

/-- The exact coarse-cell cancellation also applies to unrestricted raw
integer symbols. Their finite images are recoded internally. -/
theorem completeFiberTable_rawSurprise_formula (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (parent : Fin np × Fin nl → A) (child : Fin np × Fin nl → B) (e : J)
    (he : 0 < fiberMass p base e) (ε : ℝ) (u : Fin np × Fin nl) :
    rawObservationSurprise ε (Function.uncurry (completeFiberTable p base particle label e)) parent child u =
      -Real.log (fiberMass p
        (fun ω => ((base ω, parent (particle ω, label ω)), child (particle ω, label ω)))
        ((e, parent u), child u) /
          fiberMass p (fun ω => (base ω, parent (particle ω, label ω))) (e, parent u)) /
        Real.log (1 / ε) := by
  rw [rawObservationSurprise_eq,
    completeFiberTable_prefix_ratio p hp base particle label (fun u => (parent u, child u))
      parent e he (parent u, child u) (parent u), fiberMass_parent_child_assoc]

theorem completeFiberTable_rawSurprise_at_source (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (parent : Fin np × Fin nl → A) (child : Fin np × Fin nl → B) (ε : ℝ)
    (ω : Ω) (hω : 0 < p ω) :
    rawObservationSurprise ε (Function.uncurry (completeFiberTable p base particle label (base ω)))
        parent child (particle ω, label ω) =
      rawObservationSurprise ε p (fun v => (base v, parent (particle v, label v)))
        (fun v => child (particle v, label v)) ω := by
  rw [completeFiberTable_rawSurprise_formula p hp base particle label parent child (base ω)
    (fiber_mass_pos p hp base ω hω), rawObservationSurprise_eq]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
