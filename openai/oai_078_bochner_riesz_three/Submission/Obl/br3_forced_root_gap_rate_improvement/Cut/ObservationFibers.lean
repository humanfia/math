-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ObservationFibers.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Restriction
import Submission.Obl.br3_packet_preliminary_rate.Main
import Submission.Lib.BR3PacketScore.ScoreSplit

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

section Fibers

variable {m : ℕ} {I : Type*} [DecidableEq I]

def observationFiber (tag : Fin m → I) (j : I) : Finset (Fin m) :=
  Finset.univ.filter (fun O => tag O = j)

noncomputable def fiberObservation (tag : Fin m → I) (j : I) :
    Fin (observationFiber tag j).card → Fin m :=
  fun i => ((observationFiber tag j).equivFin.symm i).val

theorem fiberObservation_injective (tag : Fin m → I) (j : I) :
    Function.Injective (fiberObservation tag j) := by
  intro i l h
  exact (observationFiber tag j).equivFin.symm.injective (Subtype.ext h)

theorem fiberObservation_tag (tag : Fin m → I) (j : I)
    (i : Fin (observationFiber tag j).card) : tag (fiberObservation tag j i) = j :=
  (Finset.mem_filter.mp ((observationFiber tag j).equivFin.symm i).property).2

theorem mem_range_fiberObservation_iff (tag : Fin m → I) (j : I) (O : Fin m) :
    O ∈ Set.range (fiberObservation tag j) ↔ tag O = j := by
  constructor
  · rintro ⟨i, rfl⟩
    exact fiberObservation_tag tag j i
  · intro h
    have hO : O ∈ observationFiber tag j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    refine ⟨(observationFiber tag j).equivFin ⟨O, hO⟩, ?_⟩
    exact congrArg Subtype.val ((observationFiber tag j).equivFin.symm_apply_apply _)

end Fibers

namespace PacketSystem

noncomputable def fiberSystem (S : PacketSystem) {I : Type*} [DecidableEq I]
    (tag : Fin S.m → I) (j : I) : PacketSystem :=
  restrictObservations S (fiberObservation tag j)

theorem fiberSystem_inClass {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {I : Type*} [DecidableEq I] (tag : Fin S.m → I) (j : I) :
    (fiberSystem S tag j).InClass B :=
  restrictObservations_inClass hS _ (fiberObservation_injective tag j)

noncomputable def fiberLaw {S : PacketSystem} {I : Type*} [DecidableEq I]
    (tag : Fin S.m → I) (j : I) {k : ℕ} (p : Fin S.m → Fin k → ℝ) :
    Fin (fiberSystem S tag j).m → Fin k → ℝ :=
  fun O a => condTable p tag j (fiberObservation tag j O) a

theorem fiberLaw_endpoint {S : PacketSystem} {I : Type*} [DecidableEq I]
    (tag : Fin S.m → I) (j : I) {k : ℕ}
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (hp : S.EndpointLaw p D)
    (hj : 0 < labelMass p tag j) :
    (fiberSystem S tag j).EndpointLaw (fiberLaw tag j p) D := by
  have hc : S.EndpointLaw (condTable p tag j) D :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.endpointLaw_tagTable
      hp (fun O _ => tag O) hj
  exact restrictObservations_endpointLaw (fiberObservation tag j)
    (fiberObservation_injective tag j) (condTable p tag j) D hc (by
      intro O hO a
      have ht : tag O ≠ j := by
        simpa only [mem_range_fiberObservation_iff] using hO
      simp [condTable, ht])

theorem fiberLaw_score (S : PacketSystem) {I : Type*} [DecidableEq I]
    (tag : Fin S.m → I) (j : I) {k : ℕ}
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (γ : ℝ) :
    (fiberSystem S tag j).scoreNat γ (fiberLaw tag j p) D =
      S.scoreNat γ (condTable p tag j) D := by
  exact restrictObservations_score S (fiberObservation tag j) (fiberObservation_injective tag j)
    (condTable p tag j) D γ (by
      intro O hO a
      have ht : tag O ≠ j := by
        simpa only [mem_range_fiberObservation_iff] using hO
      simp [condTable, ht])

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
