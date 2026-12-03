/-
The endpoint-table sample construction is adapted from this LOT tree,
obligation o149, session x0546, commit 8fbf1f7,
Submission/Obl/br3_forced_root_gap_rate_improvement/Chain/Attainable.lean.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleBudget

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.ExtendedLaw

open scoped BigOperators
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information

noncomputable def ofEndpointLaw {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {π : Fin S.m → Fin k → ℝ} (hπ : S.EndpointLaw π D) :
    ExtendedLaw S D (Fin S.m × Fin k) where
  probability ω := π ω.1 ω.2
  site ω := ω.1
  label ω := ω.2
  nonneg ω := hπ.1 ω.1 ω.2
  total := by rw [Fintype.sum_prod_type]; exact hπ.2.1
  support ω hω := hπ.2.2 ω.1 ω.2 hω

theorem ofEndpointLaw_physicalTable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {π : Fin S.m → Fin k → ℝ} (hπ : S.EndpointLaw π D) :
    (ofEndpointLaw hπ).physicalTable = π := by
  classical
  funext O j
  unfold physicalTable FiniteObservations.table fiberMass
  rw [Finset.sum_eq_single (O, j)]
  · simp [ofEndpointLaw]
  · intro ω _ hω
    rw [if_neg]
    intro h
    exact hω (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ofEndpointLaw_toTest {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {π : Fin S.m → Fin k → ℝ} (hπ : S.EndpointLaw π D) (K : ℝ) :
    (ofEndpointLaw hπ).toTest K = ⟨S, K, k, π, D⟩ := by
  unfold toTest
  rw [ofEndpointLaw_physicalTable]

end Submission.Obl.br3_critical_packet_forced_root_reduction.ExtendedLaw
