-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalSampleLaw.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalEndpoint
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SampleRefinement
import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information

/-- Apply the constructed nominal cover directly to the FULL current
sample. Its probability, sites and every old stochastic label remain on
the same carrier. The new aperture has its exact old parent and frame. -/
theorem extendedLaw_nominalLocalize (S : PacketSystem)
    (r bstar Cr : ℝ) (V X : E2) (R : NominalRootData) (scol : Fin S.m → ℕ)
    (he : 0 < S.ε) (he1 : S.ε < 1) (hlam : 0 < S.lam) (hd : 0 ≤ S.t - r)
    (hc : ∀ O, S.c O ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c O) ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    (x : ExtendedLaw S D Ω)
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    (L γ : ℝ) (hL : 0 < L)
    (hamp : ∀ ω, 0 < x.probability ω → ‖S.pairing (x.site ω) S.input‖ ≤
      L * ‖((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).pairing (x.site ω)
        ((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).input‖) :
    let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R scol
    ∃ (N : ℕ) (E : Fin N → Aperture) (y : ExtendedLaw T E Ω) (e : Fin N ≃ Fin k × (Fin 4 × (Bool × Bool))),
      y.probability = x.probability ∧ y.site = x.site ∧
      (∀ ω, (e (y.label ω)).1 = x.label ω) ∧
      (∀ a, (E a).b = (D (e a).1).b - bstar ∧
        (E a).a = (D (e a).1).a - bstar ∧ (E a).U = (D (e a).1).U) ∧
      x.score γ ≤ y.score γ + bstar * S.ℓ +
        3 * Real.log L + (1 / 2 : ℝ) * Real.log 16 := by
  classical
  let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R scol
  have hbase' : ∀ O a, 0 < x.physicalTable O a → bstar ≤ (D a).b :=
    FiniteObservations.table_property_of_support x.nonneg x.site x.label
      (fun _ a => bstar ≤ (D a).b) hbase
  have hamp' : ∀ O a, 0 < x.physicalTable O a →
      ‖S.pairing O S.input‖ ≤ L * ‖T.pairing O T.input‖ :=
    FiniteObservations.table_property_of_support x.nonneg x.site x.label
      (fun O _ => ‖S.pairing O S.input‖ ≤ L * ‖T.pairing O T.input‖) hamp
  obtain ⟨N, p, E, -, hlaw, hs, e, tag, hp, hE⟩ :=
    PacketSystem.endpointLaw_nominalLocalize_refinement S r bstar Cr V X R scol
      he he1 hlam hd hc hcloc x.physicalTable D x.physical_endpointLaw hbase' L γ hL hamp'
  let label : Ω → Fin N := fun ω => e.symm (x.label ω, tag (x.site ω) (x.label ω))
  have htable : FiniteObservations.table x.probability x.site label = p := by
    funext O a
    rw [observation_table_encoded_refine x.probability x.site x.label tag e]
    exact (hp O a).symm
  let y : ExtendedLaw T E Ω := {
    probability := x.probability
    site := x.site
    label := label
    nonneg := x.nonneg
    total := x.total
    support := fun ω hω => hlaw.2.2 (x.site ω) (label ω) (by
      rw [← htable]
      exact fiber_mass_pos x.probability x.nonneg
        (fun v => (x.site v, label v)) ω hω) }
  refine ⟨N, E, y, e, rfl, rfl, ?_, hE, ?_⟩
  · intro ω
    exact congrArg Prod.fst (e.apply_symm_apply (x.label ω, tag (x.site ω) (x.label ω)))
  · change S.scoreNat γ x.physicalTable D ≤ T.scoreNat γ y.physicalTable E +
      bstar * S.ℓ + 3 * Real.log L + (1 / 2 : ℝ) * Real.log 16
    have hy : y.physicalTable = p := htable
    rw [hy]
    exact hs

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
