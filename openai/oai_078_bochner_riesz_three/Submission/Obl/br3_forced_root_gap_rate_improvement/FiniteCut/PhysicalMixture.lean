-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/PhysicalMixture.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/PhysicalMixture.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.SigmaTables
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ObservationUnion

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- Join the actual physical tests and laws, allowing each localizer its
own finite observation and aperture alphabets. The input is the original
synthesis and the score keeps the full current localizer entropy. -/
theorem PacketSystem.physical_sigma_mixture (S : PacketSystem)
    {I : Type*} {O A : I → Type*} [Fintype I]
    [∀ j, Fintype (O j)] [∀ j, Fintype (A j)]
    (r γ : ℝ) (μ : I → ℝ) (p : ∀ j, O j → A j → ℝ)
    (c : ∀ j, O j → ℝ) (W Y : ∀ j, O j → E2)
    (ψ : ∀ j, O j → E2 → ℂ) (col : ((j : I) × O j) → ℕ)
    (ap : ∀ j, A j → Aperture)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1)
    (hsupp : ∀ j, μ j ≠ 0 → ∀ o a, 0 < p j o a →
      (0 ≤ (ap j a).b ∧ (ap j a).b ≤ (ap j a).a ∧
        (ap j a).a ≤ ((PacketSystem.HP S) - r) / 2) ∧
      (((PacketSystem.atDuration S) r).box (c j o) = (ap j a).k ∧
        InRect (ap j a).U (ap j a).z (S.ε ^ (ap j a).b) (S.ε ^ (ap j a).a) (W j o) ∧
        InRect (ap j a).U (ap j a).w (S.ε ^ ((ap j a).b + r))
          (S.ε ^ ((ap j a).a + r))
          (Y j o + (((PacketSystem.atDuration S) r).boxCenter (((PacketSystem.atDuration S) r).box (c j o)) - c j o) • W j o)) ∧
      0 < ‖packetTest S.lam S.Φ (c j o) ((PacketSystem.atDuration S) r).ρt
        (W j o) (Y j o) (ψ j o) (PacketSystem.input S)‖ ^ 2) :
    let q := mixtureTable μ (fun j => sigmaTable j (p j))
    let T := (PacketSystem.withFiniteObservations S) r (fun o => c o.1 o.2)
      (fun o => W o.1 o.2) (fun o => Y o.1 o.2) (fun o => ψ o.1 o.2) col
    let e := (Fintype.equivFin ((j : I) × O j)).symm
    let f := (Fintype.equivFin ((j : I) × A j)).symm
    (PacketSystem.EndpointLaw T) (fun i j => q (e i) (f j)) (fun j => ap (f j).1 (f j).2) ∧
      (PacketSystem.scoreNat T) γ (fun i j => q (e i) (f j)) (fun j => ap (f j).1 (f j).2) =
        (∑ j, Real.negMulLog (μ j)) +
        ∑ j, μ j * packetScoreNat (p j)
          (fun o => ‖packetTest S.lam S.Φ (c j o) ((PacketSystem.atDuration S) r).ρt
            (W j o) (Y j o) (ψ j o) (PacketSystem.input S)‖ ^ 2)
          (fun a => apWeight γ (ap j a).b (ap j a).a) (PacketSystem.ℓ S) := by
  classical
  dsimp only
  let q := mixtureTable μ (fun j => sigmaTable j (p j))
  have hpUnion := fun j => sigmaTable_nonneg j (p j) (hp j)
  have hprobUnion := fun j hj => (sigmaTable_sum j (p j)).trans (hprob j hj)
  have hq := mixtureTable_probability μ (fun j => sigmaTable j (p j)) hμ hμsum hpUnion hprobUnion
  constructor
  · apply (PacketSystem.withFiniteObservations_endpointLaw S) r
      (fun o => c o.1 o.2) (fun o => W o.1 o.2) (fun o => Y o.1 o.2)
      (fun o => ψ o.1 o.2) col q (fun a => ap a.1 a.2) hq.1 hq.2
    intro o a h
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (hμ j) (hpUnion j o a))).mp h
    have hμj : μ j ≠ 0 := (mul_ne_zero_iff.mp hj.ne').1
    have hposUnion : 0 < sigmaTable j (p j) o a := pos_of_mul_pos_right hj (hμ j)
    obtain ⟨o', a', rfl, rfl, hpa⟩ := sigmaTable_positive j (p j) o a hposUnion
    exact hsupp j hμj o' a' hpa
  · rw [(PacketSystem.withFiniteObservations_score S) r γ
      (fun o => c o.1 o.2) (fun o => W o.1 o.2) (fun o => Y o.1 o.2)
      (fun o => ψ o.1 o.2) col q (fun a => ap a.1 a.2) hq.1]
    exact packetScoreNat_sigma_mixture μ p hμ hp hprob
      (fun j o => ‖packetTest S.lam S.Φ (c j o) ((PacketSystem.atDuration S) r).ρt
        (W j o) (Y j o) (ψ j o) (PacketSystem.input S)‖ ^ 2)
      (fun j a => apWeight γ (ap j a).b (ap j a).a) (PacketSystem.ℓ S)

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
