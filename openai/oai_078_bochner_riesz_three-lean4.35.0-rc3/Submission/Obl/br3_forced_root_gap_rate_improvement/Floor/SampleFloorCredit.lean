/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568 at
c3daf35, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/SampleFloorCredit.lean.
Only the namespace and the module paths were changed.
-/
import Submission.Obl.br3_forced_root_gap_rate_improvement.Floor.SampleFloor
import Submission.Obl.br3_forced_root_gap_rate_improvement.Floor.SampleCredit

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Floor

open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_packet_preliminary_rate

/-- A nearly saturated incoming-credit sample has a high-mass law on the
same carrier. The requested additional credit error is fixed before the
analytic class; the precision precedes every system, sample and old credit.
All support geometry, stochastic labels and original root certificates
are preserved by this restriction. -/
theorem exists_high_floor_pointwise_credit_law {γ β δ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδsmall : δ ≤ β / 6) (hη : 0 < η)
    (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K → ∀ (k : ℕ) (D : Fin k → Aperture)
      (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (site : Ω → Fin S.m) (label : Ω → Fin k),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      S.EndpointLaw (FiniteObservations.table p site label) D →
      (K + β * S.t) * S.ℓ - δ * S.t * S.ℓ ≤
        S.scoreNat γ (FiniteObservations.table p site label) D →
      ∀ (P W : Type) [Fintype P] [Fintype W] (key : Ω → P) (fine : Ω → W)
      (credit α : ℝ),
      (∀ ω, 0 < p ω →
        fiberMass p (fun v => (fine v, key v)) (fine ω, key ω) ≤
          S.ε ^ (credit - α) * fiberMass p key (key ω)) →
      ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, 0 < q ω → 0 < p ω ∧
          S.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (site ω)) ∧
        S.EndpointLaw (FiniteObservations.table q site label) D ∧
        (K + β * S.t) * S.ℓ - 12 * δ * S.t * S.ℓ ≤
          S.scoreNat γ (FiniteObservations.table q site label) D ∧
        ∀ ω, 0 < q ω →
          fiberMass q (fun v => (fine v, key v)) (fine ω, key ω) ≤
            S.ε ^ (credit - (α + η)) * fiberMass q key (key ω) := by
  obtain ⟨ef, hef, Hfloor⟩ := exists_high_floor_sample_credit_restriction
    hγ0 hγ1 hG hδ hδsmall B hB
  obtain ⟨ec, hec, Hcredit⟩ := exists_credit_retention_precision hη
  refine ⟨min ef ec, lt_min hef hec, ?_⟩
  intro S hS hε K hK k D Ω _ p site label hp hprob hphysical hsat
    P W _ _ key fine credit α hcredit
  have hu : 0 ≤ S.ε ^ (credit - α) := (Real.rpow_pos_of_pos hS.1 _).le
  have htable := (sample_credit_iff_pointwise p hp key fine hu).mpr hcredit
  obtain ⟨E, q, -, hq, hqsum, -, hsupp, hendpoint, hscore, hcreditq⟩ :=
    Hfloor S hS (hε.trans_le (min_le_left _ _)) K hK k D Ω p site label
      hp hprob hphysical hsat P W key fine (S.ε ^ (credit - α)) hu htable
  have hpoint := (sample_credit_iff_pointwise q hq key fine
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu)).mp hcreditq
  have hfactor := Hcredit S.ε hS.1 (lt_min (hε.trans_le (min_le_right _ _)) hS.2.1) credit α
  refine ⟨q, hq, hqsum, hsupp, hendpoint, hscore, ?_⟩
  intro ω hω
  apply (hpoint ω hω).trans
  apply mul_le_mul_of_nonneg_right hfactor
  unfold fiberMass
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact hq v
  · exact le_rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.Floor
