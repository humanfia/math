/-
Adapted from this LOT tree, obligation o149, session x0546, branch x0546,
commit 8fbf1f7, file Submission/Obl/br3_forced_root_gap_rate_improvement/ExtendedLaw.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Saturation
import Submission.Obl.br3_packet_preliminary_rate.TableBridge

/-!
Finite sample extensions retain the original physical sites and apertures.
Stochastic incoming labels may live on the sample space; scores are always
computed on the physical marginal, including after conditioning.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information

/-- An endpoint probability law with arbitrary finite auxiliary randomness. -/
structure ExtendedLaw (S : PacketSystem) {k : ℕ} (D : Fin k → Aperture)
    (Ω : Type*) [Fintype Ω] where
  probability : Ω → ℝ
  site : Ω → Fin S.m
  label : Ω → Fin k
  nonneg : ∀ ω, 0 ≤ probability ω
  total : ∑ ω, probability ω = 1
  support : ∀ ω, 0 < probability ω →
    S.Admissible (D (label ω)) ∧ S.Compat (site ω) (D (label ω)) ∧ 0 < S.mass (site ω)

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] (p : ExtendedLaw S D Ω)

noncomputable def physicalTable : Fin S.m → Fin k → ℝ :=
  FiniteObservations.table p.probability p.site p.label

theorem physical_endpointLaw : S.EndpointLaw p.physicalTable D := by
  refine ⟨FiniteObservations.table_nonneg p.nonneg p.site p.label, ?_, ?_⟩
  · rw [physicalTable, FiniteObservations.table_total, p.total]
  · exact FiniteObservations.table_property_of_support p.nonneg p.site p.label
      (fun O j => S.Admissible (D j) ∧ S.Compat O (D j) ∧ 0 < S.mass O) p.support

/-- The physical test has the original site set, with all auxiliary labels removed. -/
noncomputable def toTest (K : ℝ) : ScoreTest :=
  ⟨S, K, k, p.physicalTable, D⟩

theorem toTest_valid {B : ClassBounds} {γ K : ℝ}
    (hS : S.InClass B) (hK : S.RootBoundedS γ K) : (p.toTest K).Valid B γ :=
  ⟨hS, hK, p.physical_endpointLaw⟩

noncomputable def score (γ : ℝ) : ℝ := S.scoreNat γ p.physicalTable D

theorem score_toTest (K γ : ℝ) : (p.toTest K).score γ = p.score γ := rfl

/-- The physical score is the entropy of the physical observables on the
extended law. Auxiliary randomness is absent from both entropy terms. -/
theorem score_eq [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (γ : ℝ) :
    p.score γ =
      entropy (tableMeasure p.probability) p.site +
      (1 / 2 : ℝ) * conditional (tableMeasure p.probability) p.site p.label +
      (3 / 2 : ℝ) * (∑ ω, p.probability ω * Real.log (S.mass (p.site ω))) +
      (S.ℓ / 2) * (∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a) :=
  Submission.Obl.br3_packet_preliminary_rate.frozenScore_jointTable
    p.probability p.nonneg p.total p.site p.label S.mass
      (fun j => apWeight γ (D j).b (D j).a) S.ℓ

noncomputable def eventMass (A : Ω → Prop) [DecidablePred A] : ℝ :=
  ∑ ω, if A ω then p.probability ω else 0

theorem eventMass_nonneg (A : Ω → Prop) [DecidablePred A] : 0 ≤ p.eventMass A :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> first | exact p.nonneg ω | exact le_rfl

theorem eventMass_le_one (A : Ω → Prop) [DecidablePred A] : p.eventMass A ≤ 1 := by
  rw [← p.total]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs <;> first | exact le_rfl | exact p.nonneg ω

/-- Condition the full sample, keeping the actual physical observables. -/
noncomputable def condition (A : Ω → Prop) [DecidablePred A]
    (hA : 0 < p.eventMass A) : ExtendedLaw S D Ω where
  probability ω := if A ω then p.probability ω / p.eventMass A else 0
  site := p.site
  label := p.label
  nonneg ω := by split_ifs; exact div_nonneg (p.nonneg ω) hA.le; exact le_rfl
  total := by
    simp_rw [show ∀ ω, (if A ω then p.probability ω / p.eventMass A else 0) =
      (if A ω then p.probability ω else 0) / p.eventMass A from
        fun ω => by split_ifs <;> simp only [zero_div]]
    rw [← Finset.sum_div]
    exact div_self hA.ne'
  support ω hω := by
    split_ifs at hω with hωA
    · exact p.support ω ((div_pos_iff_of_pos_right hA).mp hω)
    · exact (lt_irrefl 0 hω).elim

theorem condition_support (A : Ω → Prop) [DecidablePred A]
    (hA : 0 < p.eventMass A) {ω : Ω} (hω : 0 < (p.condition A hA).probability ω) :
    A ω ∧ 0 < p.probability ω := by
  change 0 < if A ω then p.probability ω / p.eventMass A else 0 at hω
  split_ifs at hω with hωA
  · exact ⟨hωA, (div_pos_iff_of_pos_right hA).mp hω⟩
  · exact (lt_irrefl 0 hω).elim

/-- A marginal identity suffices to keep every physical score unchanged. -/
theorem score_eq_of_physicalTable_eq
    {Ω' : Type*} [Fintype Ω'] (q : ExtendedLaw S D Ω')
    (h : p.physicalTable = q.physicalTable) (γ : ℝ) : p.score γ = q.score γ := by
  unfold score
  rw [h]

/-- Uniform growth thresholds work simultaneously for all finite sample
extensions and all their stochastic incoming labels. -/
theorem growth_bound {γ β : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (k : ℕ) (D : Fin k → Aperture) (Ω : Type) [Fintype Ω]
        (p : ExtendedLaw S D Ω), p.score γ ≤ (K + (β + ν) * S.t) * S.ℓ := by
  obtain ⟨ε₀, hε₀, hupper⟩ := hG B hB ν hν
  exact ⟨ε₀, hε₀, fun S hS hε K hK k D Ω _ p =>
    hupper S hS hε K hK k p.physicalTable D p.physical_endpointLaw⟩

end ExtendedLaw

end Submission.Obl.br3_critical_packet_forced_root_reduction
