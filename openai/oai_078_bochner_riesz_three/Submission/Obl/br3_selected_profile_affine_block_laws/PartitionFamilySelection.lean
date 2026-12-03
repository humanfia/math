/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/PartitionFamilySelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PartitionFamilySelection.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/PartitionFamilySelection.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CompleteFiberLaws
import Submission.Lib.BR3ApertureCoherence.PartitionSaturation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketFinite.Information (tableMeasure conditional mutualInformation)
open scoped Classical

theorem information_fiberMass_eq_transport {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (p : Ω → ℝ) (particle : Ω → T) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass p particle = fiberMass p particle := by
  classical
  funext j
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases h : particle ω = j <;> simp only [h, ite_true, ite_false]

/-- A score is always measured relative to the stochastic root supremum
of its ACTUAL particle marginal and physical coordinates. -/
noncomputable def rootRelativeObservationScore {Ω G C : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace C] {n : ℕ}
    (p : Ω → ℝ) (particle : Ω → Fin n) (obs : Ω → G) (time : Ω → C)
    (weight ρ γ L : ℝ) (V A : Fin n → ℂ) : ℝ :=
  weight - mutualInformation (tableMeasure p) particle obs / Real.log (1 / ρ) +
    2 * conditional (tableMeasure p) time particle / Real.log (1 / ρ) -
    rootSupremum ρ γ L (fiberMass p particle) V A

variable {Ω J I : Type*} [Fintype Ω] [Fintype J] [Nonempty J] [Fintype I]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  {G C : I → Type*} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableSingletonClass (G i)]
  [∀ i, MeasurableSpace (C i)] [∀ i, MeasurableSingletonClass (C i)] {n : ℕ}

/-- One positive part simultaneously retains every score in a finite
family, paying only the actual partition's logarithmic size. The root
benchmarks of ALL actual conditional laws are constructed internally.
Every selected part can therefore be a prescribed homogeneous part. -/
theorem exists_partition_part_retaining_root_scores {ρ γ L : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL : 0 ≤ L)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (obs : ∀ i, Ω → G i) (time : ∀ i, Ω → C i) (weight rate η κ : I → ℝ)
    (tag : Ω → J) (B : Finset J) (hB : 0 < ∑ j ∈ B, fiberMass p tag j)
    (hsat : ∀ i, rate i - η i ≤ rootRelativeObservationScore p particle (obs i) (time i)
      (weight i) ρ γ L V A)
    (Hupper : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, 0 < q ω → 0 < p ω) → ∀ i,
        rootRelativeObservationScore q particle (obs i) (time i) (weight i) ρ γ L V A ≤ rate i + κ i) :
    ∃ j ∈ B, (∑ j ∈ B, fiberMass p tag j) / (4 * Fintype.card J) ≤ fiberMass p tag j ∧
      ∀ i, rate i + κ i -
        4 * (∑ i, (η i + 3 * Real.log (Fintype.card J) / Real.log (1 / ρ) + κ i)) /
          (∑ j ∈ B, fiberMass p tag j) ≤
        rootRelativeObservationScore (completeFiberLaw p tag j) particle (obs i) (time i)
          (weight i) ρ γ L V A := by
  classical
  let q := completeFiberLaw p tag
  have hq (j : J) := completeFiberLaw_nonneg p hp tag j
  have hq1 (j : J) := completeFiberLaw_prob p hp1 tag j
  have hsource (j : J) (ω : Ω) (hω : 0 < q j ω) : 0 < p ω := by
    by_cases hj : 0 < fiberMass p tag j
    · exact (completeFiberLaw_support p tag hj hω).2
    · simpa only [q, completeFiberLaw, ite_eq_right hj] using hω
  have hroot (p' : Ω → ℝ) (hp' : ∀ ω, 0 ≤ p' ω) (hp'1 : ∑ ω, p' ω = 1) :
      RootBound ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass p' particle) V A (2 * L) := by
    rw [information_fiberMass_eq_transport]
    apply Submission.Lib.BR3ApertureCoherence.rootBound_of_probability hρ hρ1 hγ hγ1
    · exact fiberMass_nonneg p' particle hp'
    · exact (finite_fiberMass_sum p' particle).trans hp'1
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hmean (i : I) : rate i - (η i + 3 * Real.log (Fintype.card J) / Real.log (1 / ρ)) ≤
      ∑ j, fiberMass p tag j * rootRelativeObservationScore (q j) particle (obs i) (time i)
        (weight i) ρ γ L V A := by
    have h := Submission.Lib.BR3ApertureCoherence.finite_partition_saturation_ge_log_card
      (γ := γ) (V := V) (A₀ := A)
      p particle (obs i) tag (time i) hp hp1 q hq hq1
      (fun ω j => (completeFiberLaw_factor p hp tag j ω).symm) (fun _ => 2 * L)
      hell hL (hroot p hp hp1) (fun j => hroot (q j) (hq j) (hq1 j)) (weight i)
    simp_rw [information_fiberMass_eq_transport] at h
    change rootRelativeObservationScore p particle (obs i) (time i) (weight i) ρ γ L V A -
      3 * Real.log (Fintype.card J) / Real.log (1 / ρ) ≤
      ∑ j, fiberMass p tag j * rootRelativeObservationScore (q j) particle (obs i) (time i)
        (weight i) ρ γ L V A at h
    linarith only [hsat i, h]
  exact Submission.Lib.BR3ApertureCoherence.exists_partition_class_family_near_score
    (fiberMass p tag)
    (fun i j => rootRelativeObservationScore (q j) particle (obs i) (time i) (weight i) ρ γ L V A)
    (fiberMass_nonneg p tag hp) ((finite_fiberMass_sum p tag).trans hp1) B hB rate
    (fun i => η i + 3 * Real.log (Fintype.card J) / Real.log (1 / ρ)) κ
    (fun i j => Hupper (q j) (hq j) (hq1 j) (hsource j) i) hmean

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
