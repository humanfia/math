/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CompleteFiberLaws.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CompleteFiberLaws.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/CompleteFiberLaws.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalTransportMean

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketScore (pushTable)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]

/-- Actual conditional laws, completed on null tag fibers by the original
probability law. Their tag-weighted mixture remains exactly the original law. -/
noncomputable def completeFiberLaw (p : Ω → ℝ) (base : Ω → J) (j : J) : Ω → ℝ :=
  if 0 < fiberMass p base j then Obs.condLaw p base j else p

lemma completeFiberLaw_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (base : Ω → J) (j : J) :
    ∀ ω, 0 ≤ completeFiberLaw p base j ω := by
  unfold completeFiberLaw
  split_ifs
  · exact Obs.condLaw_nonneg hp base j
  · exact hp

lemma completeFiberLaw_prob (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (base : Ω → J) (j : J) :
    (∑ ω, completeFiberLaw p base j ω) = 1 := by
  unfold completeFiberLaw
  split_ifs with hj
  · exact Obs.sum_condLaw base hj.ne'
  · exact hp1

lemma completeFiberLaw_factor (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (base : Ω → J) (j : J) (ω : Ω) :
    fiberMass p base j * completeFiberLaw p base j ω = if base ω = j then p ω else 0 := by
  by_cases hj : 0 < fiberMass p base j
  · simp only [completeFiberLaw, ite_eq_left hj, Obs.condLaw]
    split_ifs
    · exact mul_div_cancel₀ _ hj.ne'
    · exact mul_zero _
  · have hj0 : fiberMass p base j = 0 := le_antisymm (le_of_not_gt hj) (fiberMass_nonneg p base hp j)
    rw [hj0, zero_mul]
    split_ifs with hω
    · have hh := le_fiberMass p base hp ω
      rw [hω, hj0] at hh
      exact (le_antisymm hh (hp ω)).symm
    · rfl

lemma completeFiberLaw_mixture (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (base : Ω → J) (ω : Ω) :
    (∑ j, fiberMass p base j * completeFiberLaw p base j ω) = p ω := by
  simp_rw [completeFiberLaw_factor p hp base]
  exact Fintype.sum_ite_eq (base ω) (fun _ => p ω)

lemma finite_fiberMass_sum (p : Ω → ℝ) (base : Ω → J) : (∑ j, fiberMass p base j) = ∑ ω, p ω := by
  unfold fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  exact Fintype.sum_ite_eq (base ω) (fun _ => p ω)

lemma completeFiberLaw_support (p : Ω → ℝ) (base : Ω → J) {j : J}
    (hj : 0 < fiberMass p base j) {ω : Ω} (hω : 0 < completeFiberLaw p base j ω) :
    base ω = j ∧ 0 < p ω := by
  simp only [completeFiberLaw, ite_eq_left hj, Obs.condLaw] at hω
  split_ifs at hω with hbase
  · exact ⟨hbase, (div_pos_iff_of_pos_right hj).mp hω⟩
  · exact False.elim ((lt_self_iff_false 0).mp hω)

section Tables

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace J] [MeasurableSingletonClass J]

noncomputable def completeFiberTable (p : Ω → ℝ) (base : Ω → J)
    (particle : Ω → I) (obs : Ω → G) (j : J) : I → G → ℝ :=
  observationTransportTable (completeFiberLaw p base j) particle obs

noncomputable def completeFiberParticleLaw (p : Ω → ℝ) (base : Ω → J)
    (particle : Ω → I) (obs : Ω → G) (j : J) : I → ℝ :=
  fun i => ∑ g, completeFiberTable p base particle obs j i g

lemma completeFiberTable_support (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) {j : J} (hj : 0 < fiberMass p base j)
    {i : I} {g : G} (hig : 0 < completeFiberTable p base particle obs j i g) :
    ∃ ω, base ω = j ∧ 0 < p ω ∧ particle ω = i ∧ obs ω = g := by
  obtain ⟨ω, hω, hi, hg⟩ := (observationTransportTable_pos_iff (completeFiberLaw p base j)
    (completeFiberLaw_nonneg p hp base j) particle obs i g).mp hig
  have hh := completeFiberLaw_support p base hj hω
  exact ⟨ω, hh.1, hh.2, hi, hg⟩

lemma completeFiberParticleLaw_support (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) {j : J} (hj : 0 < fiberMass p base j)
    {i : I} (hi : 0 < completeFiberParticleLaw p base particle obs j i) :
    ∃ ω, base ω = j ∧ 0 < p ω ∧ particle ω = i := by
  obtain ⟨g, _, hg⟩ := (sum_pos_iff_of_nonneg (fun g _ =>
    observationTransportTable_nonneg (completeFiberLaw p base j)
      (completeFiberLaw_nonneg p hp base j) particle obs i g)).mp hi
  obtain ⟨ω, hbase, hω, hpart, _⟩ := completeFiberTable_support p hp base particle obs hj hg
  exact ⟨ω, hbase, hω, hpart⟩

lemma completeFiberColumn_support (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) {j : J} (hj : 0 < fiberMass p base j)
    {g : G} (hg : 0 < ∑ i, completeFiberTable p base particle obs j i g) :
    ∃ ω, base ω = j ∧ 0 < p ω ∧ obs ω = g := by
  obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (fun i _ =>
    observationTransportTable_nonneg (completeFiberLaw p base j)
      (completeFiberLaw_nonneg p hp base j) particle obs i g)).mp hg
  obtain ⟨ω, hbase, hω, _, hobs⟩ := completeFiberTable_support p hp base particle obs hj hi
  exact ⟨ω, hbase, hω, hobs⟩

/-- The completed conditional particle/observation tables still mix exactly
to the original table; the entire original sample has been retained. -/
lemma completeFiberTable_mixture (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) (i : I) (g : G) :
    (∑ j, fiberMass p base j * observationTransportTable (completeFiberLaw p base j) particle obs i g) =
      observationTransportTable p particle obs i g := by
  unfold observationTransportTable pushTable
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hω : (particle ω, obs ω) = (i, g)
  · simp only [ite_eq_left hω]
    exact completeFiberLaw_mixture p hp base ω
  · simp only [ite_eq_right hω, sum_const_zero]

/-- The tag/particle law in root composition is precisely the pushforward
of the same original law onto that particle and tag. -/
lemma completeFiberTable_particle_joint (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) (i : I) (j : J) :
    fiberMass p base j * (∑ g, observationTransportTable (completeFiberLaw p base j) particle obs i g) =
      observationTransportTable p particle base i j := by
  rw [observationTransportTable_row]
  unfold observationTransportTable pushTable fiberMass
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases hi : particle ω = i
  · simp only [ite_eq_left hi, Prod.mk.injEq, hi, true_and]
    exact completeFiberLaw_factor p hp base j ω
  · simp only [ite_eq_right hi, mul_zero, Prod.mk.injEq, hi, false_and, ite_false]

lemma completeFiberParticleLaw_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) (j : J) (i : I) :
    0 ≤ completeFiberParticleLaw p base particle obs j i :=
  sum_nonneg (fun g _ => observationTransportTable_nonneg (completeFiberLaw p base j)
    (completeFiberLaw_nonneg p hp base j) particle obs i g)

lemma completeFiberParticleLaw_prob (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) (j : J) :
    (∑ i, completeFiberParticleLaw p base particle obs j i) = 1 :=
  observationTransportTable_prob (completeFiberLaw p base j) (completeFiberLaw_prob p hp1 base j) particle obs

lemma completeFiberParticleLaw_mixture (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G) (i : I) :
    (∑ j, fiberMass p base j * completeFiberParticleLaw p base particle obs j i) =
      ∑ g, observationTransportTable p particle obs i g := by
  unfold completeFiberParticleLaw completeFiberTable
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [completeFiberTable_mixture p hp base particle obs]

end Tables

section Scores

variable {I G C : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype C]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Probability-completing null fibers retains the exact conditional-score
mean, now indexed by the whole finite tag alphabet as root composition needs. -/
theorem completeFiberTable_score_mean (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → I) (obs : Ω → G)
    (timeCode : G → C) (time : C → ℝ) (htime : Function.Injective time)
    (ρ : ℝ) (w : G → ℝ) :
    (∑ ω, p ω * w (obs ω)) -
        Submission.Lib.BR3PacketFinite.Information.information
          (Submission.Lib.BR3PacketFinite.Information.tableMeasure p) particle obs base / Real.log (1 / ρ) +
        2 * Submission.Lib.BR3PacketFinite.Information.conditional
          (Submission.Lib.BR3PacketFinite.Information.tableMeasure p) (fun ω => timeCode (obs ω))
          (fun ω => (particle ω, base ω)) / Real.log (1 / ρ) =
      ∑ j, fiberMass p base j * transportScore ρ w (completeFiberTable p base particle obs j)
        (completeFiberParticleLaw p base particle obs j) (time ∘ timeCode) := by
  rw [conditional_transport_score_eq_mean p hp hp1 particle obs base timeCode time htime ρ w]
  calc
    _ = ∑ j ∈ univ.image base, fiberMass p base j *
        transportScore ρ w (completeFiberTable p base particle obs j)
          (completeFiberParticleLaw p base particle obs j) (time ∘ timeCode) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : 0 < fiberMass p base j
      · have heq : completeFiberParticleLaw p base particle obs j =
            fun i => ∑ g, observationTransportTable (Obs.condLaw p base j) particle obs i g := by
          funext i
          unfold completeFiberParticleLaw completeFiberTable completeFiberLaw
          rw [ite_eq_left hj]
        rw [heq]
        simp only [completeFiberTable, completeFiberLaw, ite_eq_left hj]
      · have hj0 := le_antisymm (le_of_not_gt hj) (fiberMass_nonneg p base hp j)
        rw [hj0, zero_mul, zero_mul]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hj0 : fiberMass p base j = 0 := by
        unfold fiberMass
        apply sum_eq_zero
        intro ω _
        exact ite_eq_right (fun hh => hj (mem_image.mpr ⟨ω, mem_univ _, hh⟩))
      rw [hj0, zero_mul]

end Scores

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
