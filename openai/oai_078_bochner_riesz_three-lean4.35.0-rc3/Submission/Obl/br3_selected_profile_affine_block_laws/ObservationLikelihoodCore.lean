/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationLikelihoodCore.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ObservationLikelihoodCore.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationLikelihoodCore.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCoreMass

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Natural-log divergence on the OBSERVATION space, with all original
incidences having the same observed symbol aggregated first. -/
noncomputable def observationDivergence {S : Type*} [Fintype S] [DecidableEq S]
    (p : Ω → ℝ) (x : Ω → S) (Λ : S → ℝ) : ℝ :=
  ∑ s, fiberIn p univ x s * (Real.log (fiberIn p univ x s) - Real.log (Λ s))

theorem observation_likelihood_tail_pullback {S : Type*} [Fintype S] [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (x : Ω → S) (Λ : S → ℝ)
    (hΛ : ∀ s, 0 ≤ Λ s) (hΛ1 : ∑ s, Λ s ≤ 1)
    (hac : ∀ s, Λ s = 0 → fiberIn p univ x s = 0) {v : ℝ} (hv : 0 < v) :
    setMass p (univ.filter (fun ω => Real.exp v * Λ (x ω) < fiberIn p univ x (x ω))) ≤
      (observationDivergence p x Λ + 1) / v := by
  let B := univ.filter (fun s => Real.exp v * Λ s < fiberIn p univ x s)
  have hmass : setMass p (univ.filter (fun ω => Real.exp v * Λ (x ω) < fiberIn p univ x (x ω))) =
      ∑ s ∈ B, fiberIn p univ x s := by
    simpa only [B, mem_filter, mem_univ, true_and] using finiteCore_pullback_mass p x B
  rw [hmass]
  exact likelihood_tail (fun s => fiberIn p univ x s) Λ (fun s => fiberIn_nonneg hp _ _ s) hΛ hΛ1 hac hv

/-- A likelihood bound on a pulled-back allowed set bounds the full
retained marginal, including values not represented in the retained set. -/
theorem retained_observation_le_reference {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (T : Finset Ω) (x : Ω → S) (Λ : S → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hΛ : ∀ s, 0 ≤ Λ s)
    (hallowed : ∀ ω ∈ T, fiberIn p univ x (x ω) ≤ K * Λ (x ω)) (s : S) :
    fiberIn p T x s ≤ K * Λ s := by
  by_cases hpos : 0 < fiberIn p T x s
  · obtain ⟨ω, hωT, hωs, _⟩ := exists_of_fiberIn_pos hpos
    have h := hallowed ω hωT
    rw [hωs] at h
    exact (fiberIn_mono hp (subset_univ T) x s).trans h
  · exact (le_of_not_gt hpos).trans (mul_nonneg hK (hΛ s))

/-- One retained finite core carries BOTH observation likelihood bounds
and every listed marginal floor. The likelihood restrictions are pulled
back from their own observation spaces to the SAME original law before
the marginal deletion step. No labelwise divergence or alphabet-size
bound is assumed. -/
theorem exists_two_observation_likelihood_core
    {S T ι : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, DecidableEq (V i)]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → S) (y : Ω → T) (Λ : S → ℝ) (Γ : T → ℝ)
    (hΛ : ∀ s, 0 ≤ Λ s) (hΓ : ∀ t, 0 ≤ Γ t)
    (hΛ1 : ∑ s, Λ s ≤ 1) (hΓ1 : ∑ t, Γ t ≤ 1)
    (hacΛ : ∀ s, Λ s = 0 → fiberIn p univ x s = 0)
    (hacΓ : ∀ t, Γ t = 0 → fiberIn p univ y t = 0)
    (F : ∀ i, Ω → V i) (H : Finset Ω) {ζ v δ : ℝ}
    (hH : 1 - ζ ≤ setMass p H) (hv : 0 < v) (hδ : 0 ≤ δ) :
    ∃ A : Finset Ω, A ⊆ H ∧
      1 - ζ - (observationDivergence p x Λ + observationDivergence p y Γ + 2) / v -
        δ * Fintype.card ι ≤ setMass p A ∧
      (∀ i s, fiberIn p A (F i) s = 0 ∨ δ * fiberIn p univ (F i) s ≤ fiberIn p A (F i) s) ∧
      (∀ s, fiberIn p A x s ≤ Real.exp v * Λ s) ∧
      (∀ t, fiberIn p A y t ≤ Real.exp v * Γ t) ∧
      (∀ ω ∈ A, fiberIn p univ x (x ω) ≤ Real.exp v * Λ (x ω) ∧
        fiberIn p univ y (y ω) ≤ Real.exp v * Γ (y ω)) := by
  classical
  let bad₁ (ω : Ω) := Real.exp v * Λ (x ω) < fiberIn p univ x (x ω)
  let bad₂ (ω : Ω) := Real.exp v * Γ (y ω) < fiberIn p univ y (y ω)
  let allowed := H.filter (fun ω => ¬bad₁ ω ∧ ¬bad₂ ω)
  have h₁ := observation_likelihood_tail_pullback p hp x Λ hΛ hΛ1 hacΛ hv
  have h₂ := observation_likelihood_tail_pullback p hp y Γ hΓ hΓ1 hacΓ hv
  have hdel := finiteCore_delete_two_events p hp H bad₁ bad₂
  have hallowed : 1 - ζ - (observationDivergence p x Λ + observationDivergence p y Γ + 2) / v ≤
      setMass p allowed := by
    linear_combination hH + hdel + h₁ + h₂
  obtain ⟨A, hA, hfloors, hloss⟩ := exists_floor_restriction p hp F
    (fun i => fiberIn p univ (F i)) (fun i s => fiberIn_nonneg hp _ _ s)
    (fun i B => finiteCore_marginal_sum_le p hp hp1 (F i) B) hδ allowed
  refine ⟨A, hA.trans (filter_subset _ _), ?_, hfloors, ?_, ?_, ?_⟩
  · linear_combination hallowed + hloss
  · apply retained_observation_le_reference p hp A x Λ (Real.exp_pos v).le hΛ
    intro ω hω
    exact le_of_not_gt (mem_filter.mp (hA hω)).2.1
  · apply retained_observation_le_reference p hp A y Γ (Real.exp_pos v).le hΓ
    intro ω hω
    exact le_of_not_gt (mem_filter.mp (hA hω)).2.2
  · intro ω hω
    exact ⟨le_of_not_gt (mem_filter.mp (hA hω)).2.1,
      le_of_not_gt (mem_filter.mp (hA hω)).2.2⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
