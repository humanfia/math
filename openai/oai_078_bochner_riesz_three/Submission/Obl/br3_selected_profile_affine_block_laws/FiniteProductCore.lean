/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteProductCore.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteProductCore.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteProductCore.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteProductReferences

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

universe u

/-- The floor list includes both independent marginals, every labelled
coordinate, and all additional prefixes chosen before the restriction. -/
abbrev productCoreFloorIndex (k : ℕ) (ι : Type*) := (Unit ⊕ Unit) ⊕ (Fin k ⊕ ι)

def productCoreFloorValue {ι : Type*} (P Θ Q : Type u) (V : ι → Type u) (k : ℕ) :
    productCoreFloorIndex k ι → Type _
  | .inl (.inl _) => P
  | .inl (.inr _) => Θ
  | .inr (.inl _) => Θ × Q
  | .inr (.inr i) => V i

def productCoreFloorObservation {Ω ι : Type*} {P Θ Q : Type u} {V : ι → Type u} {k : ℕ}
    (particle : Ω → P) (θ : Ω → Θ) (C : Fin k → Ω → Q) (F : ∀ i, Ω → V i) :
    ∀ i : productCoreFloorIndex k ι, Ω → productCoreFloorValue P Θ Q V k i
  | .inl (.inl _) => particle
  | .inl (.inr _) => θ
  | .inr (.inl j) => fun ω => (θ ω, C j ω)
  | .inr (.inr i) => F i

/-- One actual finite restriction has the pair and conditional-coordinate
product inequalities with its OWN marginals, and simultaneous floors on
all requested prefixes. The two divergence terms are on the ORIGINAL
observed laws, before restriction or normalization. -/
theorem exists_finite_product_core
    {Ω ι : Type*} {P Θ Q : Type u} [Fintype Ω] [Fintype P] [Fintype Θ] [Fintype Q] [Fintype ι]
    [dP : DecidableEq P] [dΘ : DecidableEq Θ] [dQ : DecidableEq Q]
    {V : ι → Type u} [dV : ∀ i, DecidableEq (V i)] {k : ℕ} (hk : 0 < k)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → P) (θ : Ω → Θ) (C : Fin k → Ω → Q)
    (F : ∀ i, Ω → V i) (H : Finset Ω) {ζ v δ : ℝ}
    (hH : 1 - ζ ≤ setMass p H) (hv : 0 < v) (hδ : 0 < δ) :
    ∃ A : Finset Ω, A ⊆ H ∧
      1 - ζ - (observationDivergence p (fun ω => (particle ω, θ ω))
        (pairProductReference p particle θ) +
        observationDivergence p (fun ω => (θ ω, fun j => C j ω))
        (coordinateProductReference p θ C) + 2) / v -
        δ * (k + 2 + Fintype.card ι) ≤ setMass p A ∧
      (∀ x t, fiberIn p A (fun ω => (particle ω, θ ω)) (x, t) ≤
        Real.exp v / δ ^ 2 * fiberIn p A particle x * fiberIn p A θ t) ∧
      (∀ t q, fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, q) *
        fiberIn p A θ t ^ (k - 1) ≤
        Real.exp v / δ ^ k * ∏ j, fiberIn p A (fun ω => (θ ω, C j ω)) (t, q j)) ∧
      (∀ i s, fiberIn p A (F i) s = 0 ∨ δ * fiberIn p univ (F i) s ≤ fiberIn p A (F i) s) ∧
      (∀ x, fiberIn p A particle x = 0 ∨ δ * fiberIn p univ particle x ≤ fiberIn p A particle x) ∧
      (∀ t, fiberIn p A θ t = 0 ∨ δ * fiberIn p univ θ t ≤ fiberIn p A θ t) ∧
      (∀ j t q, fiberIn p A (fun ω => (θ ω, C j ω)) (t, q) = 0 ∨
        δ * fiberIn p univ (fun ω => (θ ω, C j ω)) (t, q) ≤
          fiberIn p A (fun ω => (θ ω, C j ω)) (t, q)) := by
  classical
  letI : ∀ i : productCoreFloorIndex k ι, DecidableEq (productCoreFloorValue P Θ Q V k i) :=
    fun i => match i with
    | .inl (.inl _) => dP
    | .inl (.inr _) => dΘ
    | .inr (.inl _) => @instDecidableEqProd Θ Q dΘ dQ
    | .inr (.inr i) => dV i
  obtain ⟨A, hAH, hmass, hfloor, _, _, hlik⟩ := exists_two_observation_likelihood_core
    p hp hp1 (fun ω => (particle ω, θ ω)) (fun ω => (θ ω, fun j => C j ω))
    (pairProductReference p particle θ) (coordinateProductReference p θ C)
    (pairProductReference_nonneg p hp particle θ) (coordinateProductReference_nonneg p hp θ C)
    (pairProductReference_total p hp1 particle θ).le (coordinateProductReference_total p hp1 θ C).le
    (pairProductReference_ac p hp particle θ) (coordinateProductReference_ac p hp θ C)
    (productCoreFloorObservation particle θ C F) H hH hv hδ.le
  have hP : ∀ x, fiberIn p A particle x = 0 ∨
      δ * fiberIn p univ particle x ≤ fiberIn p A particle x := by
    simpa only [productCoreFloorObservation, productCoreFloorValue] using hfloor (.inl (.inl ()))
  have hθ : ∀ t, fiberIn p A θ t = 0 ∨ δ * fiberIn p univ θ t ≤ fiberIn p A θ t := by
    simpa only [productCoreFloorObservation, productCoreFloorValue] using hfloor (.inl (.inr ()))
  have hcoords : ∀ j t q, fiberIn p A (fun ω => (θ ω, C j ω)) (t, q) = 0 ∨
      δ * fiberIn p univ (fun ω => (θ ω, C j ω)) (t, q) ≤
        fiberIn p A (fun ω => (θ ω, C j ω)) (t, q) := by
    intro j t q
    simpa only [productCoreFloorObservation, productCoreFloorValue] using hfloor (.inr (.inl j)) (t, q)
  refine ⟨A, hAH, ?_, ?_, ?_, ?_, hP, hθ, hcoords⟩
  · simpa only [productCoreFloorIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two, add_assoc, add_comm, add_left_comm] using hmass
  · intro x t
    apply pair_product_of_floors hp univ A (subset_univ A) particle θ (Real.exp_pos v).le hδ
      (fun ω hω _ => ?_) hP hθ x t
    simpa only [pairProductReference, mul_assoc] using (hlik ω hω).1
  · intro t q
    apply coord_product_of_floors hp univ A (subset_univ A) θ C (Real.exp_pos v).le hδ
      (fun ω hω hpos => ?_) hcoords t q
    have hθpos : 0 < fiberIn p univ θ (θ ω) := by
      rw [finiteCore_fiberIn_eq_information]
      exact Submission.Lib.BR3PacketFinite.Information.fiber_mass_pos p hp θ ω hpos
    have h := mul_le_mul_of_nonneg_right (hlik ω hω).2 (pow_nonneg hθpos.le (k - 1))
    rw [mul_assoc, coordinateProductReference_balance hk p θ C (θ ω) (fun j => C j ω) hθpos.ne'] at h
    exact h
  · intro i s
    simpa only [productCoreFloorObservation, productCoreFloorValue] using hfloor (.inr (.inr i)) s

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
