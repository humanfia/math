import Submission.Obl.hs304_escape_commutators.Comparison

namespace Submission.Obl.hs304_escape_commutators

open Set Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation by a compact set sends a sufficiently small common neighbourhood into
any given identity neighbourhood. -/
theorem exists_nhds_uniform_conjugation {L K : Set G} (hL : IsCompact L)
    (hK : K ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ ∀ z ∈ L, ∀ x ∈ V, z⁻¹ * x * z ∈ K := by
  let S : Set (G × G) := {p | p.1⁻¹ * p.2 * p.1 ∈ K}
  have hc : Continuous (fun p : G × G => p.1⁻¹ * p.2 * p.1) :=
    (continuous_fst.inv.mul continuous_snd).mul continuous_fst
  have hS : S ∈ (𝓝ˢ L) ×ˢ 𝓝 (1 : G) := by
    apply hL.mem_nhdsSet_prod_of_forall
    intro z hz
    have hSz : S ∈ 𝓝 (z, (1 : G)) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hK)
    simpa only [nhds_prod_eq] using hSz
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hS
  refine ⟨V, hV, ?_⟩
  intro z hz x hx
  exact hUV (show (z, x) ∈ U ×ˢ V from ⟨subset_of_mem_nhdsSet hU hz, hx⟩)

/-- On every compact set of conjugators, every escape gauge has a common global
linear conjugation bound. -/
theorem exists_uniform_conjugation_bound [T2Space G] {K : Set G} {q : G → ℝ}
    (hKc : IsCompact K) (hK : K ∈ 𝓝 (1 : G))
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    {L : Set G} (hL : IsCompact L) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ z ∈ L, ∀ x : G, q (z⁻¹ * x * z) ≤ E * q x := by
  obtain ⟨V, hV, hVK⟩ := exists_nhds_uniform_conjugation hL hK
  obtain ⟨N, hN, hNV⟩ := exists_powerWindow_subset hKc hK hsymm hNSS hV
  refine ⟨(N : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) N], ?_⟩
  intro z hz x
  let W : Set G := {y | z⁻¹ * y * z ∈ K}
  have hW : powerWindow K N ⊆ W := fun y hy => hVK z hz y (hNV hy)
  have hconjpow (y : G) (i : ℕ) :
      (z⁻¹ * y * z) ^ i = z⁻¹ * y ^ i * z := by
    simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj z⁻¹) y i).symm
  have hr : WindowCharacterization W (fun y => q (z⁻¹ * y * z)) := by
    intro y n
    have hw : y ∈ powerWindow W n ↔ z⁻¹ * y * z ∈ powerWindow K n := by
      simp only [powerWindow, W, mem_ofPred_eq, hconjpow]
    exact hw.trans (hq _ n)
  exact gauge_le_mul_of_powerWindow_subset (mem_of_mem_nhds hK) hsymm hNSS hq0
    (fun y => hq0 _) hq hr hN hW x

end Submission.Obl.hs304_escape_commutators
