import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_escape_window_topology
import Submission.Obl.hs304_escape_cutoff_decay
import Submission.Obl.hs304_escape_products.Cutoff
import Submission.Obl.hs304_escape_products.Power
set_option linter.unusedVariables false

/-!
# `Submission.hs304_escape_products`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_escape_products`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_escape_products/`
belong to this obligation.
-/

namespace Submission.Obl.hs304_escape_products

/-- Shrinking an NSS neighbourhood to a compact symmetric neighbourhood
preserves the absence of nontrivial subgroups. -/
theorem exists_compact_symmetric_nss
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (hNSS : ∃ U ∈ nhds (1 : G),
      ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :
    ∃ K : Set G, IsCompact K ∧ K ∈ nhds (1 : G) ∧
      (∀ x : G, x ∈ K ↔ x⁻¹ ∈ K) ∧
      (∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) := by
  obtain ⟨U, hU, hUS⟩ := hNSS
  obtain ⟨C, hC, hCc, hCU⟩ :=
    exists_mem_nhds_isCompact_mapsTo (f := fun x : G => x) continuous_id hU
  let K : Set G := C ∩ Inv.inv ⁻¹' C
  have hKi : Inv.inv ⁻¹' C ∈ nhds (1 : G) := by
    exact (show ContinuousAt (Inv.inv : G → G) (1 : G) from
      continuous_inv.continuousAt).preimage_mem_nhds (by simpa using hC)
  refine ⟨K, hCc.inter_right (hCc.isClosed.preimage continuous_inv),
    Filter.inter_mem hC hKi, ?_, ?_⟩
  · intro x
    change (x ∈ C ∧ x⁻¹ ∈ C) ↔ (x⁻¹ ∈ C ∧ (x⁻¹)⁻¹ ∈ C)
    simp only [inv_inv, and_comm]
  · intro H hHK
    exact hUS H (fun x hx => hCU (hHK hx).1)

end Submission.Obl.hs304_escape_products

theorem Submission.hs304_escape_products : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G], (∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) → ∃ (K : Set G) (q : G → ℝ) (A s P : ℝ), IsCompact K ∧ K ∈ nhds (1 : G) ∧ (∀ x : G, x ∈ K ↔ x⁻¹ ∈ K) ∧ (∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) ∧ (∀ x : G, 0 ≤ q x) ∧ (∀ x : G, q x = 0 ↔ x = 1) ∧ (∀ x : G, q x⁻¹ = q x) ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * q x ≤ 1) ∧ Filter.Tendsto q (nhds (1 : G)) (nhds (0 : ℝ)) ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | q x < ε} ⊆ U) ∧ 1 ≤ A ∧ 0 < s ∧ 1 ≤ P ∧ (∀ L : List G, q L.prod ≤ A * (L.map q).sum) ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → q (x ^ i) < s) → (n : ℝ) * q x ≤ P * q (x ^ n)) := by
  intro G _ _ _ _ _ _ hNSS
  obtain ⟨K, hKc, hK, hKsymm, hKNSS⟩ :=
    Submission.Obl.hs304_escape_products.exists_compact_symmetric_nss hNSS
  obtain ⟨q, hq, hqzero, hqinv, hwindow, hqtendsto, hqbasis⟩ :=
    Submission.hs304_escape_window_topology K hKc hK hKsymm hKNSS
  obtain ⟨f, D, hf1, hfsupp, hD, _hfcont, hdecay⟩ :=
    Submission.hs304_escape_cutoff_decay K hKc hK hKsymm hKNSS
  have hDnonneg : 0 ≤ D := le_trans zero_le_one hD
  have hA : 1 ≤ 2 * D := by linarith
  have hdiff :=
    Submission.Obl.hs304_escape_products.cutoff_difference_of_window_decay
      K q f D (mem_of_mem_nhds hK) hDnonneg hq hwindow hdecay
  have hprod := Submission.Obl.hs304_escape_products.product_bound_of_cutoff
    K q f (2 * D) (by positivity) hq hwindow hf1 hfsupp hdiff
  refine ⟨K, q, 2 * D, 1 / (4 * (2 * D)), 4 * (2 * D),
    hKc, hK, hKsymm, hKNSS, hq, hqzero, hqinv, hwindow,
    hqtendsto, hqbasis, hA, ?_, ?_, hprod, ?_⟩
  · positivity
  · linarith
  · exact Submission.Obl.hs304_escape_products.power_bound_of_product_bound
      K q (2 * D) hA hq hwindow hprod
