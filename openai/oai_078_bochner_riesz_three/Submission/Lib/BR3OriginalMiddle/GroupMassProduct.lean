/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/GroupMassProduct.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o211, session x0838,
revision b82b85f9, file
Submission/Obl/br3_affine_block_law_closure_rules/GroupProducts.lean.
The source attribution to o134/x0484 is retained below.
-/

import Submission.Lib.BR3FiniteCore.Floor

/-!
The summation argument in `mass_le_product` is adapted from this LOT tree,
o134, session x0484, branch x0484 at 2f33578e, file
Submission/Obl/br3_selected_critical_information_profile/BinProduct.lean,
`colMass_le_of_product`. That file states it was written from the supplied
Section 7 and Mathlib. Here the number of groups is arbitrary, as needed
for tied clocks.
-/

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore

/-- Sum a pointwise tuple-product bound over any family of group windows. -/
theorem mass_le_product {Ω ι S : Type*} [Fintype Ω] [Fintype ι] [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (b : Ω → ι → S) {c K : ℝ} (hc : 0 ≤ c)
    (hprod : ∀ t : ι → S, fiberIn p univ b t * c ≤
      K * ∏ i, fiberIn p univ (fun ω => b ω i) (t i))
    (T : ι → Finset S) (E : Finset Ω)
    (hE : ∀ ω ∈ E, 0 < p ω → ∀ i, b ω i ∈ T i) :
    (∑ ω ∈ E, p ω) * c ≤ K * ∏ i, ∑ t ∈ T i, fiberIn p univ (fun ω => b ω i) t := by
  classical
  have h1 : (∑ ω ∈ E, p ω) ≤
      ∑ ω ∈ univ.filter (fun ω => b ω ∈ Fintype.piFinset T), p ω := by
    calc
      _ = ∑ ω ∈ E.filter (fun ω => 0 < p ω), p ω := by
        rw [sum_filter]
        apply sum_congr rfl
        intro ω hω
        split_ifs with h
        · rfl
        · exact le_antisymm (not_lt.mp h) (hp ω)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ω hω
          obtain ⟨hωE, hωpos⟩ := mem_filter.mp hω
          exact mem_filter.mpr ⟨mem_univ ω, Fintype.mem_piFinset.mpr (hE ω hωE hωpos)⟩
        · intro ω _ _
          exact hp ω
  have h2 : (∑ ω ∈ univ.filter (fun ω => b ω ∈ Fintype.piFinset T), p ω) =
      ∑ t ∈ Fintype.piFinset T, fiberIn p univ b t := by
    unfold fiberIn
    rw [← sum_fiberwise_of_maps_to
      (s := univ.filter (fun ω => b ω ∈ Fintype.piFinset T)) (t := Fintype.piFinset T)
      (g := b) (fun ω hω => (mem_filter.mp hω).2)]
    apply sum_congr rfl
    intro t ht
    rw [filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
  have h3 : (∑ t ∈ Fintype.piFinset T, fiberIn p univ b t) * c ≤
      K * ∑ t ∈ Fintype.piFinset T, ∏ i, fiberIn p univ (fun ω => b ω i) (t i) := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum (fun t _ => hprod t)
  have h4 : (∑ t ∈ Fintype.piFinset T, ∏ i, fiberIn p univ (fun ω => b ω i) (t i)) =
      ∏ i, ∑ t ∈ T i, fiberIn p univ (fun ω => b ω i) t :=
    (prod_univ_sum T (fun i t => fiberIn p univ (fun ω => b ω i) t)).symm
  calc
    _ ≤ (∑ ω ∈ univ.filter (fun ω => b ω ∈ Fintype.piFinset T), p ω) * c :=
      mul_le_mul_of_nonneg_right h1 hc
    _ = (∑ t ∈ Fintype.piFinset T, fiberIn p univ b t) * c := by rw [h2]
    _ ≤ _ := by rw [← h4]; exact h3

end Submission.Lib.BR3OriginalMiddle
