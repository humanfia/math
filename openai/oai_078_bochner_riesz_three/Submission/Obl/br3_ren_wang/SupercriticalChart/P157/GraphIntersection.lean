-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/GraphIntersection.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Mathlib

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/GraphIntersection.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset

/-- Intersect finitely many retained incidence graphs. The total loss is
the SUM of their original mass losses; point rows are never equalized or
renormalized between scales. -/
theorem simultaneous_retained_graphs {X Y J : Type*}
    (P : Finset X) (T : X → Finset Y) (K : Finset J)
    (V : J → X → Finset Y) (ε : J → ℝ)
    (hV : ∀ k ∈ K, ∀ x ∈ P, V k x ⊆ T x)
    (hmass : ∀ k ∈ K,
      (1 - ε k) * (∑ x ∈ P, ((T x).card : ℝ)) ≤ ∑ x ∈ P, ((V k x).card : ℝ)) :
    ∃ W : X → Finset Y,
      (∀ x ∈ P, W x ⊆ T x) ∧
      (1 - ∑ k ∈ K, ε k) * (∑ x ∈ P, ((T x).card : ℝ)) ≤
        ∑ x ∈ P, ((W x).card : ℝ) ∧
      ∀ k ∈ K, ∀ x ∈ P, W x ⊆ V k x := by
  classical
  let I : ℝ := ∑ x ∈ P, ((T x).card : ℝ)
  let W := fun x => T x \ K.biUnion (fun k => T x \ V k x)
  have hbad (k : J) (hk : k ∈ K) :
      (∑ x ∈ P, ((T x \ V k x).card : ℝ)) ≤ ε k * I := by
    have hpart : (∑ x ∈ P, ((T x \ V k x).card : ℝ)) +
        (∑ x ∈ P, ((V k x).card : ℝ)) = I := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have hh := card_sdiff_add_card_inter (T x) (V k x)
      rw [inter_eq_right.mpr (hV k hk x hx)] at hh
      exact_mod_cast hh
    have hh := hmass k hk
    change (1 - ε k) * I ≤ _ at hh
    linarith only [hpart, hh]
  have hpoint (x : X) (hx : x ∈ P) :
      ((T x).card : ℝ) ≤ (W x).card + ∑ k ∈ K, ((T x \ V k x).card : ℝ) := by
    have hcover : T x ⊆ W x ∪ K.biUnion (fun k => T x \ V k x) := by
      intro l hl
      by_cases hh : l ∈ K.biUnion (fun k => T x \ V k x)
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hl, hh⟩)
    have hcount : (T x).card ≤ (W x).card + ∑ k ∈ K, (T x \ V k x).card := by
      calc _ ≤ (W x ∪ K.biUnion (fun k => T x \ V k x)).card := card_le_card hcover
        _ ≤ (W x).card + (K.biUnion (fun k => T x \ V k x)).card := card_union_le _ _
        _ ≤ _ := Nat.add_le_add_left card_biUnion_le _
    exact_mod_cast hcount
  have hsum : I ≤ (∑ x ∈ P, ((W x).card : ℝ)) +
      ∑ k ∈ K, ∑ x ∈ P, ((T x \ V k x).card : ℝ) := by
    calc I ≤ ∑ x ∈ P, (((W x).card : ℝ) + ∑ k ∈ K, ((T x \ V k x).card : ℝ)) :=
          sum_le_sum hpoint
      _ = _ := by rw [sum_add_distrib, sum_comm]
  have hbudget : (∑ k ∈ K, ∑ x ∈ P, ((T x \ V k x).card : ℝ)) ≤
      (∑ k ∈ K, ε k) * I := by
    calc _ ≤ ∑ k ∈ K, ε k * I := sum_le_sum hbad
      _ = _ := (sum_mul _ _ _).symm
  refine ⟨W, fun _ _ => sdiff_subset, ?_, ?_⟩
  · have hh := hsum.trans (add_le_add (le_refl _) hbudget)
    change (1 - ∑ k ∈ K, ε k) * I ≤ _
    linarith only [hh]
  · intro k hk x _ l hl
    by_contra hn
    have hbadmem : l ∈ K.biUnion (fun j => T x \ V j x) :=
      mem_biUnion.mpr ⟨k, hk, mem_sdiff.mpr ⟨(mem_sdiff.mp hl).1, hn⟩⟩
    exact (mem_sdiff.mp hl).2 hbadmem

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
