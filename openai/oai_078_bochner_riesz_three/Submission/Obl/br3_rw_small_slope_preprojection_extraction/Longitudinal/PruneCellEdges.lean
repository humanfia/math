/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/PruneCellEdges.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.DenseSubfibers

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators

/-- Remove the bad line incidences in every cell at finitely many
scales. The loss is the sum of the cellwise budgets, independent of the
number of cells or lines. -/
theorem prune_cellwise_edges {I X J B : Type*} [DecidableEq X] [DecidableEq B]
    (P : Finset I) (T : I → Finset X) (K : Finset J)
    (cell : J → I → B) (H : J → B → Finset X) (m : ℕ) {ζ : ℝ}
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hbad : ∀ k ∈ K, ∀ i ∈ P.image (cell k),
      (∑ x ∈ P.filter (fun x => cell k x = i), ((T x ∩ H k i).card : ℝ)) ≤
        ζ * (P.filter (fun x => cell k x = i)).card * m) :
    ∃ W : I → Finset X,
      (∀ x ∈ P, W x ⊆ T x) ∧
      (1 - (K.card : ℝ) * ζ) * (P.card : ℝ) * m ≤
        ∑ x ∈ P, ((W x).card : ℝ) ∧
      ∀ k ∈ K, ∀ x ∈ P, Disjoint (W x) (H k (cell k x)) := by
  classical
  let W : I → Finset X := fun x => T x \ K.biUnion (fun k => H k (cell k x))
  have hscale (k : J) (hk : k ∈ K) :
      (∑ x ∈ P, ((T x ∩ H k (cell k x)).card : ℝ)) ≤ ζ * (P.card : ℝ) * m := by
    calc
      _ = ∑ i ∈ P.image (cell k),
          ∑ x ∈ P.filter (fun x => cell k x = i),
            ((T x ∩ H k (cell k x)).card : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun x hx => Finset.mem_image_of_mem (cell k) hx) _).symm
      _ = ∑ i ∈ P.image (cell k),
          ∑ x ∈ P.filter (fun x => cell k x = i), ((T x ∩ H k i).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ ≤ ∑ i ∈ P.image (cell k), ζ * (P.filter (fun x => cell k x = i)).card * m :=
        Finset.sum_le_sum (hbad k hk)
      _ = ζ * (P.card : ℝ) * m := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        congr 2
        exact_mod_cast (Finset.card_eq_sum_card_image (cell k) P).symm
  have hpoint (x : I) (hx : x ∈ P) :
      (m : ℝ) ≤ ((W x).card : ℝ) + ∑ k ∈ K, ((T x ∩ H k (cell k x)).card : ℝ) := by
    have hcover : T x ⊆ W x ∪ K.biUnion (fun k => T x ∩ H k (cell k x)) := by
      intro l hl
      by_cases hh : l ∈ K.biUnion (fun k => H k (cell k x))
      · obtain ⟨k, hk, hlk⟩ := Finset.mem_biUnion.mp hh
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_inter.mpr ⟨hl, hlk⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, hh⟩)
    have hh := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    rw [hcard x hx] at hh
    exact_mod_cast hh
  have hsum := Finset.sum_le_sum hpoint
  have hbudget : (∑ x ∈ P, ∑ k ∈ K, ((T x ∩ H k (cell k x)).card : ℝ)) ≤
      (K.card : ℝ) * (ζ * (P.card : ℝ) * m) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _k ∈ K, ζ * (P.card : ℝ) * m := Finset.sum_le_sum hscale
      _ = _ := by simp
  refine ⟨W, (fun _ _ => Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith only [hsum, hbudget]
  · intro k hk x hx
    apply Finset.disjoint_left.mpr
    intro l hlW hlH
    exact (Finset.mem_sdiff.mp hlW).2 (Finset.mem_biUnion.mpr ⟨k, hk, hlH⟩)

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
