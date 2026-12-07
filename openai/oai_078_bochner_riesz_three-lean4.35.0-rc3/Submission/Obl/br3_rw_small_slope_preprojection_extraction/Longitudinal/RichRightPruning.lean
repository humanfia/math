/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/RichRightPruning.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_bourgain_subset_projection.SumProduct02

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators

/-- Removing all right vertices of degree below `a` costs at most
`a * #U` edges. Retained right fibers are kept in full. -/
theorem prune_low_right_degrees {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (F : X → Finset Y) (U : Finset Y) {a : ℝ}
    (ha : 0 ≤ a) (hFU : ∀ x ∈ P, F x ⊆ U) :
    ∃ H : Finset Y, H ⊆ U ∧
      (∑ x ∈ P, ((F x).card : ℝ)) - a * U.card ≤
        ∑ x ∈ P, ((F x ∩ H).card : ℝ) ∧
      (∀ y ∈ H, a ≤ ((P.filter (fun x => y ∈ F x)).card : ℝ)) ∧
      (∀ y ∈ H, P.filter (fun x => y ∈ F x ∩ H) =
        P.filter (fun x => y ∈ F x)) := by
  classical
  let H := U.filter (fun y => a ≤ ((P.filter (fun x => y ∈ F x)).card : ℝ))
  have hsub : H ⊆ U := Finset.filter_subset _ _
  have hlow : ∀ y ∈ U \ H,
      ((P.filter (fun x => y ∈ F x)).card : ℝ) ≤ a := by
    intro y hy
    obtain ⟨hyU, hyH⟩ := Finset.mem_sdiff.mp hy
    exact (lt_of_not_ge (fun hh => hyH (Finset.mem_filter.mpr ⟨hyU, hh⟩))).le
  have hremoved : (∑ x ∈ P, ((F x \ H).card : ℝ)) ≤ a * U.card := by
    have hcount := Submission.Obl.br3_bourgain_subset_projection.SP.sum_finite_relation_card
      P (U \ H) (fun x y => y ∈ F x)
    have heq : ∀ x ∈ P, (U \ H).filter (fun y => y ∈ F x) = F x \ H := by
      intro x hx
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · tauto
      · intro hy
        exact ⟨⟨hFU x hx hy.1, hy.2⟩, hy.1⟩
    calc
      _ = ∑ y ∈ U \ H, ((P.filter (fun x => y ∈ F x)).card : ℝ) := by
        calc
          _ = ∑ x ∈ P, (((U \ H).filter (fun y => y ∈ F x)).card : ℝ) :=
            Finset.sum_congr rfl (fun x hx => by rw [heq x hx])
          _ = _ := by
            convert hcount using 1 <;>
              (apply Finset.sum_congr rfl; intro x hx; congr 2; ext y;
                simp only [Finset.mem_filter])
      _ ≤ ∑ _y ∈ U \ H, a := Finset.sum_le_sum hlow
      _ = a * ((U \ H).card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset) ha
  have hsum : (∑ x ∈ P, ((F x ∩ H).card : ℝ)) +
      (∑ x ∈ P, ((F x \ H).card : ℝ)) = ∑ x ∈ P, ((F x).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact_mod_cast Finset.card_inter_add_card_sdiff (F x) H
  refine ⟨H, hsub, by linarith, (fun y hy => (Finset.mem_filter.mp hy).2), ?_⟩
  intro y hy
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, hy, and_true]

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
