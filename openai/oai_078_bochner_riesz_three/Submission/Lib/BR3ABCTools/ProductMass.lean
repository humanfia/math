/- Adapted from: here:o088
 Original finite weighted ABC helpers by x0331. -/
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Robust fine support in original cells controls the product mass of the
occupied fine-bin/cell relation, without a product assumption on the measure. -/
theorem robust_fibers_product_mass {X A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (U P Q : Finset X) (μ : X → ℝ) (f : X → A) (c : X → B)
    (hQP : Q ⊆ P) (hPU : P ⊆ U) (hμ : ∀ x ∈ U, 0 ≤ μ x)
    {θ N : ℝ} (hθ : 0 ≤ θ) (hN : 0 ≤ N)
    (hrobust : ∀ b ∈ U.image c,
      0 < ∑ x ∈ U.filter (fun x => c x = b), μ x →
      θ * (∑ x ∈ U.filter (fun x => c x = b), μ x) ≤
        ∑ x ∈ Q.filter (fun x => c x = b), μ x →
      N ≤ (((Q.filter (fun x => c x = b)).image f).card : ℝ)) :
    let ν := fun b => ∑ x ∈ P.filter (fun x => c x = b), μ x
    N * ((∑ x ∈ Q, μ x) - θ * (∑ x ∈ U, μ x)) ≤
      ∑ b ∈ U.image c, ν b * (((Q.filter (fun x => c x = b)).image f).card : ℝ) := by
  classical
  intro ν
  have hQU : Q ⊆ U := hQP.trans hPU
  have hcolumn (b : B) (hb : b ∈ U.image c) :
      N * ((∑ x ∈ Q.filter (fun x => c x = b), μ x) -
        θ * (∑ x ∈ U.filter (fun x => c x = b), μ x)) ≤
      ν b * (((Q.filter (fun x => c x = b)).image f).card : ℝ) := by
    let u := ∑ x ∈ U.filter (fun x => c x = b), μ x
    let q := ∑ x ∈ Q.filter (fun x => c x = b), μ x
    have hu : 0 ≤ u := Finset.sum_nonneg
      (fun x hx => hμ x (Finset.mem_filter.mp hx).1)
    have hν : 0 ≤ ν b := Finset.sum_nonneg
      (fun x hx => hμ x (hPU (Finset.mem_filter.mp hx).1))
    have hqν : q ≤ ν b := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hQP)
      (fun x hx _ => hμ x (hPU (Finset.mem_filter.mp hx).1))
    have hqu : q ≤ u := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hQU)
      (fun x hx _ => hμ x (Finset.mem_filter.mp hx).1)
    change N * (q - θ * u) ≤ _
    by_cases hqual : 0 < u ∧ θ * u ≤ q
    · have hcount := hrobust b hb hqual.1 hqual.2
      calc
        N * (q - θ * u) ≤ N * ν b :=
          mul_le_mul_of_nonneg_left
            (sub_le_iff_le_add.mpr (hqν.trans (le_add_of_nonneg_right
              (mul_nonneg hθ hu)))) hN
        _ = ν b * N := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hcount hν
    · have hnonpos : q - θ * u ≤ 0 := by
        by_cases hup : 0 < u
        · exact sub_nonpos.mpr (le_of_not_ge (fun ht => hqual ⟨hup, ht⟩))
        · have huz : u = 0 := le_antisymm (le_of_not_gt hup) hu
          simpa [huz] using hqu
      exact (mul_nonpos_of_nonneg_of_nonpos hN hnonpos).trans (mul_nonneg hν
        (Nat.cast_nonneg _))
  have hsum := Finset.sum_le_sum hcolumn
  have hQsum : (∑ b ∈ U.image c, ∑ x ∈ Q.filter (fun x => c x = b), μ x) =
      ∑ x ∈ Q, μ x := Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem c (hQU hx)) μ
  have hUsum : (∑ b ∈ U.image c, ∑ x ∈ U.filter (fun x => c x = b), μ x) =
      ∑ x ∈ U, μ x := Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem c hx) μ
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hQsum, hUsum] at hsum
  exact hsum

end Submission.Lib.BR3ABCTools
