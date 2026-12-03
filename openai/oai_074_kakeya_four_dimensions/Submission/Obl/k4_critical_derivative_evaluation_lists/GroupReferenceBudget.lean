import Submission.Obl.k4_finite_row_graph_assembly.Projection

/- Adapted from this LOT tree o107, session x0353, commit 96bcaa7b51cc,
   file Submission/Obl/k4_finite_narrowness_path_improvement/GroupReferenceBudget.lean. -/

/-! The original group reference weights pi(v) D squared have a bounded
total budget on a bounded initial-position support. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open Finset
open scoped Classical

theorem group_reference_weight_budget
    {Pal : Type*} [DecidableEq Pal]
    (S : Finset (Pal × (Fin 2 → ℤ))) (π : Pal → ℝ) (K D : ℝ)
    (hπ : ∀ z, 0 ≤ π z) (hπ1 : ∑ z ∈ S.image Prod.fst, π z ≤ 1)
    (hK : 1 ≤ K) (hD : 0 < D) (hD1 : D ≤ 1)
    (hwitness : ∀ q ∈ S, ∃ x : Fin 2 → ℝ,
      (∀ i, |x i| ≤ K) ∧ ∀ i, ⌊x i / D⌋ = q.2 i) :
    (∑ q ∈ S, π q.1 * D ^ 2) ≤ 100 * K ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hratio : 1 ≤ K / D := (le_div_iff₀ hD).mpr (by simpa only [one_mul] using hD1.trans hK)
  let fiber := fun z => S.filter (fun q => q.1 = z)
  have hcell (z : Pal) : ((fiber z).card : ℝ) * D ^ 2 ≤ 100 * K ^ 2 := by
    have hdiam : ∀ q ∈ (fiber z).image Prod.snd, ∀ q' ∈ (fiber z).image Prod.snd, ∀ i,
        |(q i : ℝ) - (q' i : ℝ)| ≤ 2 * K / D + 2 := by
      intro q hq q' hq' i
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hq'
      obtain ⟨x, hx, hxcode⟩ := hwitness u (Finset.mem_filter.mp hu).1
      obtain ⟨x', hx', hxcode'⟩ := hwitness u' (Finset.mem_filter.mp hu').1
      rw [← hxcode i, ← hxcode' i]
      apply (Submission.Obl.k4_finite_row_graph_assembly.abs_sub_floor_le _ _).trans
      apply add_le_add _ le_rfl
      rw [← sub_div, abs_div, abs_of_pos hD]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hx i, hx' i])) hD.le
    have hc := Submission.Obl.k4_finite_row_graph_assembly.card_pi_grid_of_diameter
      ((fiber z).image Prod.snd) (show 0 ≤ 2 * K / D + 2 by positivity) hdiam
    have hinj : Set.InjOn Prod.snd (↑(fiber z) : Set (Pal × (Fin 2 → ℤ))) := by
      intro q hq q' hq' heq
      exact Prod.ext ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hq').2.symm) heq
    rw [Finset.card_image_of_injOn hinj, Fintype.card_fin] at hc
    have hbound : 2 * (2 * K / D + 2) + 2 ≤ 10 * K / D := by
      simp only [div_eq_mul_inv] at hratio ⊢
      linarith only [hratio]
    calc
      _ ≤ (2 * (2 * K / D + 2) + 2) ^ 2 * D ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ (10 * K / D) ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbound 2) (sq_nonneg _)
      _ = _ := by field_simp; ring
  calc
    _ = ∑ q ∈ S, ∑ z ∈ S.image Prod.fst, if q.1 = z then π z * D ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [Finset.sum_ite_eq, if_pos (Finset.mem_image.mpr ⟨q, hq, rfl⟩)]
    _ = ∑ z ∈ S.image Prod.fst, ∑ q ∈ S, if q.1 = z then π z * D ^ 2 else 0 := Finset.sum_comm
    _ = ∑ z ∈ S.image Prod.fst, ((fiber z).card : ℝ) * (π z * D ^ 2) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [← Finset.sum_filter]
      simp only [fiber, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ z ∈ S.image Prod.fst, π z * (((fiber z).card : ℝ) * D ^ 2) := by
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ ≤ ∑ z ∈ S.image Prod.fst, π z * (100 * K ^ 2) := Finset.sum_le_sum (fun z _ =>
      mul_le_mul_of_nonneg_left (hcell z) (hπ z))
    _ = (∑ z ∈ S.image Prod.fst, π z) * (100 * K ^ 2) := by rw [Finset.sum_mul]
    _ ≤ 1 * (100 * K ^ 2) := mul_le_mul_of_nonneg_right hπ1 (by positivity)
    _ = _ := one_mul _

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
