/- Adapted from same LOT tree o141, x0512 branch, RichParts.lean.
   Source: Submission/Obl/br3_rw_ahlfors_two_scale_gain/RichParts.lean.
   Own code of session x0512; see API posts 2026-10-20T17:00Z and 16:47Z. -/
import Mathlib

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset

/-- Retain whole label fibres whose surviving mass is large relative to
the original fibre. The reference population is not renormalized. -/
noncomputable def richPart {E I : Type*} (X Y : Finset E)
    (μ : E → ℝ) (label : E → I) (θ : ℝ) : Finset E := by
  classical
  exact Y.filter fun x =>
    θ * (∑ y ∈ X.filter (fun y => label y = label x), μ y) ≤
      ∑ y ∈ Y.filter (fun y => label y = label x), μ y

theorem richPart_subset {E I : Type*} (X Y : Finset E)
    (μ : E → ℝ) (label : E → I) (θ : ℝ) :
    richPart X Y μ label θ ⊆ Y := by
  classical
  exact filter_subset _ _

/-- Deleting low-retention fibres costs at most theta times the original
total mass, with no dependence on the number of labels. -/
theorem richPart_mass {E I : Type*} (X Y : Finset E) (μ : E → ℝ)
    (label : E → I) {θ : ℝ} (hθ : 0 ≤ θ) (hY : Y ⊆ X)
    (hμ : ∀ x ∈ X, 0 ≤ μ x) :
    (∑ x ∈ Y, μ x) - θ * (∑ x ∈ X, μ x) ≤
      ∑ x ∈ richPart X Y μ label θ, μ x := by
  classical
  let mX (i : I) := ∑ x ∈ X.filter (fun x => label x = i), μ x
  let mY (i : I) := ∑ x ∈ Y.filter (fun x => label x = i), μ x
  let bad : Finset I := (X.image label).filter fun i => mY i < θ * mX i
  have hbad : Y.filter (fun x => label x ∈ bad) =
      Y.filter (fun x => mY (label x) < θ * mX (label x)) := by
    apply filter_congr
    intro x hx
    simp only [bad, mem_filter, mem_image_of_mem label (hY hx), true_and]
  have hmass : (∑ x ∈ Y.filter
      (fun x => mY (label x) < θ * mX (label x)), μ x) ≤
        θ * (∑ x ∈ X, μ x) := by
    rw [← hbad, ← sum_fiberwise_eq_sum_filter]
    calc
      (∑ i ∈ bad, ∑ x ∈ Y.filter (fun x => label x = i), μ x) ≤
          ∑ i ∈ bad, θ * mX i :=
        sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ X.image label, θ * mX i := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i hi _
        exact mul_nonneg hθ (sum_nonneg fun x hx => hμ x (mem_filter.mp hx).1)
      _ = θ * (∑ x ∈ X, μ x) := by
        rw [← mul_sum]
        congr 1
        exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem label hx) μ
  have hsplit : (∑ x ∈ richPart X Y μ label θ, μ x) +
      (∑ x ∈ Y.filter
        (fun x => mY (label x) < θ * mX (label x)), μ x) = ∑ x ∈ Y, μ x := by
    change (∑ x ∈ Y.filter (fun x => θ * mX (label x) ≤ mY (label x)), μ x) + _ = _
    simp_rw [← not_le]
    exact sum_filter_add_sum_filter_not Y _ _
  linarith

/-- A rich label fibre is either retained in full from Y or absent. -/
theorem richPart_fibre {E I : Type*} [DecidableEq I] (X Y : Finset E) (μ : E → ℝ)
    (label : E → I) (θ : ℝ) (i : I) :
    (richPart X Y μ label θ).filter (fun x => label x = i) =
      if θ * (∑ x ∈ X.filter (fun x => label x = i), μ x) ≤
          ∑ x ∈ Y.filter (fun x => label x = i), μ x
      then Y.filter (fun x => label x = i) else ∅ := by
  classical
  split_ifs with hret
  · ext x
    by_cases hi : label x = i <;> simp [richPart, hi, hret]
  · ext x
    by_cases hi : label x = i <;> simp [richPart, hi, hret]

/-- Any conditional upper bound for an original label fibre survives
pruning, with the inverse retention charged in its constant. -/
theorem richPart_conditional_bound {E I : Type*} [DecidableEq I]
    (X Y : Finset E) (μ : E → ℝ) (label : E → I)
    {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hY : Y ⊆ X)
    (hμ : ∀ x ∈ X, 0 ≤ μ x) (i : I)
    (p : E → Prop) [DecidablePred p]
    (hbound : (∑ x ∈ (X.filter (fun x => label x = i)).filter p, μ x) ≤
      K * (∑ x ∈ X.filter (fun x => label x = i), μ x)) :
    (∑ x ∈ ((richPart X Y μ label θ).filter (fun x => label x = i)).filter p,
      μ x) ≤
        (K / θ) * (∑ x ∈ (richPart X Y μ label θ).filter
          (fun x => label x = i), μ x) := by
  classical
  rw [richPart_fibre]
  split_ifs with hret
  · have hsub : (Y.filter (fun x => label x = i)).filter p ⊆
        (X.filter (fun x => label x = i)).filter p :=
      filter_subset_filter p (filter_subset_filter _ hY)
    calc
      _ ≤ (∑ x ∈ (X.filter (fun x => label x = i)).filter p, μ x) :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun x hx _ => hμ x (mem_filter.mp (mem_filter.mp hx).1).1)
      _ ≤ K * (∑ x ∈ X.filter (fun x => label x = i), μ x) := hbound
      _ = (K / θ) * (θ * (∑ x ∈ X.filter (fun x => label x = i), μ x)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hret (div_nonneg hK hθ.le)
  · simp only [filter_empty, sum_empty, mul_zero, le_refl]

end Submission.Obl.br3_rw_original_marginal_robust_completion
