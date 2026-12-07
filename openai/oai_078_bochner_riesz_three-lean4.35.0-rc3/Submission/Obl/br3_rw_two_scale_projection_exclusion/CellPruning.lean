import Mathlib

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- The mass in small fibers is bounded against any fixed reference mass,
which may be larger than the mass of the retained population. -/
theorem small_fiber_mass_le {X I : Type*} [DecidableEq I]
    (S : Finset X) (μ : X → ℝ) (f : X → I) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ x ∈ S.filter (fun x => (∑ y ∈ S.filter (fun y => f y = f x), μ y) < τ),
      μ x) ≤ (S.image f).card * τ := by
  classical
  let A := (S.image f).filter (fun i => (∑ y ∈ S.filter (fun y => f y = i), μ y) < τ)
  have heq : S.filter (fun x => f x ∈ A) =
      S.filter (fun x => (∑ y ∈ S.filter (fun y => f y = f x), μ y) < τ) := by
    apply filter_congr
    intro x hx
    simp only [A, mem_filter, mem_image_of_mem f hx, true_and]
  have hsum := sum_fiberwise_eq_sum_filter S A f μ
  rw [heq] at hsum
  rw [← hsum]
  calc
    (∑ i ∈ A, ∑ y ∈ S.filter (fun y => f y = i), μ y) ≤ ∑ _i ∈ A, τ :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ = (A.card : ℝ) * τ := by simp
    _ ≤ (S.image f).card * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hτ

/-- Delete children that are small relative to their original parent. The
number of occupied children, rather than the ambient alphabet, is charged. -/
theorem small_subcell_mass_le {X I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset X) (μ : X → ℝ) (f : X → I) (g : X → J) (m : J → ℝ)
    {K η : ℝ} (hη : 0 ≤ η) (hm : ∀ j ∈ S.image g, 0 ≤ m j)
    (hcount : ∀ j ∈ S.image g,
      (((S.filter (fun x => g x = j)).image f).card : ℝ) ≤ K) :
    (∑ x ∈ S.filter (fun x =>
      (∑ y ∈ S.filter (fun y => g y = g x ∧ f y = f x), μ y) < η * m (g x)),
      μ x) ≤ K * η * (∑ j ∈ S.image g, m j) := by
  classical
  let R := S.filter (fun x =>
    (∑ y ∈ S.filter (fun y => g y = g x ∧ f y = f x), μ y) < η * m (g x))
  have hsplit : (∑ x ∈ R, μ x) =
      ∑ j ∈ S.image g, ∑ x ∈ R.filter (fun x => g x = j), μ x := by
    symm
    apply sum_fiberwise_of_maps_to
    intro x hx
    exact mem_image_of_mem g (mem_filter.mp hx).1
  rw [hsplit]
  calc
    (∑ j ∈ S.image g, ∑ x ∈ R.filter (fun x => g x = j), μ x) ≤
        ∑ j ∈ S.image g, K * (η * m j) := by
      apply sum_le_sum
      intro j hj
      have hRj : R.filter (fun x => g x = j) =
          (S.filter (fun x => g x = j)).filter (fun x =>
            (∑ y ∈ (S.filter (fun y => g y = j)).filter (fun y => f y = f x),
              μ y) < η * m j) := by
        ext x
        simp only [R, mem_filter, filter_filter]
        constructor
        · rintro ⟨hx, hmass, hxj⟩
          refine ⟨hx, hxj, ?_⟩
          simpa only [hxj] using hmass
        · rintro ⟨hx, hxj, hmass⟩
          refine ⟨hx, ?_, hxj⟩
          simpa only [hxj] using hmass
      rw [hRj]
      exact (small_fiber_mass_le (S.filter (fun x => g x = j)) μ f
        (mul_nonneg hη (hm j hj))).trans
        (mul_le_mul_of_nonneg_right (hcount j hj) (mul_nonneg hη (hm j hj)))
    _ = K * η * (∑ j ∈ S.image g, m j) := by
      simp_rw [mul_assoc, mul_sum]

end Submission.Obl.br3_rw_two_scale_projection_exclusion
