/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/IntersectPruning.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Simultaneous

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

namespace Pruning

variable {X Y Z : Type*} [DecidableEq Z]

/-- Pull a second pruning back through the fixed ambient rounding map. -/
noncomputable def intersectImage (A : X → Finset Y) (B : X → Finset Z)
    (f : Y → Z) (x : X) : Finset Y := (A x).filter (fun y => f y ∈ B x)

theorem intersectImage_image (A : X → Finset Y) (B : X → Finset Z)
    (f : Y → Z) (x : X) :
    (intersectImage A B f x).image f = (A x).image f ∩ B x := by
  classical
  ext z
  simp only [intersectImage, mem_image, mem_filter, mem_inter]
  constructor
  · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hB⟩
  · rintro ⟨⟨y, hy, rfl⟩, hB⟩
    exact ⟨y, ⟨hy, hB⟩, rfl⟩

/-- Intersect two separately constructed prunings, one before and one
after rounding. Only injectivity on each original row is used. -/
theorem intersectImage_mass (P : Finset X) (T A : X → Finset Y)
    (B : X → Finset Z) (f : Y → Z) {m : ℕ} {a b : ℝ}
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hinj : ∀ x ∈ P, Set.InjOn f (T x))
    (hAT : ∀ x ∈ P, A x ⊆ T x)
    (hBT : ∀ x ∈ P, B x ⊆ (T x).image f)
    (hA : a * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((A x).card : ℝ))
    (hB : b * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((B x).card : ℝ)) :
    (a + b - 1) * (P.card : ℝ) * m ≤
      ∑ x ∈ P, ((intersectImage A B f x).card : ℝ) := by
  classical
  have hrow x (hx : x ∈ P) :
      (A x).card + (B x).card ≤ m + (intersectImage A B f x).card := by
    have hAcard : ((A x).image f).card = (A x).card :=
      card_image_of_injOn ((hinj x hx).mono (hAT x hx))
    have hTcard : ((T x).image f).card = m :=
      (card_image_of_injOn (hinj x hx)).trans (hcard x hx)
    have hIcard : ((intersectImage A B f x).image f).card =
        (intersectImage A B f x).card :=
      card_image_of_injOn ((hinj x hx).mono ((filter_subset _ _).trans (hAT x hx)))
    have hU : (((A x).image f) ∪ B x).card ≤ m := by
      rw [← hTcard]
      exact card_le_card (union_subset (image_subset_image (hAT x hx)) (hBT x hx))
    have heq := card_union_add_card_inter ((A x).image f) (B x)
    rw [← intersectImage_image A B f x, hIcard, hAcard] at heq
    omega
  have htotal : (∑ x ∈ P, ((A x).card : ℝ)) + (∑ x ∈ P, ((B x).card : ℝ)) ≤
      (P.card : ℝ) * m + ∑ x ∈ P, ((intersectImage A B f x).card : ℝ) := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ x ∈ P, ((m : ℝ) + (intersectImage A B f x).card) :=
        sum_le_sum (fun x hx => by exact_mod_cast hrow x hx)
      _ = _ := by rw [sum_add_distrib]; simp
  nlinarith

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
