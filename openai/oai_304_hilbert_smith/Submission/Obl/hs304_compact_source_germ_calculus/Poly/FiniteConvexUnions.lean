-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/FiniteConvexUnions.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- To prove a property of finite compact-convex unions, it is enough to
handle convex cells and closed-cover gluing with the intersection. -/
theorem finite_compact_convex_union_induction {ι : Type*} (s : Finset ι) (K : ι → Set E)
    (hK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i))
    (P : Set E → Prop) (hempty : P ∅)
    (hcell : ∀ A, Convex ℝ A → IsCompact A → P A)
    (hunion : ∀ A B, IsCompact A → IsCompact B → P A → P B → P (A ∩ B) → P (A ∪ B)) :
    P (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => simpa using hempty
  | @insert a s ha ih =>
      have haK := hK a (Finset.mem_insert_self a s)
      have hsK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i) :=
        fun i hi => hK i (Finset.mem_insert_of_mem hi)
      have hc : IsCompact (⋃ i ∈ s, K i) :=
        Finset.isCompact_biUnion s (fun i hi => (hsK i hi).2)
      have hinter : P (K a ∩ ⋃ i ∈ s, K i) := by
        simpa only [Set.inter_iUnion] using ih (fun i => K a ∩ K i)
          (fun i hi => ⟨haK.1.inter (hsK i hi).1,
            haK.2.inter_right (hsK i hi).2.isClosed⟩)
      simpa using hunion (K a) (⋃ i ∈ s, K i) haK.2 hc
        (hcell (K a) haK.1 haK.2) (ih K hsK) hinter

/-- Finite compact convex covers are closed under intersection. -/
theorem finite_convex_cover_inter {s t : Set E}
    (hs : ∃ A : Finset (Set E),
      (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = s)
    (ht : ∃ B : Finset (Set E),
      (∀ b ∈ B, Convex ℝ b ∧ IsCompact b) ∧ (⋃ b ∈ B, b) = t) :
    ∃ C : Finset (Set E),
      (∀ c ∈ C, Convex ℝ c ∧ IsCompact c) ∧ (⋃ c ∈ C, c) = s ∩ t := by
  classical
  obtain ⟨A, hA, hAs⟩ := hs
  obtain ⟨B, hB, hBt⟩ := ht
  refine ⟨(A ×ˢ B).image (fun p => p.1 ∩ p.2), ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨(hA a ha).1.inter (hB b hb).1,
      (hA a ha).2.inter_right (hB b hb).2.isClosed⟩
  · rw [← hAs, ← hBt]
    ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product, mem_inter_iff]
    constructor
    · rintro ⟨c, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hxa, hxb⟩
      exact ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
    · rintro ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
      exact ⟨_, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, hxa, hxb⟩

/-- The face simplices are a finite compact convex cover of a finite
geometric simplicial complex in exactly the coordinates of the test generators. -/
theorem finite_convex_cover_of_finite_complex {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite) :
    ∃ A : Finset (Set (Fin n → ℝ)),
      (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = K.space := by
  classical
  refine ⟨hK.toFinset.image
    (fun σ : Finset (Fin n → ℝ) => convexHull ℝ (σ : Set (Fin n → ℝ))), ?_, ?_⟩
  · intro a ha
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨convex_convexHull ℝ _, σ.finite_toSet.isCompact_convexHull ℝ⟩
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    simp only [mem_iUnion, exists_prop, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨σ, hσ, rfl⟩, hx⟩
      exact ⟨σ, hK.mem_toFinset.mp hσ, hx⟩
    · rintro ⟨σ, hσ, hx⟩
      exact ⟨_, ⟨σ, hK.mem_toFinset.mpr hσ, rfl⟩, hx⟩

end Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff
