import Submission.Obl.hs304_compact_bidual_surjective.Surjectivity

/-!
# `Submission.hs304_compact_bidual_surjective`

Every character of the character group of a compact Hausdorff abelian group
is evaluation at a point. The proof uses Haar integration and
Stone–Weierstrass on the product of circles indexed by characters.
-/

theorem Submission.hs304_compact_bidual_surjective : ∀ (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (ψ : PontryaginDual (PontryaginDual K)), ∃ x : K, ∀ χ : PontryaginDual K, χ x = ψ χ := by
  intro K _ _ _ _ _ ψ
  obtain ⟨x, hx⟩ := Submission.Obl.hs304_compact_bidual_surjective.exists_evaluation ψ
  exact ⟨x, fun χ => congrFun hx χ⟩
