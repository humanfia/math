-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CoordinateGraphs.lean. Existing attributions below are retained.
-- The literal coordinate-graph definition follows this LOT tree, o194,
-- session x0978, LinearHomotopyGraphs.lean (1a770f83).
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolytopeGraphs
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.RationalPolynomialSets

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

def coordinateGraph {ι κ : Type} (s : Set (ι → ℝ)) (f : s → (κ → ℝ)) :
    Set ((ι ⊕ κ) → ℝ) :=
  {x | ∃ y : s, (∀ i, x (Sum.inl i) = y.val i) ∧
    ∀ i, x (Sum.inr i) = f y i}

theorem polynomialSet_coordinateGraph_const {ι κ : Type} [Fintype κ]
    (s : Set (ι → ℝ)) (hs : PolynomialSet ι s) (p : κ → ℝ) :
    PolynomialSet (ι ⊕ κ) (coordinateGraph s (fun _ => p)) := by
  convert (PolynomialSets.coordinate_preimage Sum.inl hs).inter
    (PolynomialSets.all (fun i : κ => {x : (ι ⊕ κ) → ℝ | x (Sum.inr i) = p i})
      (fun i => by simpa using PolynomialSets.equal (X (Sum.inr i)) (C (p i)))) using 1
  ext x
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨?_, hz⟩
    change (fun i => x (Sum.inl i)) ∈ s
    rw [funext hy]
    exact y.property
  · rintro ⟨hy, hz⟩
    exact ⟨⟨fun i => x (Sum.inl i), hy⟩, fun _ => rfl, hz⟩

theorem polynomialSet_coordinateGraph_restrict {ι κ : Type}
    (s t : Set (ι → ℝ)) (f : s → (κ → ℝ)) (hts : t ⊆ s)
    (ht : PolynomialSet ι t) (hf : PolynomialSet (ι ⊕ κ) (coordinateGraph s f)) :
    PolynomialSet (ι ⊕ κ)
      (coordinateGraph t (fun x => f ⟨x.val, hts x.property⟩)) := by
  convert (PolynomialSets.coordinate_preimage Sum.inl ht).inter hf using 1
  ext x
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨?_, ⟨y.val, hts y.property⟩, hy, hz⟩
    change (fun i => x (Sum.inl i)) ∈ t
    rw [funext hy]
    exact y.property
  · rintro ⟨hx, y, hy, hz⟩
    have hyt : y.val ∈ t := by
      change (fun i => x (Sum.inl i)) ∈ t at hx
      rwa [funext hy] at hx
    exact ⟨⟨y.val, hyt⟩, hy, hz⟩

end
end Submission.Obl.hs304_supported_global_region_contraction
