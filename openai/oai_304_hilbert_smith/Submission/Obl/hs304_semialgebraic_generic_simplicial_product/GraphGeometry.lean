import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.Fibres

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs

noncomputable section

variable {d N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
  (f : C(↥K.space, (TestSpace.sphere d).top))

/-- Parameterize the literal graph in exactly the coordinates in PolynomialSet. -/
def graphCoordinates : C(↥K.space, ((Fin N ⊕ Fin (d + 1)) → ℝ)) where
  toFun y := Sum.elim y.val (fun i => (f y).val i)
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_subtype_val
    | inr i =>
        exact (EuclideanSpace.proj i).continuous.comp
          (continuous_subtype_val.comp f.continuous)

theorem sphereGraph_eq_range_graphCoordinates : sphereGraph K f = Set.range (graphCoordinates K f) := by
  ext z
  constructor
  · rintro ⟨y, hin, hout⟩
    refine ⟨y, ?_⟩
    funext i
    cases i with
    | inl i => exact (hin i).symm
    | inr i => exact (hout i).symm
  · rintro ⟨y, rfl⟩
    exact ⟨y, fun _ => rfl, fun _ => rfl⟩

/-- The graph is genuinely compact, not merely semialgebraic. -/
theorem isCompact_sphereGraph (hK : K.faces.Finite) : IsCompact (sphereGraph K f) := by
  haveI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK)
  rw [sphereGraph_eq_range_graphCoordinates]
  exact isCompact_range (graphCoordinates K f).continuous

/-- Projection to the source identifies the graph with the actual source. -/
def graphHomeomorph : ↥K.space ≃ₜ sphereGraph K f where
  toFun y := ⟨graphCoordinates K f y, y, fun _ => rfl, fun _ => rfl⟩
  invFun z := ⟨fun i => z.val (Sum.inl i), by
    obtain ⟨y, hin, _⟩ := z.property
    exact (funext hin).symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    obtain ⟨y, hin, hout⟩ := z.property
    have hy : (⟨fun i => z.val (Sum.inl i), by
        exact (funext hin).symm ▸ y.property⟩ : ↥K.space) = y :=
      Subtype.ext (funext hin)
    cases i with
    | inl i => rfl
    | inr i =>
        change (f ⟨fun i => z.val (Sum.inl i), _⟩).val i = z.val (Sum.inr i)
        rw [hy]
        exact (hout i).symm
  continuous_toFun := (graphCoordinates K f).continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
