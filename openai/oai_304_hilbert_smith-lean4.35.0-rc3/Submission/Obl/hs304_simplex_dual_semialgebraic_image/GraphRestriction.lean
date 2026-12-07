-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/GraphRestriction.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolyhedralSets

set_option autoImplicit false

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

/-- Inclusion of one literal polyhedral source in another. -/
def polyhedronInclusion {N : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (h : L.space ⊆ K.space) : C(↥L.space, ↥K.space) :=
  ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

lemma sphereGraph_restrict {N d : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (h : L.space ⊆ K.space) (f : C(↥K.space, (TestSpace.sphere d).top)) :
    sphereGraph L (f.comp (polyhedronInclusion L K h)) =
      sphereGraph K f ∩ ((fun z i => z (Sum.inl i)) ⁻¹' L.space) := by
  ext z
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨⟨polyhedronInclusion L K h x, hx, hy⟩, ?_⟩
    have he : (fun i => z (Sum.inl i)) = x.val := funext hx
    change (fun i => z (Sum.inl i)) ∈ L.space
    rw [he]
    exact x.property
  · rintro ⟨⟨x, hx, hy⟩, hz⟩
    have he : (fun i => z (Sum.inl i)) = x.val := funext hx
    let y : ↥L.space := ⟨x.val, he ▸ hz⟩
    exact ⟨y, hx, hy⟩

/-- Restriction to a finite subpolyhedron keeps the original literal graph
semialgebraic; it is just an intersection in the same coordinate space. -/
theorem polynomialSet_graph_restrict {N d : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hL : L.faces.Finite) (h : L.space ⊆ K.space)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    PolynomialSet (Fin N ⊕ Fin (d + 1))
      (sphereGraph L (f.comp (polyhedronInclusion L K h))) := by
  rw [sphereGraph_restrict L K h f]
  exact hf.inter (PolynomialSets.coordinate_preimage Sum.inl
    (polynomialSet_polyhedron L hL))

/-- An affine source parametrization with values in the given source. -/
def polyhedronAffineMap {M N : ℕ}
    (L : _root_.Geometry.SimplicialComplex ℝ (Fin M → ℝ))
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (a : (Fin M → ℝ) →ᵃ[ℝ] (Fin N → ℝ))
    (ha : Set.MapsTo a L.space K.space) : C(↥L.space, ↥K.space) :=
  ⟨fun x => ⟨a x.val, ha x.property⟩,
    (a.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩

/-- Affine parametrizations of source simplices preserve polynomial graphs.
This is substitution and intersection, without elimination of quantifiers. -/
theorem polynomialSet_graph_affine {M N d : ℕ}
    (L : _root_.Geometry.SimplicialComplex ℝ (Fin M → ℝ))
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hL : L.faces.Finite) (a : (Fin M → ℝ) →ᵃ[ℝ] (Fin N → ℝ))
    (ha : Set.MapsTo a L.space K.space)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    PolynomialSet (Fin M ⊕ Fin (d + 1))
      (sphereGraph L (f.comp (polyhedronAffineMap L K a ha))) := by
  classical
  choose p hp using (fun i : Fin N => PolynomialSets.affine_polynomial
    ((LinearMap.proj i).toAffineMap.comp a))
  let q : (Fin N ⊕ Fin (d + 1)) → MvPolynomial (Fin M ⊕ Fin (d + 1)) ℝ :=
    Sum.elim (fun i => MvPolynomial.rename Sum.inl (p i))
      (fun i => MvPolynomial.X (Sum.inr i))
  have hq₁ : ∀ z i, MvPolynomial.eval z (q (Sum.inl i)) =
      a (fun j => z (Sum.inl j)) i := by
    intro z i
    change MvPolynomial.eval z (MvPolynomial.rename Sum.inl (p i)) = _
    rw [MvPolynomial.eval_rename]
    exact hp i (fun j => z (Sum.inl j))
  have hq₂ : ∀ z i, MvPolynomial.eval z (q (Sum.inr i)) = z (Sum.inr i) := by
    intro z i
    simp [q]
  have h := (PolynomialSets.coordinate_preimage Sum.inl
      (polynomialSet_polyhedron L hL)).inter (PolynomialSets.preimage q hf)
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, hx, hy⟩
    have he : (fun j => z (Sum.inl j)) = x.val := funext hx
    refine ⟨?_, polyhedronAffineMap L K a ha x, ?_, ?_⟩
    · change (fun j => z (Sum.inl j)) ∈ L.space
      rw [he]
      exact x.property
    · intro i
      change MvPolynomial.eval z (q (Sum.inl i)) = a x.val i
      rw [hq₁, he]
    · intro i
      exact (hq₂ z i).trans (hy i)
  · rintro ⟨hz, x, hx, hy⟩
    let y : ↥L.space := ⟨fun j => z (Sum.inl j), hz⟩
    have he : polyhedronAffineMap L K a ha y = x := by
      apply Subtype.ext
      ext i
      exact (hq₁ z i).symm.trans (hx i)
    refine ⟨y, fun i => rfl, fun i => ?_⟩
    change z (Sum.inr i) = (f (polyhedronAffineMap L K a ha y)).val i
    rw [he]
    exact (hq₂ z i).symm.trans (hy i)

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
