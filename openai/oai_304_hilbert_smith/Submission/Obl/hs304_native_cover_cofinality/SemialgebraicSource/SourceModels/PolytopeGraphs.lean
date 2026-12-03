-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/PolytopeGraphs.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/PolytopeGraphs.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/PolytopeGraphs.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.CompactPolytopeModels
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolyhedralSets

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

/-- A graph-preserving ambient parametrization preserves the literal graph
of the actual continuous source map on a finite polyhedron. -/
theorem polynomialSet_sphereGraph_parametrize {M N d : ℕ}
    (L : _root_.Geometry.SimplicialComplex ℝ (Fin M → ℝ))
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hL : L.faces.Finite)
    (e : C(↥L.space, ↥K.space)) (u : (Fin M → ℝ) → (Fin N → ℝ))
    (he : ∀ x, (e x).val = u x.val) (hu : PreservesPolynomialGraphs u)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    PolynomialSet (Fin M ⊕ Fin (d + 1)) (sphereGraph L (f.comp e)) := by
  have hp := (PolynomialSets.coordinate_preimage Sum.inl (polynomialSet_polyhedron L hL)).inter
    (hu (Fin (d + 1)) (sphereGraph K f) hf)
  convert hp using 1
  ext z
  constructor
  · rintro ⟨x, hx, hy⟩
    have hx' : (fun i => z (Sum.inl i)) = x.val := funext hx
    refine ⟨?_, e x, ?_, ?_⟩
    · change (fun i => z (Sum.inl i)) ∈ L.space
      exact hx'.symm ▸ x.property
    · intro i
      change u (fun k => z (Sum.inl k)) i = (e x).val i
      rw [hx', he]
    · exact hy
  · rintro ⟨hz, y, hy, hfz⟩
    let x : ↥L.space := ⟨fun i => z (Sum.inl i), hz⟩
    have hey : e x = y := by
      apply Subtype.ext
      rw [he]
      exact funext hy
    refine ⟨x, fun _ => rfl, ?_⟩
    intro i
    change z (Sum.inr i) = (f (e x)).val i
    rw [hey]
    exact hfz i

/-- Inclusion of an arbitrary subspace of a literal finite polyhedron. -/
def subsetToPolyhedron {N : ℕ} (T : Set (Fin N → ℝ))
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hTK : T ⊆ K.space) :
    C(T, ↥K.space) :=
  ⟨fun x => ⟨x.val, hTK x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- Restricting a semialgebraic generator to any nonempty compact finite-
halfspace cell in its source has a literal finite-polyhedron model whose
composite graph is still Boolean-polynomial. Lower-dimensional cells are
included; no triangulation or projection theorem is used. -/
theorem compact_halfspace_semialgebraic_source_model {ι : Type} [Fintype ι] {N d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (T : Set (Fin N → ℝ)) (hTK : T ⊆ K.space)
    (a : ι → (Fin N → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hT : T = {x | ∀ i, a i x ≤ c i}) (hTk : IsCompact T) (hTne : T.Nonempty)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    ∃ (M : ℕ) (L : _root_.Geometry.SimplicialComplex ℝ (Fin M → ℝ)), L.faces.Finite ∧
      ∃ h : ↥L.space ≃ₜ T,
        PolynomialSet (Fin M ⊕ Fin (d + 1))
          (sphereGraph L (f.comp ((subsetToPolyhedron T K hTK).comp (h : C(↥L.space, T))))) := by
  obtain ⟨M, L, hL, h, u, hu, hpoly⟩ := finite_halfspace_model T a c hT hTk hTne
  refine ⟨M, L, hL, h, ?_⟩
  exact polynomialSet_sphereGraph_parametrize L K hL
    ((subsetToPolyhedron T K hTK).comp (h : C(↥L.space, T))) u hu hpoly f hf

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
