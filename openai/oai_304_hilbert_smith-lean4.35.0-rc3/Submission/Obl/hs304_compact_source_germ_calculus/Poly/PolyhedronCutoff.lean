-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/PolyhedronCutoff.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ConvexCutoff
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.FiniteConvexUnions

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff

open Set Metric

/-- Intersecting a cutoff in a large compact ball with a finite union of
compact convex sets preserves finite compact convex covers on both closed
pieces. This handles a whole finite polyhedron at once. -/
theorem exists_cutoff_of_finite_convex_cover {n : ℕ} (s F V : Set (Fin n → ℝ))
    (hsource : ∃ A : Finset (Set (Fin n → ℝ)),
      (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = s)
    (hF : IsCompact F) (hFs : F ⊆ s) (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : s → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ C ⊆ s ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ t ∈ A, Convex ℝ t ∧ IsCompact t) ∧ (⋃ t ∈ A, t) = C) ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ t ∈ A, Convex ℝ t ∧ IsCompact t) ∧ (⋃ t ∈ A, t) = C \ U) := by
  obtain ⟨A, hA, hAs⟩ := hsource
  have hsc : IsCompact s := by
    rw [← hAs]
    exact A.isCompact_biUnion fun a ha => (hA a ha).2
  obtain ⟨R, hR⟩ := hsc.isBounded.subset_closedBall 0
  obtain ⟨U, C, hUopen, hFU, hUC, hCV, hCc, _, hCcover, hBcover⟩ :=
    exists_finite_convex_cutoff (closedBall 0 R) F V (convex_closedBall 0 R)
      (isCompact_closedBall 0 R) hF (hFs.trans hR) hV hFV
  have hopen : IsOpen ((Subtype.val : s → Fin n → ℝ) ⁻¹' (U ∩ s)) := by
    let f : s → closedBall (0 : Fin n → ℝ) R := fun x => ⟨x.val, hR x.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    convert hUopen.preimage hf using 1
    ext x
    simp [f]
  refine ⟨U ∩ s, C ∩ s, hopen, ?_, ?_, inter_subset_left.trans hCV,
    hCc.inter_right hsc.isClosed, inter_subset_right,
    finite_convex_cover_inter hCcover ⟨A, hA, hAs⟩, ?_⟩
  · exact fun x hx => ⟨hFU hx, hFs hx⟩
  · exact fun x hx => ⟨hUC hx.1, hx.2⟩
  · have hd : (C ∩ s) \ (U ∩ s) = (C \ U) ∩ s := by
      ext x
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    rw [hd]
    exact finite_convex_cover_inter hBcover ⟨A, hA, hAs⟩

/-- Apply the cutoff to the literal finite-polyhedron sources in the
definition of the compact-source test category. -/
theorem exists_finite_polyhedron_cutoff {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (F V : Set (Fin n → ℝ)) (hF : IsCompact F) (hFK : F ⊆ K.space)
    (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : K.space → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ C ⊆ K.space ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ t ∈ A, Convex ℝ t ∧ IsCompact t) ∧ (⋃ t ∈ A, t) = C) ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ t ∈ A, Convex ℝ t ∧ IsCompact t) ∧ (⋃ t ∈ A, t) = C \ U) :=
  exists_cutoff_of_finite_convex_cover K.space F V
    (finite_convex_cover_of_finite_complex K hK) hF hFK hV hFV

end Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff
