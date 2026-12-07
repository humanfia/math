import Submission.Lib.AffineArrangement
import Submission.Lib.CubicalNeighborhood
import Submission.Lib.BoundaryTransport
import Submission.Lib.SmoothTetrahedra

namespace Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm

open Set LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.CubicalNeighborhood
open Submission.Lib.PolyhedralPairs Submission.Lib.BoundaryTransport

/-- Add the four bounding planes of the tetrahedron to the given arrangement.
The full-dimensional simplices then cover the solid and refine the original cells. -/
theorem tetrahedra_in_cells (b : AffineBasis (Fin 4) ℝ R3) (F : Finset Cut) :
    ∃ T : Finset (Fin 4 → R3), (⋃ t ∈ T, solid t) = solid b ∧
      ∀ t ∈ T, AffineIndependent ℝ t ∧ ∃ x ∈ solid b, ∀ y ∈ solid t, KeepsSigns F x y := by
  classical
  let A := ofForms (F ∪ Finset.univ.image b.coord)
  have stable (x : R3) (hx : x ∈ solid b) : Dc A x ⊆ solid b := by
    change x ∈ convexHull ℝ (range b) at hx
    rw [b.convexHull_eq_nonneg_coord] at hx
    intro y hy
    change y ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    exact fun i => hy _ (mem_ofForms (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) (hx i)
  have hc := (finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ
  have hspace : (complex A (solid b)).space = solid b := space_eq_of_cells hc.isBounded stable
  have hregular : closure (interior (solid b)) = solid b :=
    ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      ⟨_, b.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  obtain ⟨T,hi,hT⟩ := full_faces_interior (complex A (solid b)) (faces_finite ..)
  have carrier {t} (ht : t ∈ T) : ∃ x ∈ solid b, solid t ⊆ Dc A x := by
    obtain ⟨s,hs,he⟩ := (hT t ht).2
    simpa only [solid, he] using hull_subset_cell_of_face hs
  have hclosed : IsClosed (⋃ t ∈ T, solid t) := T.finite_toSet.isClosed_biUnion
    fun t _ => ((finite_range t).isCompact_convexHull ℝ).isClosed
  refine ⟨T, Subset.antisymm ?_ ?_, ?_⟩
  · refine iUnion₂_subset fun t ht => ?_
    obtain ⟨x,hx,hs⟩ := carrier ht
    exact hs.trans (stable x hx)
  · rw [← hregular, ← hspace, ← hi]
    exact closure_minimal interior_subset hclosed
  · intro t ht
    obtain ⟨x,hx,hs⟩ := carrier ht
    exact ⟨(hT t ht).1,x,hx,fun y hy L hL => hs hy L (mem_ofForms (Finset.mem_union_left _ hL))⟩

/-- A compact subset of an open set has a finite triangulated neighborhood
there, refined by any given system of affine cuts. -/
theorem neighborhood_in_cells {S U : Set R3} (hc : IsCompact S) (ho : IsOpen U)
    (hin : S ⊆ U) (F : Finset Cut) :
    ∃ K : Geometry.SimplicialComplex ℝ R3, K.faces.Finite ∧ S ⊆ interior K.space ∧
      K.space ⊆ U ∧ ∀ s ∈ K.faces, ∃ x ∈ U,
        ∀ y ∈ convexHull ℝ (s : Set R3), KeepsSigns F x y := by
  classical
  obtain ⟨C,r,_,hS,hU,hP,_,_⟩ := exists_boxRegion hc ho hin
  obtain ⟨G,hG,_⟩ := boxRegion_cuts C r
  let A := ofForms (F ∪ G)
  have he : (complex A (boxRegion C r)).space = boxRegion C r :=
    space_eq_of_cells hP.isBounded fun x hx y hy =>
      hG x hx y (fun L hL => hy L (mem_ofForms (Finset.mem_union_right _ hL)))
  refine ⟨complex A (boxRegion C r), faces_finite .., by rwa [he], by rwa [he], ?_⟩
  intro s hs
  obtain ⟨x,hx,hsub⟩ := hull_subset_cell_of_face hs
  exact ⟨x,hU hx,fun y hy L hL => hsub hy L (mem_ofForms (Finset.mem_union_left _ hL))⟩

/-- A homeomorphism supported in a set preserves membership in that set. -/
theorem mem_iff_of_fixed_compl {E : Type*} [TopologicalSpace E] (h : E ≃ₜ E)
    {D : Set E} (hf : EqOn h id Dᶜ) (x : E) : x ∈ D ↔ h x ∈ D := by
  by_cases hx : x ∈ D
  · refine iff_of_true hx ?_
    by_contra ho
    have he : h x = x := h.injective (show h (h x) = h x from hf ho)
    exact ho (by rwa [he])
  · simp only [hf hx, id_eq]

/-- Restrict the ambient factorization to the tetrahedron and transport the
triangulation through the inverse of the required source factor. -/
theorem factors_of_affine_cells {D S O : Set R3} (g v : R3 ≃ₜ R3)
    (hg : EqOn g id (interior D)ᶜ) (hv : EqOn v id (interior D)ᶜ)
    (hc : IsCompact S) (ho : IsOpen O) (hO : O ⊆ interior D)
    (hin : (g.trans v.symm) '' S ⊆ O)
    (F : Finset Cut) (hF : ∀ x ∈ O, ∃ L : R3 →ᵃ[ℝ] R3,
      ∀ y ∈ O, KeepsSigns F x y → g.symm (v y) = L y) :
    ∃ k : D ≃ₜ D, FixesBoundary k ∧ PLNear k S ∧ ∀ x : D, v (k x).val = g x.val := by
  let f := g.trans v.symm
  have fix : EqOn f id (interior D)ᶜ := by
    intro x hx
    change v.symm (g x) = x
    rw [hg hx]
    exact v.symm_apply_eq.mpr (hv hx).symm
  let k : D ≃ₜ D := f.subtype (fun x => mem_iff_of_fixed_compl f
    (fix.mono (compl_subset_compl.mpr interior_subset)) x)
  refine ⟨k, fun x hx => Subtype.ext (fix hx.2), ?_, fun x => v.apply_symm_apply _⟩
  obtain ⟨K,hK,hS,hU,hcells⟩ := neighborhood_in_cells (hc.image f.continuous) ho hin F
  have aff (s) (hs : s ∈ K.faces) : ∃ L : R3 →ᵃ[ℝ] R3,
      EqOn f.symm L (convexHull ℝ (s : Set R3)) := by
    obtain ⟨x,hx,hsign⟩ := hcells s hs
    obtain ⟨L,hL⟩ := hF x hx
    exact ⟨L,fun y hy => hL y (hU (K.convexHull_subset_space hs hy)) (hsign y hy)⟩
  obtain ⟨J,hJ,hspace,hA⟩ := transport_triangulation f.symm K hK aff
  refine ⟨J,hJ,?_,?_,?_⟩
  · rw [hspace, ← f.symm.image_interior]
    intro x hx
    exact ⟨f x,hS (mem_image_of_mem f hx),f.symm_apply_apply x⟩
  · rw [hspace]
    rintro _ ⟨y,hy,rfl⟩
    apply (mem_iff_of_fixed_compl f fix _).mpr
    simpa only [f.apply_symm_apply] using hO (hU hy)
  · intro s hs
    obtain ⟨L,hL⟩ := hA s hs
    exact ⟨L,fun x hx => hL hx⟩

end Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm
