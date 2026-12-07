-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SphereMesh.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CompactRegion

open LeanEval.KnotTheory Set Geometry
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralPairs
open Submission.Lib.CubicalNeighborhood Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

theorem tetrahedron_frontier (B : AffineBasis (Fin 4) ℝ R3) (x : R3) :
    x ∈ frontier (solid B) ↔ (∀ i, 0 ≤ B.coord i x) ∧ ∃ i, B.coord i x = 0 := by
  have hc := ((finite_range B).isCompact_convexHull ℝ).isClosed
  change x ∈ frontier (convexHull ℝ (range B)) ↔ _
  rw [hc.frontier_eq, mem_sdiff, B.interior_convexHull, B.convexHull_eq_nonneg_coord]
  change (∀ i, 0 ≤ B.coord i x) ∧ ¬ (∀ i, 0 < B.coord i x) ↔ _
  apply and_congr_right
  intro h
  simp only [not_forall, not_lt]
  exact exists_congr fun i => ⟨fun hi => le_antisymm hi (h i), fun hi => hi.le⟩

theorem tetrahedron_frontier_cells (B : AffineBasis (Fin 4) ℝ R3)
    (A : Arrangement) (hA : ∀ i, B.coord i ∈ A.forms) :
    IsUnionOfCells A (frontier (solid B)) := by
  intro x hx y hy
  obtain ⟨h, i, hi⟩ := (tetrahedron_frontier B x).mp hx
  have hn j := hy _ (hA j) (h j)
  apply (tetrahedron_frontier B y).mpr
  exact ⟨hn, i, le_antisymm (neg_apply_nonneg.mp
    (hy _ (A.neg_mem (hA i)) (neg_apply_nonneg.mpr hi.le))) (hn i)⟩

/-- A continuous finite affine selection on the boundary of a tetrahedron is affine on
the faces of a finite boundary mesh. The mesh also triangulates the whole solid. -/
theorem triangulate_tetrahedron_trace_on {t : Fin 4 → R3} (ht : AffineIndependent ℝ t)
    {f : R3 → R3} (hf : ContinuousOn f (frontier (solid t))) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ frontier (solid t), ∃ L ∈ F, f x = L x) :
    ∃ (S B : SimplicialComplex ℝ R3), S.faces.Finite ∧ S.space = solid t ∧
      B ≤ S ∧ B.faces.Finite ∧ B.space = frontier (solid t) ∧
      ∀ s ∈ B.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3)) := by
  classical
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t, ht,
    ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  let D := solid b
  have hc : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  have hdr : closure (interior D) = D := ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, b.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  let coords := Finset.univ.image b.coord
  have hcoords i : b.coord i ∈ coords := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcuts : HasCutPlanes (frontier D) :=
    ⟨coords, fun A hA => tetrahedron_frontier_cells b A (fun i => hA (hcoords i))⟩
  let j (i : Fin 4) := i + 1
  have hne (i : Fin 4) : i ≠ j i := by fin_cases i <;> decide
  let p (i : Fin 4) : R3 →ᵃ[ℝ] R3 := AffineMap.id ℝ R3 +
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b (j i) - b i)).toAffineMap.comp (b.coord i)
  have hp (i) (x) : p i x = x + b.coord i x • (b (j i) - b i) := rfl
  have hver (i k : Fin 4) : p i (b k) = if i = k then b (j i) else b k := by
    rw [hp, b.coord_apply]
    split <;> rename_i h
    · subst k
      simp
    · simp
  have hin (i : Fin 4) (x : R3) (hx : x ∈ D) : p i x ∈ D := by
    apply convexHull_min (t := (p i) ⁻¹' D) _ ((convex_convexHull ℝ _).affine_preimage (p i)) hx
    rintro _ ⟨k, rfl⟩
    change p i (b k) ∈ D
    rw [hver]
    split <;> exact subset_convexHull ℝ _ (mem_range_self _)
  have hzero (i : Fin 4) (x : R3) : b.coord i (p i x) = 0 := by
    have he : EqOn ((b.coord i).comp (p i)) (AffineMap.const ℝ R3 (0 : ℝ)) (range b) := by
      rintro _ ⟨k, rfl⟩
      change b.coord i (p i (b k)) = 0
      rw [hver]
      split <;> rename_i h
      · exact b.coord_apply_ne (hne i)
      · exact b.coord_apply_ne h
    apply AffineMap.eqOn_affineSpan he
    rw [b.tot]
    trivial
  have hpf (i : Fin 4) (x : R3) (hx : x ∈ D) : p i x ∈ frontier D := by
    apply (tetrahedron_frontier b _).mpr
    have hm := hin i x hx
    change p i x ∈ convexHull ℝ (range b) at hm
    rw [b.convexHull_eq_nonneg_coord] at hm
    exact ⟨hm, i, hzero i x⟩
  have hcov (i : Fin 4) : AffineCoverOn (f ∘ p i) D := by
    apply affineCover_of_selection hc hdr hcuts
      (hf.comp (p i).continuous_of_finiteDimensional.continuousOn (hpf i)) (F.image (fun L => L.comp (p i)))
    intro x hx
    obtain ⟨L, hL, he⟩ := hF _ (hpf i x hx)
    exact ⟨_, Finset.mem_image_of_mem _ hL, he⟩
  choose G hG using fun i => cover_cuts (hcov i)
  let A := ofForms (coords ∪ Finset.univ.biUnion G)
  have hA i : b.coord i ∈ A.forms := mem_ofForms (Finset.mem_union_left _ (hcoords i))
  obtain ⟨hS, hB, hBS⟩ := triangulate_closed_region hc (tetrahedron_frontier_cells b A hA)
  refine ⟨complex A D, complex A (frontier D), faces_finite _ _, hS, hBS, faces_finite _ _, hB, ?_⟩
  intro s hs
  obtain ⟨x, hx, hcell⟩ := hull_subset_cell_of_face hs
  obtain ⟨hxpos, i, hi⟩ := (tetrahedron_frontier b _).mp hx
  obtain ⟨L,hL⟩ := hG i x (hc.isClosed.frontier_subset hx)
  refine ⟨L, fun y hy => ?_⟩
  have hyc := hcell hy
  have hiy : b.coord i y = 0 := le_antisymm (neg_apply_nonneg.mp
    (hyc _ (A.neg_mem (hA i)) (neg_apply_nonneg.mpr hi.le))) (hyc _ (hA i) (hxpos i))
  have he := hL y (fun l hl => hyc l (mem_ofForms (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hl⟩))))
  simpa only [Function.comp_apply, hp, hiy, zero_smul, add_zero] using he

theorem triangulate_tetrahedron_trace {t : Fin 4 → R3} (ht : AffineIndependent ℝ t)
    {f : R3 → R3} (hf : Continuous f) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ frontier (solid t), ∃ L ∈ F, f x = L x) :
    ∃ (S B : SimplicialComplex ℝ R3), S.faces.Finite ∧ S.space = solid t ∧
      B ≤ S ∧ B.faces.Finite ∧ B.space = frontier (solid t) ∧
      ∀ s ∈ B.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3)) :=
  triangulate_tetrahedron_trace_on ht hf.continuousOn F hF

/-- A tetrahedron with finitely affine boundary values under an ambient homeomorphism
has a polyhedral image, with a compatible triangulation of its interior and frontier. -/
theorem triangulate_tetrahedron_image {t : Fin 4 → R3} (ht : AffineIndependent ℝ t)
    (h : R3 ≃ₜ R3) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ frontier (solid t), ∃ L ∈ F, h x = L x) :
    ∃ (T B : SimplicialComplex ℝ R3), T.faces.Finite ∧ T.space = h '' solid t ∧ B ≤ T ∧
      B.faces.Finite ∧ B.space = frontier (h '' solid t) := by
  obtain ⟨_, B, _, _, _, hfin, hB, hf⟩ := triangulate_tetrahedron_trace ht h.continuous F hF
  obtain ⟨G, hG⟩ := cuts_complex_image B hfin h hf
  rw [hB, h.image_frontier] at hG
  let A := ofForms G
  obtain ⟨hT, hfr, hsub⟩ := triangulate_closed_region (((finite_range t).isCompact_convexHull ℝ).image h.continuous)
    (hG A fun _ hm => mem_ofForms hm)
  exact ⟨_, _, faces_finite _ _, hT, hsub, faces_finite _ _, hfr⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
