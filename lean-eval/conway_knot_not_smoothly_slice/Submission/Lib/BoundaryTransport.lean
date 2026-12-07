-- Adapted from: here:o042
import Submission.Lib.PolyhedralBoundary

namespace Submission.Lib.BoundaryTransport

open Set Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralBoundary

private theorem image_hull {H : R3 → R3} {A : R3 →ᵃ[ℝ] R3} {s t : Set R3}
    (ha : EqOn H A (convexHull ℝ s)) (ht : t ⊆ s) :
    H '' convexHull ℝ t = convexHull ℝ (H '' t) := by
  have he : EqOn H A (convexHull ℝ t) := ha.mono (convexHull_mono ht)
  rw [he.image_eq, A.image_convexHull, (he.mono (subset_convexHull ℝ t)).image_eq]

/-- Injectivity on a closed simplex implies affine independence of its image
vertices. A Radon intersection would pull back to an intersection of the
convex hulls of disjoint sets of original vertices. -/
private theorem image_independent (H : R3 ≃ₜ R3) (s : Finset R3)
    (hs : AffineIndependent ℝ ((↑) : s → R3)) {A : R3 →ᵃ[ℝ] R3}
    (ha : EqOn H A (convexHull ℝ (s : Set R3))) :
    AffineIndependent ℝ ((↑) : s.map H.toEquiv.toEmbedding → R3) := by
  apply (affineIndependent_equiv (Finset.equivMap H.toEquiv.toEmbedding s)).mp
  change AffineIndependent ℝ (H ∘ ((↑) : s → R3))
  by_contra hn
  obtain ⟨I, p, hp, hq⟩ := Convex.radon_partition hn
  have himg (J : Set s) :
      (convexHull ℝ ((H ∘ ((↑) : s → R3)) '' J)) =
        H '' convexHull ℝ (((↑) : s → R3) '' J) := by
    rw [Set.image_comp, image_hull (t := ((↑) : s → R3) '' J) ha (by rintro _ ⟨a, _, rfl⟩; exact a.property)]
  rw [himg] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hxy⟩ := hq
  obtain rfl := H.injective hxy
  obtain ⟨i, hi, hni⟩ := hs.exists_mem_inter_of_exists_mem_inter_affineSpan
    (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hy)
  exact hni hi

/-- Any values at affinely independent vertices extend to a single ambient
affine map. Extend to a basis and use the barycentric coordinates of the
specified vertices. -/
private theorem interpolate_vertices (s : Finset R3) (h : AffineIndependent ℝ ((↑) : s → R3))
    (f : R3 → R3) : ∃ B : R3 →ᵃ[ℝ] R3, EqOn f B (s : Set R3) := by
  classical
  obtain ⟨t, ht, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top h
  let b : AffineBasis t ℝ R3 := ⟨Subtype.val, hind, by rwa [Subtype.range_coe]⟩
  let j (i : s) : t := ⟨i.val, ht i.property⟩
  let B (i : s) := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (f i)).toAffineMap.comp (b.coord (j i))
  refine ⟨∑ i, B i, ?_⟩
  intro x hx
  let k : s := ⟨x, hx⟩
  let ev : (R3 →ᵃ[ℝ] R3) →+ R3 := ⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩
  change f x = ev (∑ i, B i)
  rw [map_sum, Finset.sum_eq_single k]
  · change f x = b.coord (j k) (b (j k)) • f x
    rw [b.coord_apply_eq, one_smul]
  · intro i _ hi
    change b.coord (j i) (b (j k)) • f i = 0
    rw [b.coord_apply_ne (fun he => hi (Subtype.ext (congrArg (fun u : t => u.val) he))), zero_smul]
  · simp

/-- Transport a finite geometric triangulation across a homeomorphism affine on
each source simplex. On each image simplex its inverse is again affine. -/
theorem transport_triangulation (H : R3 ≃ₜ R3) (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite)
    (hA : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn H A (convexHull ℝ (s : Set R3))) :
    ∃ J : SimplicialComplex ℝ R3, J.faces.Finite ∧ J.space = H '' K.space ∧
      ∀ t ∈ J.faces, ∃ B : R3 →ᵃ[ℝ] R3, EqOn H.symm B (convexHull ℝ (t : Set R3)) := by
  classical
  let M := K.toPreAbstractSimplicialComplex.map H
  have hm {t : Finset R3} : t ∈ M.faces ↔ ∃ s ∈ K.faces, s.image H = t := Iff.rfl
  have hind {s : Finset R3} (hs : s ∈ K.faces) :
      AffineIndependent ℝ ((↑) : s.image H → R3) := by
    obtain ⟨A, ha⟩ := hA s hs
    have he : s.map H.toEquiv.toEmbedding = s.image H := Finset.map_eq_image _ _
    rw [← he]
    exact image_independent H s (K.indep hs) ha
  have hh {s : Finset R3} (hs : s ∈ K.faces) :
      H '' convexHull ℝ (s : Set R3) = convexHull ℝ (s.image H : Set R3) := by
    obtain ⟨A, ha⟩ := hA s hs
    rw [Finset.coe_image, image_hull ha (Subset.rfl : (s : Set R3) ⊆ s)]
  let J : SimplicialComplex ℝ R3 :=
    { M with
      indep := fun hface => by obtain ⟨s, hs, rfl⟩ := hm.mp hface; exact hind hs
      inter_subset_convexHull := fun hface₁ hface₂ => by
        obtain ⟨s, hs, rfl⟩ := hm.mp hface₁
        obtain ⟨t, ht, rfl⟩ := hm.mp hface₂
        obtain ⟨A, ha⟩ := hA s hs
        rw [← hh hs, ← hh ht, ← Set.image_inter H.injective, Finset.coe_image, Finset.coe_image,
          ← Set.image_inter H.injective, ← image_hull ha inter_subset_left]
        exact image_mono (K.inter_subset_convexHull hs ht) }
  refine ⟨J, hK.image _, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨t, ht, hy⟩ := SimplicialComplex.mem_space_iff.mp hy
      obtain ⟨s, hs, rfl⟩ := hm.mp ht
      rw [← hh hs] at hy
      exact image_mono (K.convexHull_subset_space hs) hy
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact SimplicialComplex.mem_space_iff.mpr ⟨s.image H, hm.mpr ⟨s, hs, rfl⟩,
        hh hs ▸ mem_image_of_mem H hx⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hm.mp ht
    obtain ⟨A, ha⟩ := hA s hs
    obtain ⟨B, hb⟩ := interpolate_vertices (s.image H) (hind hs) H.symm
    have hv : EqOn (B.comp A) (AffineMap.id ℝ R3) (s : Set R3) := by
      intro x hx
      change B (A x) = x
      rw [← ha (subset_convexHull ℝ _ hx), ← hb (Finset.mem_image_of_mem H hx), H.symm_apply_apply]
    refine ⟨B, ?_⟩
    rw [← hh hs]
    rintro _ ⟨x, hx, rfl⟩
    rw [H.symm_apply_apply, ha hx]
    exact (AffineMap.eqOn_affineSpan hv (convexHull_subset_affineSpan _ hx)).symm

/-- The compact image region has the prescribed inverse boundary values
on a finite boundary triangulation and carries the transported surface atlas. -/
theorem boundaryMap_image (H : R3 ≃ₜ R3) {P : Set R3} (h : BoundaryMap P H) :
    BoundaryMap (H '' P) H.symm := by
  obtain ⟨hc, hreg, ⟨atlas⟩, K, hK, hspace, hA⟩ := h
  obtain ⟨J, hJ, hj, hinv⟩ := transport_triangulation H K hK hA
  let e := (H.image (frontier P)).trans (Homeomorph.setCongr (H.image_frontier P))
  exact ⟨hc.image H.continuous, by rw [← H.image_interior, ← H.image_closure, hreg],
    ⟨e.chartedSpace⟩, J, hJ, by rw [hj, hspace, H.image_frontier], hinv⟩

end Submission.Lib.BoundaryTransport
