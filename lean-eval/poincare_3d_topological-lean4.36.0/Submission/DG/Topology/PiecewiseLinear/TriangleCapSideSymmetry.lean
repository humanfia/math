-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/TriangleBoundaryNonsingular.lean, DifferentialGeometry/Topology/PiecewiseLinear/CoveredHeightSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/ParameterizedDiskUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightLocalization.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphereCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/SingularHeightCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/ParametricSingularHeightCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/ParametricTriangleHeightCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightGermTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/ParameterizedTriangleCap.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSideSymmetry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.TriangleCornerRegularity
import Submission.DG.Topology.PiecewiseLinear.TriangleSeamNonsingular
import Submission.DG.Topology.PiecewiseLinear.HeightSubdivision
import Submission.DG.Topology.PiecewiseLinear.LinkUnionSection
import Submission.DG.Topology.PiecewiseLinear.BoundaryInvariance
import Submission.DG.Topology.PiecewiseLinear.HeightChart
import Submission.DG.Topology.PiecewiseLinear.HeightCut
import Submission.DG.Topology.PiecewiseLinear.HeightRotation
import Submission.DG.Topology.PiecewiseLinear.SphereDisk
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.InnermostLevel
import Submission.DG.Topology.PiecewiseLinear.TriangleConvexification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleBoundaryNonsingular.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_or_exists_mem_openSimplex_erase_of_mem_simplexBoundary_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {q : E} (hq : q ∈ (simplexBoundary T hT).space) :
    q ∈ T ∨ ∃ a ∈ T, q ∈ openSimplex (T.erase a) := by
  obtain ⟨s, hs, hqs⟩ := exists_face_mem_openSimplex (simplexBoundary T hT) hq
  have hscard_pos : 0 < s.card := Finset.card_pos.mpr hs.2.1
  have hscard_le : s.card ≤ 2 := by
    have hproper : s ⊂ T :=
      ⟨hs.1, fun hTs => hs.2.2 (Finset.Subset.antisymm hs.1 hTs)⟩
    have hlt := Finset.card_lt_card hproper
    omega
  by_cases hscard : s.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hscard
    have hqa : q = a := by
      have hqconv := openSimplex_subset_convexHull ({a} : Finset E) hqs
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hqconv
    left
    exact hqa ▸ hs.1 (Finset.mem_singleton_self a)
  · have hscard_two : s.card = 2 := by omega
    obtain ⟨a, haT, has⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : s.card < T.card)
    have hserase : s = T.erase a := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        exact Finset.mem_erase.mpr ⟨fun hva => has (hva ▸ hv), hs.1 hv⟩
      · rw [Finset.card_erase_of_mem haT, hcard, hscard_two]
    exact Or.inr ⟨a, haT, hserase ▸ hqs⟩

theorem eventually_notMem_heightSingularPoints_on_triangle_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite M.faces]
    [Finite N.faces] (hR : IsPLSphere 2 R.space) (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hboundaryMN : (boundaryComplex 2 M).space = (boundaryComplex 2 N).space)
    (z : E) (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ q ∈ (boundaryComplex 2 M).space \ {z},
      ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ q ∈ (boundaryComplex 2 M).space \ {z},
      ∀ᶠ x in 𝓝 q,
        x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ p ∈ T,
      InjOn f (R.vertices ∪ (T : Set E)) →
      (∀ x ∈ convexHull ℝ (T : Set E) \ {p}, f p < f x) →
      ∀ q ∈ (boundaryComplex 2 M).vertices \ {z},
        q ∉ heightSingularPoints R.space f := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let _ : Finite (boundaryComplex 2 M).faces :=
    (boundaryComplex_faces_finite 2 M).to_subtype
  have hboundaryN : (boundaryComplex 2 N).space = (simplexBoundary T hT).space :=
    boundaryComplex_space_eq_simplexBoundary_of_space_eq_convexHull N T hT hcard hNspace
  have hV : ((boundaryComplex 2 M).vertices \ {z}).Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn
      (Set.toFinite (boundaryComplex 2 M).faces)).subset sdiff_subset
  have hall : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      ∀ q ∈ (boundaryComplex 2 M).vertices \ {z}, ∀ p ∈ (T : Set E),
        InjOn f (R.vertices ∪ (T : Set E)) →
        (∀ x ∈ convexHull ℝ (T : Set E) \ {p}, f p < f x) →
          q ∉ heightSingularPoints R.space f := by
    rw [hV.eventually_all]
    intro q hq
    rw [T.finite_toSet.eventually_all]
    intro p hp
    have hqMspace : q ∈ (boundaryComplex 2 M).space :=
      (boundaryComplex 2 M).vertices_subset_space hq.1
    have hqz : q ≠ z := by simpa only [mem_singleton_iff] using hq.2
    have hqNspace : q ∈ (boundaryComplex 2 N).space := hboundaryMN ▸ hqMspace
    have hqsimplex : q ∈ (simplexBoundary T hT).space := hboundaryN ▸ hqNspace
    have hqR : q ∈ R.vertices := by
      exact hMR (boundaryComplex_faces_subset 2 M hq.1)
    rcases mem_or_exists_mem_openSimplex_erase_of_mem_simplexBoundary_space
      T hT hcard hqsimplex with hqT | ⟨a, ha, hqopen⟩
    · have hcorner := eventually_notMem_heightSingularPoints_of_triangle_vertex
        hdimE R M N hR hMR hcover hM T hT hcard hp hqT hNspace hboundaryMN ℓ
        (hhalf q ⟨hqMspace, hqz⟩) (hboundary q ⟨hqMspace, hqz⟩)
      filter_upwards [hcorner] with f hf
      intro hfinj hstrict
      apply hf
      · simpa only [insert_eq_of_mem hqR] using hfinj
      · exact hstrict
    · have hfacet : convexHull ℝ ((T.erase a : Finset E) : Set E) ⊆
          (boundaryComplex 2 M).space := by
        rw [hboundaryMN, hboundaryN]
        exact (simplexBoundary T hT).convexHull_subset_space
          (erase_mem_simplexBoundary_faces hT (by omega) ha)
      have hseam := eventually_notMem_heightSingularPoints_of_triangle_facet
        hdimE R M N hR hMR hcover hM T hT hcard ha hqopen hNspace hq.1 hfacet ℓ
        (hhalf q ⟨hqMspace, hqz⟩) (hboundary q ⟨hqMspace, hqz⟩)
      filter_upwards [hseam] with f hf
      intro hfinj _
      apply hf
      simpa only [insert_eq_of_mem hqR] using hfinj
  filter_upwards [hall] with f hf
  intro p hp hfinj hstrict q hq
  exact hf q hq p hp hfinj hstrict

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleBoundaryNonsingular.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CoveredHeightSubdivision.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_triangulation_union_with_face_cover_and_halfSpace_faces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {D : Set E} (hD : IsPolyhedron D)
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧ R.space = K.space ∪ D ∧
      IsSubdivision (restrict R K.space) K ∧ (restrict R D).space = D ∧
      (∀ s ∈ R.faces, s ∈ (restrict R K.space).faces ∨ s ∈ (restrict R D).faces) ∧
      ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | a x ≤ r} ∨
        convexHull ℝ (s : Set E) ⊆ {x | r ≤ a x} := by
  classical
  obtain ⟨ι, hι, B, hB, hDB⟩ := hD
  let _ : Finite ι := hι
  let A : K.faces ⊕ ι → Set E :=
    Sum.elim (fun s => convexHull ℝ ((s : Finset E) : Set E)) B
  have hA : ∀ j, IsHPolytope (A j) := by
    rintro (s | i)
    · exact isHPolytope_convexHull_of_affineIndependent _ (K.indep s.2)
    · exact hB i
  let C : (K.faces ⊕ ι) × Bool → Set E := fun j =>
    if j.2 then A j.1 ∩ {x | r ≤ a x} else A j.1 ∩ {x | a x ≤ r}
  have hC : ∀ j, IsHPolytope (C j) := by
    rintro ⟨j, b⟩
    cases b
    · exact (hA j).inter_affine_le a r
    · simpa only [C, Bool.true_eq, ↓reduceIte, AffineMap.coe_neg, Pi.neg_apply,
        neg_le_neg_iff] using (hA j).inter_affine_le (-a) (-r)
  have hCA : ∀ j, C j ⊆ A j.1 := by
    rintro ⟨j, b⟩
    cases b <;> exact inter_subset_left
  have hcoverA : ∀ j, ∀ x ∈ A j, ∃ b, x ∈ C (j, b) := by
    intro j x hx
    rcases le_total (a x) r with h | h
    · exact ⟨false, hx, h⟩
    · exact ⟨true, hx, h⟩
  obtain ⟨R, hRfin, hRspace, hcover⟩ :=
    exists_simplicialComplex_of_forall_isHPolytope C hC
  have hAR : ∀ j, A j = ⋃ s ∈ {s ∈ R.faces | convexHull ℝ (s : Set E) ⊆ A j},
      convexHull ℝ (s : Set E) := by
    intro j
    apply Subset.antisymm
    · intro x hx
      obtain ⟨b, hxb⟩ := hcoverA j x hx
      rw [hcover (j, b)] at hxb
      obtain ⟨s, ⟨hs, hsC⟩, hxs⟩ := mem_iUnion₂.mp hxb
      exact mem_iUnion₂.mpr ⟨s, ⟨hs, hsC.trans (hCA (j, b))⟩, hxs⟩
    · exact iUnion₂_subset fun s hs => hs.2
  have hARsub : ∀ j, A j ⊆ R.space := by
    intro j
    rw [hAR j]
    exact iUnion₂_subset fun s hs => R.convexHull_subset_space hs.1
  have hspace : R.space = K.space ∪ D := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨j, b⟩, hxC⟩ := mem_iUnion.mp (hRspace.subset hx)
      have hxA := hCA (j, b) hxC
      rcases j with s | i
      · exact Or.inl (K.convexHull_subset_space s.2 hxA)
      · exact Or.inr (hDB.symm.subset (mem_iUnion.mpr ⟨i, hxA⟩))
    · rintro x (hx | hx)
      · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
        exact hARsub (Sum.inl ⟨s, hs⟩) hxs
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hDB.subset hx)
        exact hARsub (Sum.inr i) hxi
  have hrestrictD : (restrict R D).space = D := by
    apply restrict_space_of_eq_biUnion
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hDB.subset hx)
      change x ∈ A (Sum.inr i) at hxi
      rw [hAR (Sum.inr i)] at hxi
      obtain ⟨s, ⟨hs, hsA⟩, hxs⟩ := mem_iUnion₂.mp hxi
      have hAD : A (Sum.inr i) ⊆ D := (subset_iUnion B i).trans hDB.symm.subset
      exact mem_iUnion₂.mpr ⟨s, ⟨hs, hsA.trans hAD⟩, hxs⟩
    · exact iUnion₂_subset fun s hs => hs.2
  have hcarrier (s : Finset E) (hs : s ∈ R.faces) :
      ∃ j b, convexHull ℝ (s : Set E) ⊆ C (j, b) := by
    have hx := centroid_mem_openSimplex (R.nonempty_of_mem_faces hs)
    have hxR := R.convexHull_subset_space hs (openSimplex_subset_convexHull s hx)
    obtain ⟨⟨j, b⟩, hxC⟩ := mem_iUnion.mp (hRspace.subset hxR)
    rw [hcover (j, b)] at hxC
    obtain ⟨t, ⟨ht, htC⟩, hxt⟩ := mem_iUnion₂.mp hxC
    exact ⟨j, b, (convexHull_mono (Finset.coe_subset.mpr
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hs ht hx hxt))).trans htC⟩
  have hface : ∀ s ∈ R.faces,
      s ∈ (restrict R K.space).faces ∨ s ∈ (restrict R D).faces := by
    intro s hs
    obtain ⟨j, b, hsC⟩ := hcarrier s hs
    have hsA := hsC.trans (hCA (j, b))
    rcases j with t | i
    · exact Or.inl ⟨hs, hsA.trans (K.convexHull_subset_space t.2)⟩
    · exact Or.inr ⟨hs, hsA.trans
        ((subset_iUnion B i).trans hDB.symm.subset)⟩
  refine ⟨R, hRfin, hspace,
    restrict_isSubdivision K (fun s hs => hAR (Sum.inl ⟨s, hs⟩)),
    hrestrictD, hface, ?_⟩
  intro s hs
  obtain ⟨j, b, hsC⟩ := hcarrier s hs
  cases b
  · exact Or.inl (hsC.trans inter_subset_right)
  · exact Or.inr (hsC.trans inter_subset_right)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CoveredHeightSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ParameterizedDiskUnion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_triangulation_parameterized_disk_union
    [dE : DecidableEq E] {P D J : Set E} {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧ R.space = P ∪ D ∧
      (restrict R P).space = P ∧ (restrict R D).space = D ∧
      IsPLBall 2 (restrict R P).space ∧ IsPLBall 2 (restrict R D).space ∧
      (boundaryComplex 2 (restrict R P)).space = J ∧
      (boundaryComplex 2 (restrict R D)).space = J ∧
      (∀ s ∈ R.faces, s ∈ (restrict R P).faces ∨ s ∈ (restrict R D).faces) ∧
      ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | a x ≤ r} ∨
        convexHull ℝ (s : Set E) ⊆ {x | r ≤ a x} := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hP : IsPLBall 2 P := ⟨u, hu⟩
  have hD : IsPLBall 2 D := ⟨v, hv⟩
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hRfin, hRspace, hsub, hRD, hcover, hside⟩ :=
    exists_triangulation_union_with_face_cover_and_halfSpace_faces
      K hD.isPolyhedron a r
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite (restrict R P).faces := (restrict_faces_finite R P).to_subtype
  let _ : Finite (restrict R D).faces := (restrict_faces_finite R D).to_subtype
  have hRP : (restrict R P).space = P := by
    simpa only [hKspace] using hsub.space_eq
  have huR : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (restrict R P).space := by
    rwa [hRP]
  have hvR : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (restrict R D).space := by
    rwa [hRD]
  have hboundaryP := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex
    (restrict R P) huR
  have hboundaryD := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex
    (restrict R D) hvR
  rw [simplexBoundary_stdVertices_space, huJ] at hboundaryP
  rw [simplexBoundary_stdVertices_space, hvJ] at hboundaryD
  refine ⟨R, hRfin, ?_, hRP, hRD, hRP.symm ▸ hP, hRD.symm ▸ hD,
    hboundaryP, hboundaryD, ?_, hside⟩
  · rwa [hKspace] at hRspace
  · intro s hs
    simpa only [hKspace] using hcover s hs

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ParameterizedDiskUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightLocalization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_disjoint_fiber_of_isCompact {C : Set E} (hC : IsCompact C)
    (ℓ : E →L[ℝ] ℝ) {p : E} (hsep : ∀ x ∈ C, ℓ x ≠ ℓ p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, Disjoint C {x | f x = f p} := by
  have hne : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ x ∈ C, f x ≠ f p := by
    apply hC.eventually_forall_of_forall_eventually
    intro x hx
    have hcont : Continuous (fun z : (E →L[ℝ] ℝ) × E => z.1 z.2 - z.1 p) := by fun_prop
    have hnear : ∀ᶠ z : (E →L[ℝ] ℝ) × E in 𝓝 (ℓ, x), z.1 z.2 - z.1 p ≠ 0 :=
      (hcont.continuousAt (x := (ℓ, x))).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr (hsep x hx)))
    exact hnear.mono fun _ hz => sub_ne_zero.mp hz
  exact hne.mono fun _ hf => Set.disjoint_left.mpr fun _ hx heq => hf _ hx heq

theorem levelPolygons_image_union_eq_of_eqOn_compl (h : E → E) (hinj : Function.Injective h)
    {A D C : Set E} (hfix : EqOn h id Cᶜ) (hDC : D ⊆ C) (ℓ : E → ℝ) (r : ℝ)
    (hdis : Disjoint C {x | ℓ x = r}) :
    levelPolygons (h '' (A ∪ D)) ℓ r = levelPolygons A ℓ r := by
  have hfiber : h '' (A ∪ D) ∩ {x | ℓ x = r} = A ∩ {x | ℓ x = r} := by
    ext x
    have hxC : ℓ x = r → x ∉ C := fun hx hmem => Set.disjoint_left.mp hdis hmem hx
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxr⟩
      have heq : y = x := hinj (hyx.trans (hfix (hxC hxr)).symm)
      rw [heq] at hy
      exact ⟨hy.resolve_right (fun hxD => hxC hxr (hDC hxD)), hxr⟩
    · rintro ⟨hxA, hxr⟩
      exact ⟨⟨x, Or.inl hxA, hfix (hxC hxr)⟩, hxr⟩
  unfold levelPolygons
  rw [hfiber]

theorem mem_heightSingularPoints_image_cap_iff_of_eqOn_compl (H : E ≃ₜ E)
    {A B D C : Set E} (hfix : EqOn H id Cᶜ) (hC : IsClosed C) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ D) (hDC : D ⊆ C) (ℓ : E → ℝ) {p : E} (hpC : p ∉ C) :
    p ∈ heightSingularPoints (H '' (A ∪ D)) ℓ ↔
      p ∈ heightSingularPoints (A ∪ B) ℓ ∧ p ∈ A := by
  have hlocal : ∀ᶠ y in 𝓝 p, y ∈ H '' (A ∪ D) ↔ y ∈ A := by
    filter_upwards [hC.isOpen_compl.mem_nhds hpC] with y hy
    constructor
    · rintro ⟨z, hz, hzy⟩
      have heq : z = y := H.injective (hzy.trans (hfix hy).symm)
      rw [heq] at hz
      exact hz.resolve_right (fun hyD => hy (hDC hyD))
    · intro hyA
      exact ⟨y, Or.inl hyA, hfix hy⟩
  rw [mem_heightSingularPoints_congr hlocal]
  by_cases hpA : p ∈ A
  · have hpB : p ∉ B := fun hpB => hpC (hDC (hAB ⟨hpA, hpB⟩))
    have hlocal' : ∀ᶠ y in 𝓝 p, y ∈ A ∪ B ↔ y ∈ A := by
      filter_upwards [hB.isOpen_compl.mem_nhds hpB] with y hy
      exact or_iff_left hy
    rw [mem_heightSingularPoints_congr hlocal', and_iff_left hpA]
  · exact ⟨fun hp => (hpA hp.1).elim, fun hp => (hpA hp.2).elim⟩

variable [FiniteDimensional ℝ E]

theorem eventually_mem_heightSingularPoints_image_cap_iff_and_encard_levelPolygons_le {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {A B D C : Set E} (hunion : A ∪ B = K.space) (hB : IsClosed B) (hAB : A ∩ B ⊆ D)
    (hDC : D ⊆ C) (hC : IsCompact C) (hsep : ∀ x ∈ C, ℓ x ≠ ℓ p)
    (H : E ≃ₜ E) (hfix : EqOn H id Cᶜ) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      (p ∈ heightSingularPoints (H '' (A ∪ D)) f ↔ p ∈ heightSingularPoints K.space ℓ ∧ p ∈ A) ∧
      (levelPolygons (H '' (A ∪ D)) f (f p)).encard ≤ (levelPolygons K.space ℓ (ℓ p)).encard := by
  have hpC : p ∉ C := fun hpC => hsep p hpC rfl
  filter_upwards [eventually_disjoint_fiber_of_isCompact hC ℓ hsep,
    eventually_mem_heightSingularPoints_iff_and_encard_levelPolygons_eq K hK ℓ hℓ hinj hp] with f hf
        hstable
  refine ⟨?_, ?_⟩
  · rw [mem_heightSingularPoints_image_cap_iff_of_eqOn_compl H hfix hC.isClosed hB hAB hDC f hpC,
      hunion, hstable.1]
  · rw [levelPolygons_image_union_eq_of_eqOn_compl H H.injective hfix hDC f (f p) hf, ← hstable.2]
    apply Set.encard_mono
    rintro J ⟨hJ, hJA⟩
    exact ⟨hJ, fun x hx => ⟨hunion ▸ Or.inl (hJA hx).1, (hJA hx).2⟩⟩

theorem eventually_heightSingularPoints_image_cap_sdiff_subset_vertices
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {A B D : Set E} (hunion : A ∪ B = K.space) (hB : IsClosed B) (hD : IsClosed D)
    (hAB : A ∩ B ⊆ D) (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ)
    (hheight : ∀ x, ℓ (H x) = ℓ x) (hRspace : R.space = H '' (A ∪ D)) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 → InjOn f R.vertices →
      heightSingularPoints R.space f \ H '' D ⊆ H '' K.vertices := by
  let V : Set E := R.vertices \ (H '' D ∪ H '' K.vertices)
  have hV : V.Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite R.faces)).subset
        sdiff_subset
  have hcross : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ q ∈ V,
      HasPLCrossingAt (H '' K.space) {y | f y = f q} q := by
    rw [hV.eventually_all]
    intro q hq
    have hqR : q ∈ R.space := R.vertices_subset_space hq.1
    rw [hRspace] at hqR
    obtain ⟨x, hx, rfl⟩ := hqR
    have hxA : x ∈ A := hx.resolve_right (fun hxD => hq.2 (Or.inl ⟨x, hxD, rfl⟩))
    have hxK : x ∈ K.space := hunion ▸ Or.inl hxA
    have hxv : x ∉ K.vertices := fun hxv => hq.2 (Or.inr ⟨x, hxv, rfl⟩)
    exact eventually_hasPLCrossingAt_image_fiber_of_notMem_vertices K hK hdimE ℓ hinj hxK hxv H hH
        hheight
  have hABimage : H '' A ∩ H '' B ⊆ H '' D := by
    rintro q ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
    have hyx : y = x := H.injective heq
    exact ⟨x, hAB ⟨hx, hyx ▸ hy⟩, rfl⟩
  filter_upwards [hcross] with f hf hfne hfinj
  have hflinear : f.toLinearMap ≠ 0 := by
    intro hz
    apply hfne
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  rintro q ⟨hq, hqD⟩
  by_contra hqv
  have hqV : q ∈ V := ⟨heightSingularPoints_subset_vertices R hR hdimE f.toLinearMap hflinear hfinj
      hq,
    fun h => h.elim hqD hqv⟩
  have hqcap : q ∈ heightSingularPoints (H '' A ∪ H '' D) f \ H '' D := by
    simpa only [hRspace, image_union] using (show q ∈ heightSingularPoints R.space f \ H '' D from
        ⟨hq, hqD⟩)
  rw [heightSingularPoints_cap_sdiff (H.isClosedMap B hB) (H.isClosedMap D hD) hABimage] at hqcap
  have hqold : q ∈ heightSingularPoints (H '' K.space) f := by
    rw [← hunion, image_union]
    exact hqcap.1.1
  exact hqold.2.1 (hf q hqV)

theorem exists_convex_open_neighborhood_disjoint_fibers {D A W : Set E}
    (hD : IsCompact D) (ℓ : E →L[ℝ] ℝ) {c : ℝ} (hDc : D ⊆ {x | ℓ x = c})
    (hA : A.Finite) (hAc : c ∉ ℓ '' A) (hW : IsOpen W) (hWconv : Convex ℝ W) (hDW : D ⊆ W) :
    ∃ U C : Set E, IsOpen U ∧ Convex ℝ U ∧ D ⊆ U ∧ U ⊆ W ∧ U ⊆ C ∧ IsCompact C ∧
      ∀ p ∈ A, Disjoint C {x | ℓ x = ℓ p} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hA.image ℓ).isClosed.isOpen_compl.mem_nhds hAc)
  obtain ⟨r, -, hDr⟩ := hD.isBounded.subset_ball_lt 0 (0 : E)
  let U : Set E := (W ∩ ℓ ⁻¹' Metric.ball c (δ / 2)) ∩ Metric.ball 0 r
  let C : Set E := Metric.closedBall 0 r ∩ ℓ ⁻¹' Metric.closedBall c (δ / 2)
  have hhalf : 0 < δ / 2 := half_pos hδ
  refine ⟨U, C, (hW.inter (Metric.isOpen_ball.preimage ℓ.continuous)).inter Metric.isOpen_ball,
    (hWconv.inter ((convex_ball c (δ / 2)).linear_preimage ℓ.toLinearMap)).inter (convex_ball 0 r),
    ?_, inter_subset_left.trans inter_subset_left, ?_,
    (isCompact_closedBall (0 : E) r).inter_right (Metric.isClosed_closedBall.preimage ℓ.continuous),
        ?_⟩
  · intro x hx
    exact ⟨⟨hDW hx, by change dist (ℓ x) c < δ / 2; rw [hDc hx, dist_self]; exact hhalf⟩, hDr hx⟩
  · intro x hx
    exact ⟨Metric.ball_subset_closedBall hx.2, Metric.ball_subset_closedBall hx.1.2⟩
  · intro p hp
    apply Set.disjoint_left.mpr
    intro x hx hxp
    have hdist : dist (ℓ x) c ≤ δ / 2 := hx.2
    have hin : ℓ x ∈ Metric.ball c δ := hdist.trans_lt (half_lt_self hδ)
    exact hball hin ⟨p, hp, hxp.symm⟩

theorem eventually_heightSingularPoints_image_cap_sdiff_subset_and_encard_levelPolygons_le
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLSphere 2 K.space) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (p : E) {A B D C : Set E} (hunion : A ∪ B = K.space) (hB : IsClosed B) (hD : IsClosed D)
    (hAB : A ∩ B ⊆ D) (hDC : D ⊆ C) (hC : IsCompact C)
    (hsep : ∀ q ∈ K.vertices \ {p}, Disjoint C {x | ℓ x = ℓ q})
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hfix : EqOn H id Cᶜ)
    (hheight : ∀ x, ℓ (H x) = ℓ x) (hRspace : R.space = H '' (A ∪ D)) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 → InjOn f R.vertices →
      heightSingularPoints R.space f \ (H '' D ∪ {H p}) ⊆ heightSingularPoints K.space ℓ ∧
      ∀ q ∈ K.vertices \ {p},
        (q ∈ heightSingularPoints R.space f ↔ q ∈ heightSingularPoints K.space ℓ ∧ q ∈ A) ∧
        (levelPolygons R.space f (f q)).encard ≤ (levelPolygons K.space ℓ (ℓ q)).encard := by
  have hV : (K.vertices \ {p}).Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)).subset
        sdiff_subset
  have hpoint : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ q ∈ K.vertices \ {p},
      (q ∈ heightSingularPoints R.space f ↔ q ∈ heightSingularPoints K.space ℓ ∧ q ∈ A) ∧
      (levelPolygons R.space f (f q)).encard ≤ (levelPolygons K.space ℓ (ℓ q)).encard := by
    rw [hV.eventually_all]
    intro q hq
    rw [hRspace]
    exact eventually_mem_heightSingularPoints_image_cap_iff_and_encard_levelPolygons_le K hK ℓ hℓ
        hinj hq.1
      hunion hB hAB hDC hC (fun x hx heq => Set.disjoint_left.mp (hsep q hq) hx heq) H hfix
  filter_upwards [hpoint, eventually_heightSingularPoints_image_cap_sdiff_subset_vertices K R
    hK.isCombinatorialManifold hR hdimE ℓ hinj hunion hB hD hAB H hH hheight hRspace]
    with f hf hvertices hfne hfinj
  refine ⟨?_, hf⟩
  rintro q ⟨hq, hqexc⟩
  have hqD : q ∉ H '' D := fun h => hqexc (Or.inl h)
  obtain ⟨v, hv, hvq⟩ := hvertices hfne hfinj ⟨hq, hqD⟩
  have hvp : v ≠ p := fun heq => hqexc (Or.inr (by rw [← hvq, heq]; rfl))
  have hvC : v ∉ C := fun h => Set.disjoint_left.mp (hsep v ⟨hv, hvp⟩) h rfl
  have hvfixed : H v = v := hfix hvC
  have hvq' : v = q := hvfixed.symm.trans hvq
  have hvR : v ∈ heightSingularPoints R.space f := hvq'.symm ▸ hq
  exact hvq' ▸ ((hf v ⟨hv, hvp⟩).1.mp hvR).1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightLocalization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphereCut.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLSphere_pair_of_spanning_disk {S D : Set E} (hS : IsPLSphere 2 S)
    {g : (Fin 3 → ℝ) → E} (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hSD : S ∩ D = g '' stdSimplexBoundary 2) :
    ∃ D₁ D₂ : Set E, D₁ ∪ D₂ = S ∧ D₁ ∩ D₂ = g '' stdSimplexBoundary 2 ∧
      (∃ f₁ f₂ : (Fin 3 → ℝ) → E,
        IsPLHomeomorphOn f₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
        IsPLHomeomorphOn f₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ ∧
        f₁ '' stdSimplexBoundary 2 = g '' stdSimplexBoundary 2 ∧
        f₂ '' stdSimplexBoundary 2 = g '' stdSimplexBoundary 2) ∧
      IsPLSphere 2 (D₁ ∪ D) ∧ IsPLSphere 2 (D₂ ∪ D) ∧
      (D₁ ∪ D) ∩ (D₂ ∪ D) = D ∧
      ((D₁ ∪ D) ∪ (D₂ ∪ D)) \ (D \ (g '' stdSimplexBoundary 2)) = S := by
  let J := g '' stdSimplexBoundary 2
  have hJ : IsPLSphere 1 J := hg.isPLSphere_image_stdSimplexBoundary
  have hJS : J ⊆ S := hSD.symm.subset.trans inter_subset_left
  have hJD : J ⊆ D := hSD.symm.subset.trans inter_subset_right
  obtain ⟨D₁, D₂, hunion, hinter, f₁, f₂, hf₁, hf₂, hf₁J, hf₂J⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hS hJ hJS
  have hD₁S : D₁ ⊆ S := subset_union_left.trans hunion.subset
  have hD₂S : D₂ ⊆ S := subset_union_right.trans hunion.subset
  have hD₁D : D₁ ∩ D = J := by
    apply Subset.antisymm
    · rintro x ⟨hx₁, hxD⟩
      exact hSD.subset ⟨hD₁S hx₁, hxD⟩
    · intro x hx
      exact ⟨(hinter.symm ▸ hx).1, hJD hx⟩
  have hD₂D : D₂ ∩ D = J := by
    apply Subset.antisymm
    · rintro x ⟨hx₂, hxD⟩
      exact hSD.subset ⟨hD₂S hx₂, hxD⟩
    · intro x hx
      exact ⟨(hinter.symm ▸ hx).2, hJD hx⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨f₁, hf₁⟩
  have hD₂ : IsPLBall 2 D₂ := ⟨f₂, hf₂⟩
  obtain ⟨H₁, hH₁, -⟩ := exists_isPLHomeomorphOn_replace_ball hD₁.isPolyhedron hf₂ hg
    hf₂J rfl hinter hD₁D
  obtain ⟨H₂, hH₂, -⟩ := exists_isPLHomeomorphOn_replace_ball hD₂.isPolyhedron hf₁ hg
    hf₁J rfl ((inter_comm D₂ D₁).trans hinter) hD₂D
  have hS₁ : IsPLSphere 2 (D₁ ∪ D) :=
    (hunion.symm ▸ hS).of_isPLHomeomorphOn hH₁
  have hS₂ : IsPLSphere 2 (D₂ ∪ D) :=
    (((union_comm D₂ D₁).trans hunion).symm ▸ hS).of_isPLHomeomorphOn hH₂
  refine ⟨D₁, D₂, hunion, hinter, ⟨f₁, f₂, hf₁, hf₂, hf₁J, hf₂J⟩, hS₁, hS₂, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx₁ | hxD, hx₂ | hxD⟩
      · exact hJD (hinter ▸ ⟨hx₁, hx₂⟩)
      · exact hxD
      · exact hxD
      · exact hxD
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  · have hu : (D₁ ∪ D) ∪ (D₂ ∪ D) = S ∪ D := by
      rw [← hunion]
      ext x
      simp only [mem_union]
      tauto
    rw [hu]
    ext x
    constructor
    · rintro ⟨hxS | hxD, hnot⟩
      · exact hxS
      · exact hJS (by by_contra hxJ; exact hnot ⟨hxD, hxJ⟩)
    · intro hxS
      exact ⟨Or.inl hxS, fun hx => hx.2 (hSD ▸ ⟨hxS, hx.1⟩)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphereCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SingularHeightCut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem encard_levelPolygons_add_of_cut_at_vertex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ K.vertices) {A B J : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hunion : A ∪ B = K.space) (hinter : A ∩ B = J)
    (hJ : J ∈ levelPolygons K.space ℓ (ℓ p)) :
    (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
      (levelPolygons K.space ℓ (ℓ p)).encard + 1 := by
  rw [← hunion]
  apply encard_levelPolygons_add_of_inter_eq_circle hA hB ℓ (ℓ p) hinter hJ.1
    (hJ.2.trans inter_subset_right) p
  intro T hT hTJ
  rw [hunion] at hT
  exact inter_subset_singleton_levelPolygons_of_ne K hK hdimE ℓ hℓ hinj hp hT hJ hTJ

theorem exists_isPLSphere_pair_of_mem_heightSingularPoints_with_inter_eq_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (A B D : Set E) (f : (Fin 3 → ℝ) → E),
      A ∪ B = K.space ∧ A ∩ B = f '' stdSimplexBoundary 2 ∧
      IsPLBall 2 A ∧ IsPLBall 2 B ∧ IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ W ∩ {x | ℓ x = ℓ p} ∧ D ∉ 𝓝[{x | ℓ x = ℓ p}] p ∧
      IsPLSphere 2 (A ∪ D) ∧ IsPLSphere 2 (B ∪ D) ∧ (A ∪ D) ∩ (B ∪ D) = D ∧
      ((A ∪ D) ∪ (B ∪ D)) \ (D \ (f '' stdSimplexBoundary 2)) = K.space ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      (∀ r ≠ ℓ p, (levelPolygons K.space ℓ r).encard =
        (levelPolygons (A ∪ D) ℓ r).encard + (levelPolygons (B ∪ D) ℓ r).encard) ∧
      heightSingularPoints (A ∪ D) ℓ \ D = (heightSingularPoints K.space ℓ ∩ A) \ D ∧
      heightSingularPoints (B ∪ D) ℓ \ D = (heightSingularPoints K.space ℓ ∩ B) \ D ∧
      K.space ∩ D = f '' stdSimplexBoundary 2 := by
  have hman := hK.isCombinatorialManifold
  obtain ⟨D, f, hf, hJ, hSD, hDW, hpD⟩ :=
    exists_spanning_disk_of_mem_heightSingularPoints K hman hdimE ℓ hℓ hinj hp hW hWconv hKW
  obtain ⟨A, B, hunion, hinter, ⟨fA, fB, hfA, hfB, -, -⟩, hSA, hSB, hcap, hrecover⟩ :=
    exists_isPLSphere_pair_of_spanning_disk hK hf hSD
  have hA : IsPLBall 2 A := ⟨fA, hfA⟩
  have hB : IsPLBall 2 B := ⟨fB, hfB⟩
  have hD : IsPLBall 2 D := ⟨f, hf⟩
  have hAB : A ∩ B ⊆ D := hinter.subset.trans (hSD.symm.subset.trans inter_subset_right)
  have hpv := heightSingularPoints_subset_vertices K hman.isCombinatorialManifoldWithBoundary hdimE
      ℓ hℓ hinj hp
  refine ⟨A, B, D, f, hunion, hinter, hA, hB, hf, hDW, hpD, hSA, hSB, hcap, hrecover,
    encard_levelPolygons_add_of_cut_at_vertex K hman hdimE ℓ hℓ hinj hpv
      hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hunion hinter hJ, ?_, ?_, ?_, hSD⟩
  · intro r hr
    rw [← hunion]
    exact encard_levelPolygons_cap_eq hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed ℓ
      ℓ.continuous_of_finiteDimensional hAB (hDW.trans inter_subset_right) hr
  · rw [← hunion]
    exact heightSingularPoints_cap_sdiff hB.isPolyhedron.isClosed hD.isPolyhedron.isClosed hAB ℓ
  · rw [← hunion, union_comm A B]
    exact heightSingularPoints_cap_sdiff hA.isPolyhedron.isClosed hD.isPolyhedron.isClosed
      ((inter_comm B A).trans_le hAB) ℓ

theorem exists_isPLSphere_pair_of_mem_heightSingularPoints
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (A B D : Set E) (f : (Fin 3 → ℝ) → E),
      A ∪ B = K.space ∧ A ∩ B = f '' stdSimplexBoundary 2 ∧
      IsPLBall 2 A ∧ IsPLBall 2 B ∧ IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ W ∩ {x | ℓ x = ℓ p} ∧ D ∉ 𝓝[{x | ℓ x = ℓ p}] p ∧
      IsPLSphere 2 (A ∪ D) ∧ IsPLSphere 2 (B ∪ D) ∧ (A ∪ D) ∩ (B ∪ D) = D ∧
      ((A ∪ D) ∪ (B ∪ D)) \ (D \ (f '' stdSimplexBoundary 2)) = K.space ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      (∀ r ≠ ℓ p, (levelPolygons K.space ℓ r).encard =
        (levelPolygons (A ∪ D) ℓ r).encard + (levelPolygons (B ∪ D) ℓ r).encard) ∧
      heightSingularPoints (A ∪ D) ℓ \ D = (heightSingularPoints K.space ℓ ∩ A) \ D ∧
      heightSingularPoints (B ∪ D) ℓ \ D = (heightSingularPoints K.space ℓ ∩ B) \ D := by
  obtain ⟨A, B, D, f, hunion, hinter, hA, hB, hf, hDW, hpD, hSA, hSB, hcap, hrecover,
    hcount, hother, hsingA, hsingB, -⟩ :=
    exists_isPLSphere_pair_of_mem_heightSingularPoints_with_inter_eq_boundary K hK hdimE ℓ hℓ hinj
        hp hW hWconv hKW
  exact ⟨A, B, D, f, hunion, hinter, hA, hB, hf, hDW, hpD, hSA, hSB, hcap, hrecover,
    hcount, hother, hsingA, hsingB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SingularHeightCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ParametricSingularHeightCut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLSphere_pair_of_mem_heightSingularPoints_with_parameterized_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (A B D : Set E) (f fA fB : (Fin 3 → ℝ) → E),
      A ∪ B = K.space ∧ A ∩ B = f '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn fA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
      fA '' stdSimplexBoundary 2 = f '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn fB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B ∧
      fB '' stdSimplexBoundary 2 = f '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ W ∩ {x | ℓ x = ℓ p} ∧ D ∉ 𝓝[{x | ℓ x = ℓ p}] p ∧
      IsPLSphere 2 (A ∪ D) ∧ IsPLSphere 2 (B ∪ D) ∧ (A ∪ D) ∩ (B ∪ D) = D ∧
      ((A ∪ D) ∪ (B ∪ D)) \ (D \ (f '' stdSimplexBoundary 2)) = K.space ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      (∀ r ≠ ℓ p, (levelPolygons K.space ℓ r).encard =
        (levelPolygons (A ∪ D) ℓ r).encard + (levelPolygons (B ∪ D) ℓ r).encard) ∧
      heightSingularPoints (A ∪ D) ℓ \ D =
        (heightSingularPoints K.space ℓ ∩ A) \ D ∧
      heightSingularPoints (B ∪ D) ℓ \ D =
        (heightSingularPoints K.space ℓ ∩ B) \ D ∧
      K.space ∩ D = f '' stdSimplexBoundary 2 := by
  have hman := hK.isCombinatorialManifold
  obtain ⟨D, f, hf, hJ, hSD, hDW, hpD⟩ :=
    exists_spanning_disk_of_mem_heightSingularPoints K hman hdimE ℓ hℓ hinj hp hW hWconv hKW
  obtain ⟨A, B, hunion, hinter, ⟨fA, fB, hfA, hfB, hfAJ, hfBJ⟩,
    hSA, hSB, hcap, hrecover⟩ :=
    exists_isPLSphere_pair_of_spanning_disk hK hf hSD
  have hA : IsPLBall 2 A := ⟨fA, hfA⟩
  have hB : IsPLBall 2 B := ⟨fB, hfB⟩
  have hD : IsPLBall 2 D := ⟨f, hf⟩
  have hAB : A ∩ B ⊆ D := hinter.subset.trans (hSD.symm.subset.trans inter_subset_right)
  have hpv := heightSingularPoints_subset_vertices K
    hman.isCombinatorialManifoldWithBoundary hdimE ℓ hℓ hinj hp
  refine ⟨A, B, D, f, fA, fB, hunion, hinter, hfA, hfAJ, hfB, hfBJ, hf,
    hDW, hpD, hSA, hSB, hcap, hrecover,
    encard_levelPolygons_add_of_cut_at_vertex K hman hdimE ℓ hℓ hinj hpv
      hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hunion hinter hJ, ?_, ?_, ?_, hSD⟩
  · intro r hr
    rw [← hunion]
    exact encard_levelPolygons_cap_eq hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed ℓ
      ℓ.continuous_of_finiteDimensional hAB (hDW.trans inter_subset_right) hr
  · rw [← hunion]
    exact heightSingularPoints_cap_sdiff hB.isPolyhedron.isClosed hD.isPolyhedron.isClosed
      hAB ℓ
  · rw [← hunion, union_comm A B]
    exact heightSingularPoints_cap_sdiff hA.isPolyhedron.isClosed hD.isPolyhedron.isClosed
      ((inter_comm B A).trans_le hAB) ℓ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ParametricSingularHeightCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ParametricTriangleHeightCut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_parameterized_triangle_cut_of_singular_height
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (A B D : Set E) (g fA fB : (Fin 3 → ℝ) → E) (H : E ≃ₜ E)
      (m : E →ₗ[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
      (T : Finset (EuclideanSpace ℝ (Fin 2))),
      A ∪ B = K.space ∧ A ∩ B = g '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn fA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
      fA '' stdSimplexBoundary 2 = g '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn fB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B ∧
      fB '' stdSimplexBoundary 2 = g '' stdSimplexBoundary 2 ∧
      K.space ∩ D = g '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ W ∩ {x | ℓ x = ℓ p} ∧ D ∉ 𝓝[{x | ℓ x = ℓ p}] p ∧
      IsPLSphere 2 (A ∪ D) ∧ IsPLSphere 2 (B ∪ D) ∧ (A ∪ D) ∩ (B ∪ D) = D ∧
      ((A ∪ D) ∪ (B ∪ D)) \ (D \ (g '' stdSimplexBoundary 2)) = K.space ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ EqOn H id (K.vertices \ {p}) ∧
      (∀ x, ℓ (H x) = ℓ x) ∧ Convex ℝ (H '' D) ∧
      T.card = 3 ∧ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) ∧
      Function.Injective e ∧ H '' D = e '' convexHull ℝ (T : Set _) ∧
      m ≠ 0 ∧ (∀ x ∈ H '' D \ {H p}, m (H p) < m x) ∧
      (∀ S : Set E, heightIndex (H '' S) ℓ = heightIndex S ℓ) := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hpv := heightSingularPoints_subset_vertices K
    hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
    hdimE ℓ.toLinearMap hlinear hinj hp
  obtain ⟨A, B, D, g, fA, fB, hunion, hinter, hfA, hfAJ, hfB, hfBJ, hg,
    hDW, hpD, hAD, hBD, hcap, hrecover, hcount, -, -, -, hSD⟩ :=
    exists_isPLSphere_pair_of_mem_heightSingularPoints_with_parameterized_boundary
      K hK hdimE ℓ.toLinearMap hlinear hinj hp hW hWconv hKW
  have hA : IsPLBall 2 A := ⟨fA, hfA⟩
  have hB : IsPLBall 2 B := ⟨fB, hfB⟩
  have hD : IsPLBall 2 D := ⟨g, hg⟩
  have hV : (K.vertices \ {p}).Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn
      (Set.toFinite K.faces)).subset sdiff_subset
  have havoid : ℓ p ∉ ℓ '' (K.vertices \ {p}) := by
    rintro ⟨q, hq, heq⟩
    exact hq.2 (hinj hq.1 hpv heq)
  obtain ⟨U, C, hU, hUconv, hDU, hUW, hUC, -, hsep⟩ :=
    exists_convex_open_neighborhood_disjoint_fibers hD.isPolyhedron.isCompact ℓ
      (hDW.trans inter_subset_right) hV havoid hW hWconv
      (hDW.trans inter_subset_left)
  obtain ⟨H, m, e, T, hH, hfixU, hheight, hTcard, hT, heinj, htriangle,
    hm, hmsep, hindex⟩ :=
    exists_isPLHomeomorphOn_triangle_image_strict_separation_of_subset_fiber
      hdimE ℓ.toLinearMap hlinear hD (hDW.trans inter_subset_right) rfl hpD
      hUconv hU hDU
  have hconvex : Convex ℝ (H '' D) := by
    rw [htriangle]
    exact (convex_convexHull ℝ (T : Set _)).affine_image e
  have hfixC : EqOn H id Cᶜ := hfixU.mono (compl_subset_compl.mpr hUC)
  have hfixV : EqOn H id (K.vertices \ {p}) := by
    intro q hq
    exact hfixC (fun hqC => Set.disjoint_left.mp (hsep q hq) hqC rfl)
  exact ⟨A, B, D, g, fA, fB, H, m, e, T, hunion, hinter, hfA, hfAJ, hfB,
    hfBJ, hSD, hg, hDW, hpD, hAD, hBD, hcap, hrecover, hcount, hH,
    hfixU.mono (compl_subset_compl.mpr hUW), hfixV, hheight, hconvex,
    hTcard, hT, heinj, htriangle, hm, hmsep, hindex⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ParametricTriangleHeightCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightGermTransport.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_image_mem_le_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ q) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' Q → ℓ y ≤ ℓ (H q) := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hhalf] with y hy
  rintro ⟨x, hx, rfl⟩
  simp only [H.symm_apply_apply] at hy
  simpa only [hheight] using hy hx

theorem eventually_image_mem_ge_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ q ≤ ℓ x) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' Q → ℓ (H q) ≤ ℓ y := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hhalf] with y hy
  rintro ⟨x, hx, rfl⟩
  simp only [H.symm_apply_apply] at hy
  simpa only [hheight] using hy hx

theorem eventually_image_boundary_fiber_iff_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q J : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hboundary : ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' J ↔ y ∈ H '' Q ∧ ℓ y = ℓ (H q) := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hboundary] with y hy
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [H.symm_apply_apply] at hy
    have hx' : x ∈ Q ∧ ℓ x = ℓ q := by
      exact hy.mp hx
    exact ⟨⟨x, hx'.1, rfl⟩, by simpa only [hheight] using hx'.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, heq⟩
    simp only [H.symm_apply_apply] at hy
    refine ⟨x, ?_, rfl⟩
    apply hy.mpr
    simpa only [hheight] using And.intro hx heq

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightGermTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ParameterizedTriangleCap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_mem_inter_iff_left_and_eq_of_opposite_halfSpaces
    {X : Type*} [TopologicalSpace X] {A B S J : Set X} (hinter : A ∩ B = J)
    (f : X → ℝ) (r : ℝ) {q : X}
    (hA : ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ S ∧ r ≤ f x)
    (hB : ∀ᶠ x in 𝓝 q, x ∈ B ↔ x ∈ S ∧ f x ≤ r) :
    ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ A ∧ f x = r := by
  filter_upwards [hA, hB] with x hxA hxB
  constructor
  · intro hxJ
    have hxAB : x ∈ A ∩ B := hinter.symm.subset hxJ
    exact ⟨hxAB.1, le_antisymm (hxB.mp hxAB.2).2 (hxA.mp hxAB.1).2⟩
  · rintro ⟨hxA', hxeq⟩
    apply hinter.subset
    exact ⟨hxA', hxB.mpr ⟨(hxA.mp hxA').1, hxeq.le⟩⟩

theorem eventually_mem_inter_iff_right_and_eq_of_opposite_halfSpaces
    {X : Type*} [TopologicalSpace X] {A B S J : Set X} (hinter : A ∩ B = J)
    (f : X → ℝ) (r : ℝ) {q : X}
    (hA : ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ S ∧ r ≤ f x)
    (hB : ∀ᶠ x in 𝓝 q, x ∈ B ↔ x ∈ S ∧ f x ≤ r) :
    ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ B ∧ f x = r := by
  filter_upwards [hA, hB] with x hxA hxB
  constructor
  · intro hxJ
    have hxAB : x ∈ A ∩ B := hinter.symm.subset hxJ
    exact ⟨hxAB.2, le_antisymm (hxB.mp hxAB.2).2 (hxA.mp hxAB.1).2⟩
  · rintro ⟨hxB', hxeq⟩
    apply hinter.subset
    exact ⟨hxA.mpr ⟨(hxB.mp hxB').1, hxeq.ge⟩, hxB'⟩

theorem exists_triangulation_triangle_cap_with_nonsingular_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    {Q D J : Set E} {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (hQD : IsPLSphere 2 (Q ∪ D)) (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ)
    (ℓ : E →L[ℝ] ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x)
    (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)))
    (hcard : T.card = 3) (he : Function.Injective e)
    (htriangle : H '' D = e '' convexHull ℝ (T : Set _)) {p : E}
    (hhalf : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ q)
    (hboundary : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      R.space = H '' (Q ∪ D) ∧ IsPLSphere 2 R.space ∧
      (restrict R (H '' Q)).space = H '' Q ∧
      (restrict R (H '' D)).space = H '' D ∧
      (boundaryComplex 2 (restrict R (H '' Q))).space = H '' J ∧
      (boundaryComplex 2 (restrict R (H '' D))).space = H '' J ∧
      (∀ s ∈ R.faces,
        s ∈ (restrict R (H '' Q)).faces ∨ s ∈ (restrict R (H '' D)).faces) ∧
      ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
        InjOn f (R.vertices ∪ ((T.image e : Finset E) : Set E)) →
        ∀ q ∈ (boundaryComplex 2 (restrict R (H '' Q))).vertices \ {H p},
          q ∉ heightSingularPoints R.space f := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let U : Finset E := T.image e
  have hU : AffineIndependent ℝ ((↑) : U → E) :=
    affineIndependent_image_of_injOn_convexHull e hT he.injOn
  have hUcard : U.card = 3 := by
    rw [Finset.card_image_of_injective _ he, hcard]
  have hDtriangle : H '' D = convexHull ℝ (U : Set E) := by
    rw [htriangle]
    change e '' convexHull ℝ (T : Set _) = convexHull ℝ ((T.image e : Finset E) : Set E)
    rw [AffineMap.image_convexHull, Finset.coe_image]
  have hQ : IsPLBall 2 Q := ⟨u, hu⟩
  have hD : IsPLBall 2 D := ⟨v, hv⟩
  have hHQ : IsPLHomeomorphOn H Q (H '' Q) :=
    hH.restrict hQ.isPolyhedron (subset_univ Q)
  have hHD : IsPLHomeomorphOn H D (H '' D) :=
    hH.restrict hD.isPolyhedron (subset_univ D)
  have huH : IsPLHomeomorphOn (H ∘ u) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H '' Q) :=
    hu.trans hHQ
  have hvH : IsPLHomeomorphOn (H ∘ v) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H '' D) :=
    hv.trans hHD
  have huHJ : (H ∘ u) '' stdSimplexBoundary 2 = H '' J := by
    rw [image_comp, huJ]
  have hvHJ : (H ∘ v) '' stdSimplexBoundary 2 = H '' J := by
    rw [image_comp, hvJ]
  obtain ⟨R, hRfin, hRspace', hRQ, hRD, hRQball, -, hRQboundary, hRDboundary,
      hcover, -⟩ :=
    exists_triangulation_parameterized_disk_union huH hvH huHJ hvHJ
      ℓ.toLinearMap.toAffineMap (ℓ p)
  let _ : Finite R.faces := hRfin.to_subtype
  let M := restrict R (H '' Q)
  let N := restrict R (H '' D)
  let _ : Finite M.faces := (restrict_faces_finite R (H '' Q)).to_subtype
  let _ : Finite N.faces := (restrict_faces_finite R (H '' D)).to_subtype
  have hRspace : R.space = H '' (Q ∪ D) := by
    simpa only [image_union] using hRspace'
  have hHcap : IsPLSphere 2 (H '' (Q ∪ D)) :=
    hQD.of_isPLHomeomorphOn (hH.restrict hQD.isPolyhedron (subset_univ _))
  have hR : IsPLSphere 2 R.space := hRspace.symm ▸ hHcap
  have hhalfH : ∀ q ∈ H '' J \ {H p},
      ∀ᶠ x in 𝓝 q, x ∈ H '' Q → ℓ x ≤ ℓ q := by
    rintro _ ⟨⟨q, hqJ, rfl⟩, hqHp⟩
    have hqp : q ≠ p := by
      intro hqp
      apply hqHp
      rw [mem_singleton_iff]
      exact congrArg H hqp
    have hqnot : q ∉ ({p} : Set E) := by
      rw [mem_singleton_iff]
      exact hqp
    exact eventually_image_mem_le_of_height_preserving_homeomorph H ℓ hheight
      (hhalf q ⟨hqJ, hqnot⟩)
  have hboundaryH : ∀ q ∈ H '' J \ {H p},
      ∀ᶠ x in 𝓝 q, x ∈ H '' J ↔ x ∈ H '' Q ∧ ℓ x = ℓ q := by
    rintro _ ⟨⟨q, hqJ, rfl⟩, hqHp⟩
    have hqp : q ≠ p := by
      intro hqp
      apply hqHp
      rw [mem_singleton_iff]
      exact congrArg H hqp
    have hqnot : q ∉ ({p} : Set E) := by
      rw [mem_singleton_iff]
      exact hqp
    exact eventually_image_boundary_fiber_iff_of_height_preserving_homeomorph H ℓ hheight
      (hboundary q ⟨hqJ, hqnot⟩)
  have hhalfM : ∀ q ∈ (boundaryComplex 2 M).space \ {H p},
      ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q := by
    intro q hq
    have hq' : q ∈ H '' J \ {H p} := by simpa only [M, hRQboundary] using hq
    simpa only [M, hRQ] using hhalfH q hq'
  have hboundaryM : ∀ q ∈ (boundaryComplex 2 M).space \ {H p},
      ∀ᶠ x in 𝓝 q,
        x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q := by
    intro q hq
    have hq' : q ∈ H '' J \ {H p} := by simpa only [M, hRQboundary] using hq
    simpa only [M, hRQboundary, hRQ] using hboundaryH q hq'
  have hregular := eventually_notMem_heightSingularPoints_on_triangle_boundary
    hdimE R M N hR (restrict_faces_subset R (H '' Q)) hcover hRQball U hU hUcard
      (by simpa only [N] using hRD.trans hDtriangle)
      (by simpa only [M, N] using hRQboundary.trans hRDboundary.symm)
      (H p) ℓ hhalfM hboundaryM
  have hregular' : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (R.vertices ∪ (U : Set E)) →
      ∀ q ∈ (boundaryComplex 2 M).vertices \ {H p},
        q ∉ heightSingularPoints R.space f := by
    filter_upwards [hregular] with f hf
    intro hfinj
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmin⟩ := U.exists_min_image f hUne
    apply hf a ha hfinj
    apply linearMap_lt_on_convexHull_sdiff_singleton f.toLinearMap U a
    intro b hb hba
    have hne : f a ≠ f b := by
      intro heq
      exact hba (hfinj (Or.inr ha) (Or.inr hb) heq).symm
    exact lt_of_le_of_ne (hmin b hb) hne
  exact ⟨R, hRfin, hRspace, hR, hRQ, hRD, hRQboundary, hRDboundary, hcover,
    by simpa only [M, U] using hregular'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ParameterizedTriangleCap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSideSymmetry.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem levelPolygons_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (f : E → ℝ) (r : ℝ) :
    levelPolygons S (fun x => -f x) (-r) = levelPolygons S f r := by
  ext J
  simp only [levelPolygons, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hJ, hsub⟩
    exact ⟨hJ, fun x hx => by
      simpa only [mem_inter_iff, Set.mem_ofPred_eq, neg_inj] using hsub hx⟩
  · rintro ⟨hJ, hsub⟩
    exact ⟨hJ, fun x hx => by
      simpa only [mem_inter_iff, Set.mem_ofPred_eq, neg_inj] using hsub hx⟩

theorem heightSingularPoints_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → ℝ) :
    heightSingularPoints S (fun x => -f x) = heightSingularPoints S f := by
  ext p
  simp only [heightSingularPoints, Set.mem_ofPred_eq, neg_inj]

theorem exists_triangulation_triangle_cap_with_nonsingular_boundary_of_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    {Q D J : Set E} {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (hQD : IsPLSphere 2 (Q ∪ D)) (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ)
    (ℓ : E →L[ℝ] ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x)
    (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)))
    (hcard : T.card = 3) (he : Function.Injective e)
    (htriangle : H '' D = e '' convexHull ℝ (T : Set _)) {p : E}
    (hhalf : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ q ≤ ℓ x)
    (hboundary : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      R.space = H '' (Q ∪ D) ∧ IsPLSphere 2 R.space ∧
      (restrict R (H '' Q)).space = H '' Q ∧
      (restrict R (H '' D)).space = H '' D ∧
      (boundaryComplex 2 (restrict R (H '' Q))).space = H '' J ∧
      (boundaryComplex 2 (restrict R (H '' D))).space = H '' J ∧
      (∀ s ∈ R.faces,
        s ∈ (restrict R (H '' Q)).faces ∨ s ∈ (restrict R (H '' D)).faces) ∧
      ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
        InjOn f (R.vertices ∪ ((T.image e : Finset E) : Set E)) →
        ∀ q ∈ (boundaryComplex 2 (restrict R (H '' Q))).vertices \ {H p},
          q ∉ heightSingularPoints R.space f := by
  have hheightNeg : ∀ x, (-ℓ) (H x) = (-ℓ) x := by
    intro x
    simp only [neg_apply, hheight]
  have hhalfNeg : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ Q → (-ℓ) x ≤ (-ℓ) q := by
    intro q hq
    filter_upwards [hhalf q hq] with x hx
    intro hxQ
    simpa only [neg_apply, neg_le_neg_iff] using hx hxQ
  have hboundaryNeg : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ (-ℓ) x = (-ℓ) q := by
    intro q hq
    simpa only [neg_apply, neg_inj] using hboundary q hq
  obtain ⟨R, hRfin, hRspace, hR, hRQ, hRD, hRQboundary, hRDboundary,
      hcover, hregular⟩ :=
    exists_triangulation_triangle_cap_with_nonsingular_boundary hdimE hu hv huJ hvJ
      hQD H hH (-ℓ) hheightNeg e T hT hcard he htriangle hhalfNeg hboundaryNeg
  have ht : Filter.Tendsto (fun f : E →L[ℝ] ℝ => -f) (𝓝 ℓ) (𝓝 (-ℓ)) := by
    have hcont : Continuous (fun f : E →L[ℝ] ℝ => -f) := continuous_neg
    exact hcont.continuousAt
  have hregular' := ht.eventually hregular
  refine ⟨R, hRfin, hRspace, hR, hRQ, hRD, hRQboundary, hRDboundary, hcover, ?_⟩
  filter_upwards [hregular'] with f hf
  intro hfinj q hq
  have hfinjNeg : InjOn (-f) (R.vertices ∪ ((T.image e : Finset E) : Set E)) := by
    intro x hx y hy hxy
    exact hfinj hx hy (neg_injective hxy)
  have hnot := hf hfinjNeg q hq
  change q ∉ heightSingularPoints R.space (fun x => (-f) x) at hnot
  have hnegfun : (fun x => (-f) x) = fun x => -f x := by
    funext x
    exact neg_apply f x
  rw [hnegfun, heightSingularPoints_neg] at hnot
  exact hnot

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSideSymmetry.lean ======
