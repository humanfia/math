-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/HeightRange.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightCone.lean, DifferentialGeometry/Topology/PiecewiseLinear/SublevelGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightStarDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/ClosedStarSlab.lean, DifferentialGeometry/Topology/PiecewiseLinear/SlabDeletionSequence.lean, DifferentialGeometry/Topology/PiecewiseLinear/SlabEmbedding.lean, DifferentialGeometry/Topology/PiecewiseLinear/SublevelEmbedding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Convex.CompactFrontier
import Submission.DG.Topology.PiecewiseLinear.ConeHalfSpace
import Submission.DG.Topology.SlabBoundary
import Submission.DG.Topology.PiecewiseLinear.SchoenfliesInput
import Submission.DG.Topology.PiecewiseLinear.SlabCellDeletion
import Submission.DG.Topology.PiecewiseLinear.HeightSlabSurgery
import Submission.DG.Topology.PiecewiseLinear.SlabFaceTransport
import Submission.DG.Topology.PiecewiseLinear.StarComplex
import Submission.DG.Topology.PiecewiseLinear.ClosedStarCone
import Submission.DG.Topology.PiecewiseLinear.ConeNeighborhood

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/HeightRange.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

theorem exists_mem_frontier_apply_lt_iff {P : Set E} (hP : IsCompact P)
    (ℓ : E →L[ℝ] ℝ) (a : ℝ) :
    (∃ x ∈ frontier P, ℓ x < a) ↔ ∃ x ∈ P, ℓ x < a := by
  refine ⟨fun ⟨x, hx, hxa⟩ => ⟨x, hP.isClosed.frontier_subset hx, hxa⟩, ?_⟩
  rintro ⟨x, hx, hxa⟩
  by_contra h
  push Not at h
  have hsub : P ⊆ ℓ ⁻¹' Ici a :=
    Analysis.IsCompact.subset_of_frontier_subset_convex_closed hP
      ((convex_Ici a).linear_preimage ℓ.toLinearMap) (isClosed_Ici.preimage ℓ.continuous) h
  exact hxa.not_ge (hsub hx)

theorem exists_mem_frontier_lt_apply_iff {P : Set E} (hP : IsCompact P)
    (ℓ : E →L[ℝ] ℝ) (a : ℝ) :
    (∃ x ∈ frontier P, a < ℓ x) ↔ ∃ x ∈ P, a < ℓ x := by
  simpa only [neg_apply, neg_lt_neg_iff] using exists_mem_frontier_apply_lt_iff hP (-ℓ) (-a)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/HeightRange.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightCone.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_face_of_affineMap_le_of_lt_other_vertices
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) {p x : E} {r : ℝ}
    (hother : ∀ v ∈ K.vertices, v ≠ p → r < a v) {s : Finset E} (hs : s ∈ K.faces)
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxr : a x ≤ r) : p ∈ s := by
  by_contra hp
  have hgt : r < a x := convexHull_min (fun v hv => hother v
    (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    (fun h => hp (h ▸ hv))) ((convex_Ioi r).affine_preimage a) hxs
  exact hgt.not_ge hxr

theorem exists_radial_fiber_of_affineMap_le_of_lt_other_vertices
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) {p x : E} {r : ℝ}
    (hpr : a p < r) (hother : ∀ v ∈ K.vertices, v ≠ p → r < a v)
    (hx : x ∈ K.space) (hxr : a x ≤ r) :
    x = p ∨ ∃ z ∈ K.space ∩ {y | a y = r}, ∃ t : ℝ,
      0 < t ∧ t ≤ 1 ∧ x = p + t • (z - p) := by
  classical
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hp := mem_face_of_affineMap_le_of_lt_other_vertices K a hother hs hxs hxr
  rw [← Finset.insert_erase hp] at hxs
  rcases exists_combo_of_mem_convexHull_insert (Finset.notMem_erase p s) hxs with
    hxp | ⟨z, hz, t, ht, -, hxt⟩
  · exact Or.inl hxp
  have hzr : r < a z := by
    apply convexHull_min _ ((convex_Ioi r).affine_preimage a) hz
    intro v hv
    exact hother v (K.down_closed hs (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hv))
      (Finset.singleton_nonempty v)) (Finset.ne_of_mem_erase hv)
  have hden : 0 < a z - a p := sub_pos.mpr (hpr.trans hzr)
  let u := (r - a p) / (a z - a p)
  have hu : 0 < u := div_pos (sub_pos.mpr hpr) hden
  have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith)
  have humul : u * (a z - a p) = r - a p := div_mul_cancel₀ _ hden.ne'
  have htu : t ≤ u := by
    rw [hxt, affineMap_apply_add_smul_sub] at hxr
    nlinarith
  let y := p + u • (z - p)
  have hyK : y ∈ K.space := by
    apply K.convexHull_subset_space hs
    rw [← Finset.insert_erase hp]
    exact mem_convexHull_insert_of_combo hz hu.le hu1
  have hyr : a y = r := by
    rw [show y = p + u • (z - p) from rfl, affineMap_apply_add_smul_sub, humul]
    ring
  refine Or.inr ⟨y, ⟨hyK, hyr⟩, t / u, div_pos ht hu, (div_le_one hu).mpr htu, ?_⟩
  rw [show y = p + u • (z - p) from rfl, add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ hu.ne']
  exact hxt

open Classical in
theorem inter_le_eq_coneComplex_space_of_lt_other_vertices
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) {p : E} {r : ℝ}
    (hp : p ∈ K.vertices) (hpr : a p < r)
    (hother : ∀ v ∈ K.vertices, v ≠ p → r < a v)
    (L : Geometry.SimplicialComplex ℝ E) (hpL : IsConeBase p L)
    (hL : L.space = K.space ∩ {x | a x = r}) :
    K.space ∩ {x | a x ≤ r} = (coneComplex hpL).space := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxr⟩
    rw [mem_coneComplex_space_iff, hL]
    exact exists_radial_fiber_of_affineMap_le_of_lt_other_vertices K a hpr hother hx hxr
  · intro x hx
    rcases (mem_coneComplex_space_iff hpL).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact ⟨K.subset_space hp (Finset.mem_singleton_self _), hpr.le⟩
    · have hz' := hL.subset hz
      obtain ⟨s, hs, hzs⟩ := K.mem_space_iff.mp hz'.1
      have hps := mem_face_of_affineMap_le_of_lt_other_vertices K a hother hs hzs hz'.2.le
      have hxK : p + t • (z - p) ∈ K.space := by
        apply K.convexHull_subset_space hs
        rw [add_smul_sub_eq_combo]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hps) hzs
          (sub_nonneg.mpr ht1) ht.le (by ring)
      refine ⟨hxK, ?_⟩
      change a (p + t • (z - p)) ≤ r
      rw [affineMap_apply_add_smul_sub, hz'.2]
      nlinarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightCone.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SublevelGluing.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_sublevel_of_slab (I : SchoenfliesInput)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {a b : ℝ} (hab : a < b)
    (hleft : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Iic a)))
    (hslab : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Icc a b)))
    {g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ∩ {x | ℓ x = a}))
    (hgb : g '' stdSimplexBoundary 2 = frontier P ∩ {x | ℓ x = a}) :
    IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Iic b)) := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => f x) h
  have h := I.isSimplyEmbedded_union_sdiff_diskInterior _ _ _ g ℓ.toLinearMap a
    hleft hslab hg hlinear inter_subset_right (Topology.frontier_sublevel_inter_frontier_slab hP ℓ
        hℓ hab.le)
  rw [hgb] at h
  rwa [Topology.frontier_sublevel_slab_union_sdiff hP ℓ hℓ hab] at h

theorem isSimplyEmbedded_frontier_of_sublevel_superlevel (I : SchoenfliesInput)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (a : ℝ)
    (hleft : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Iic a)))
    (hright : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Ici a)))
    {g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ∩ {x | ℓ x = a}))
    (hgb : g '' stdSimplexBoundary 2 = frontier P ∩ {x | ℓ x = a}) :
    IsSimplyEmbedded (frontier P) := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => f x) h
  have h := I.isSimplyEmbedded_union_sdiff_diskInterior _ _ _ g ℓ.toLinearMap a
    hleft hright hg hlinear inter_subset_right (Topology.frontier_sublevel_inter_frontier_superlevel
        hP ℓ hℓ a)
  rw [hgb] at h
  rwa [Topology.frontier_sublevel_union_superlevel_sdiff hP ℓ hℓ a] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SublevelGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightStarDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_free_disk_cell_deletion_sequence_to_closedStar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hreg : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {p : E} (hp : {p} ∈ K.faces)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p})) :
    ∃ L R : Geometry.SimplicialComplex ℝ E,
      IsPLDiskDecomposition L (heightSectionCells 2 K ℓ (ℓ p)) ∧
      L.space = K.space ∩ {x | ℓ x = ℓ p} ∧
      IsPLDiskDecomposition R ((heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K
          p)) ∧
      R.space = closedStar K p ∩ {x | ℓ x = ℓ p} ∧
      Relation.ReflTransGen (IsFreeDiskCellDeletion (closedStar K p ∩ {x | ℓ x = ℓ p}))
        (L, heightSectionCells 2 K ℓ (ℓ p))
        (R, (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p)) := by
  classical
  obtain ⟨L, _, hLspace, hL⟩ := exists_isPLDiskDecomposition_heightSectionCells K hdim hreg ℓ hinj
      (ℓ p) hD
  have hcover := biUnion_heightSectionCells_subset_closedStar_eq K hdim hreg ℓ hinj hp hD
  obtain ⟨R, cs, hR, hRspace, hsub, hcs, hsequence⟩ := hL.exists_free_disk_cell_deletion_sequence
    (Finset.filter_subset (fun C => C ⊆ closedStar K p) _)
    (isPLBall_closedStar_inter_fiber K hp ℓ hD) hcover.symm
  have heq : cs = (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p) := by
    apply Finset.Subset.antisymm _ hsub
    intro C hC
    refine Finset.mem_filter.mpr ⟨hcs hC, ?_⟩
    intro x hx
    exact (hRspace ▸ hR.cell_subset hC hx).1
  rw [heq] at hR hsequence
  exact ⟨L, R, hL, hLspace, hR, hRspace, hsequence⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightStarDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ClosedStarSlab.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem inter_slab_eq_closedStar_inter_of_fiber_subset
    (K A : Geometry.SimplicialComplex ℝ E) (hAK : A.faces ⊆ K.faces)
    {p : E} (hp : {p} ∈ K.faces) (hstar : closedStar K p ⊆ A.space)
    (ℓ : E →ₗ[ℝ] ℝ) {a b : ℝ} (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    (hfiber : A.space ∩ {x | ℓ x = ℓ p} ⊆ closedStar K p) :
    A.space ∩ ℓ ⁻¹' Icc a b = closedStar K p ∩ ℓ ⁻¹' Icc a b := by
  classical
  apply Subset.antisymm _ (inter_subset_inter_left _ hstar)
  rintro x ⟨hxA, hxab⟩
  refine ⟨?_, hxab⟩
  obtain ⟨T, hT, hxT⟩ := A.mem_space_iff.mp hxA
  by_cases hpT : p ∈ T
  · exact mem_iUnion₂.mpr ⟨T, ⟨hAK hT, subset_convexHull ℝ _ hpT⟩, hxT⟩
  have hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v := fun v hv =>
    hgap v (K.down_closed (hAK hT) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (fun h => hpT (h ▸ hv))
  obtain ⟨f, hf, hcontrol⟩ := exists_isPLHomeomorphOn_face_slab_prism K (hAK hT) ℓ hpheight
      hvertices
  have hfx := hf.bijOn.mapsTo ⟨hxT, hxab⟩
  have hqstar := hfiber ⟨A.convexHull_subset_space hT hfx.1.1, hfx.1.2⟩
  have hiff := (hcontrol x ⟨hxT, hxab⟩).1 (starComplex K p) (starComplex_faces_subset K p)
  rw [starComplex_space K p hp] at hiff
  exact hiff.mp hqstar

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ClosedStarSlab.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SlabDeletionSequence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion_sequence (I : SchoenfliesInput)
    (K A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite A.faces]
    (hAK : A.faces ⊆ K.faces) (hreg : closure (interior A.space) = A.space)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    {P Q : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) × Finset (Set (EuclideanSpace ℝ
        (Fin 3)))}
    (hsequence : Relation.ReflTransGen (IsFreeDiskCellDeletion (closedStar K p ∩ {x | ℓ x = ℓ p})) P
        Q)
    (hdec : IsPLDiskDecomposition P.1 P.2) (hPspace : P.1.space = A.space ∩ {x | ℓ x = ℓ p})
    (hcells : P.2 ⊆ heightSectionCells 2 A ℓ.toLinearMap (ℓ p))
    (hS : IsPLSphere 2 (frontier (A.space ∩ ℓ ⁻¹' Icc a b)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (A.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), ∃ hBfin : B.faces.Finite,
      B.faces ⊆ A.faces ∧ closure (interior B.space) = B.space ∧
      (∀ s ∈ A.faces, p ∈ s → s ∈ B.faces) ∧
      Q.1.space = B.space ∩ {x | ℓ x = ℓ p} ∧ IsPLDiskDecomposition Q.1 Q.2 ∧
      Q.2 ⊆ @heightSectionCells _ _ _ 2 B hBfin.to_subtype ℓ.toLinearMap (ℓ p) ∧
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧
        H '' frontier (A.space ∩ ℓ ⁻¹' Icc a b) = frontier (B.space ∩ ℓ ⁻¹' Icc a b) := by
  classical
  induction hsequence using Relation.ReflTransGen.head_induction_on generalizing A with
  | refl =>
      refine ⟨A, Set.toFinite A.faces, Subset.rfl, hreg, fun _ hs _ => hs, hPspace, hdec, hcells,
        Homeomorph.refl _, ?_, fun _ _ => rfl, ?_⟩
      · exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
          (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1
              hx⟩
      · exact image_id _
  | @head P R hstep hseq ih =>
      obtain ⟨B, hBfin, hBA, hBreg, hkeep, hRspace, hRdec, hRcells, H, hH, hHfix, hHimage⟩ :=
        exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion I K A hAK hreg ℓ hℓ hinj
          hab hpheight hgap hstep hPspace hcells hS hW hWconv hSW
      let _ : Finite B.faces := hBfin.to_subtype
      have hBpoly : IsPLSphere 2 (frontier (B.space ∩ ℓ ⁻¹' Icc a b)) := by
        rw [← hHimage]
        exact hS.of_isPLHomeomorphOn (hH.restrict hS.isPolyhedron (subset_univ _))
      have hBW : frontier (B.space ∩ ℓ ⁻¹' Icc a b) ⊆ W := by
        rw [← hHimage]
        rintro _ ⟨x, hx, rfl⟩
        by_contra hnot
        have heq : H x = x := H.injective (hHfix hnot)
        exact hnot (heq.symm ▸ hSW hx)
      obtain ⟨C, hCfin, hCB, hCreg, hkeepC, hQspace, hQdec, hQcells, G, hG, hGfix, hGimage⟩ :=
        ih B (hBA.trans hAK) hBreg hRdec hRspace hRcells hBpoly hBW
      refine ⟨C, hCfin, hCB.trans hBA, hCreg, fun s hs hp => hkeepC s (hkeep s hs hp) hp,
        hQspace, hQdec, hQcells, H.trans G, hH.trans hG, ?_, ?_⟩
      · intro x hx
        change G (H x) = x
        rw [hHfix hx]
        exact hGfix hx
      · change (G ∘ H) '' _ = _
        rw [image_comp, hHimage, hGimage]

theorem exists_isPLHomeomorphOn_frontier_slab_closedStar (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces) {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈
        Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, b < ℓ y)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (K.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧
      H '' frontier (K.space ∩ ℓ ⁻¹' Icc a b) = frontier (closedStar K p ∩ ℓ ⁻¹' Icc a b) := by
  classical
  obtain ⟨_, _, _, _, g, hg, -⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero K hK hS
    (by simp) hreg hconn ℓ hℓ hinj hzero (ℓ p)
    (hbelow.imp fun _ hx => ⟨hx.1, hx.2.trans_le hpheight.1⟩)
    (habove.imp fun _ hx => ⟨hx.1, hpheight.2.trans_lt hx.2⟩)
  obtain ⟨L, R, hL, hLspace, -, hRspace, hsequence⟩ :=
    exists_free_disk_cell_deletion_sequence_to_closedStar K (by simp) hreg ℓ.toLinearMap hinj hp ⟨g,
        hg⟩
  have hslab := isPLSphere_frontier_slab_of_heightIndex_eq_zero K hK hS (by simp) hreg hconn
    ℓ hℓ hinj hzero hab hbelow habove
  obtain ⟨B, hBfin, hBK, -, hkeep, hfiber, -, -, H, hH, hfix, himage⟩ :=
    exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion_sequence I K K Subset.rfl hreg ℓ hℓ hinj
      hab hpheight hgap hsequence hL hLspace Subset.rfl hslab hW hWconv hSW
  have hstar : closedStar K p ⊆ B.space := by
    intro x hx
    obtain ⟨T, ⟨hT, hpT⟩, hxT⟩ := mem_iUnion₂.mp hx
    exact B.convexHull_subset_space (hkeep T hT (mem_of_mem_convexHull_of_singleton_mem K hp hT
        hpT)) hxT
  have hfiber' : B.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p} ⊆ closedStar K p := by
    intro x hx
    exact (hRspace.subset (hfiber.symm.subset hx)).1
  have heq := inter_slab_eq_closedStar_inter_of_fiber_subset K B hBK hp hstar ℓ.toLinearMap
    hpheight hgap hfiber'
  change B.space ∩ ℓ ⁻¹' Icc a b = closedStar K p ∩ ℓ ⁻¹' Icc a b at heq
  rw [heq] at himage
  exact ⟨H, hH, hfix, himage⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SlabDeletionSequence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SlabEmbedding.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_lower (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces) {b : ℝ} (hpb : ℓ p < b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < ℓ p ∨ b < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < ℓ p) (habove : ∃ y ∈ frontier K.space, b < ℓ y) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Icc (ℓ p) b)) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hslab := isPLSphere_frontier_slab_of_heightIndex_eq_zero K hK hS (by simp) hreg hconn
    ℓ hℓ hinj hzero hpb hbelow habove
  obtain ⟨_, _, _, _, g, hg, -⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    K hK hS (by simp) hreg hconn ℓ hℓ hinj hzero (ℓ p) hbelow
    (habove.imp fun _ hx => ⟨hx.1, hpb.trans hx.2⟩)
  refine ⟨hslab, ?_⟩
  intro W hWconv hW hSW
  obtain ⟨H, hH, hfix, himage⟩ := exists_isPLHomeomorphOn_frontier_slab_closedStar I K hK hS
    hreg hconn ℓ hℓ hinj hzero hp hpb ⟨le_rfl, hpb.le⟩ hgap hbelow habove hW hWconv hSW
  have hnew : IsPLSphere 2 (frontier (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b)) := by
    rw [← himage]
    exact hslab.of_isPLHomeomorphOn (hH.restrict hslab.isPolyhedron (subset_univ _))
  obtain ⟨L, hL, hLfin, hLball, hcone⟩ := exists_isPLBall_coneComplex_eq_closedStar_slab
    K hK (by simp) ℓ hℓ hinj hp hpb hgap ⟨g, hg⟩ hnew
  have hsimple : IsSimplyEmbedded (frontier (coneComplex hL).space) := by
    convert I.isSimplyEmbedded_frontier_coneComplex L p hL hLfin hLball using 1
    congr 1
    ext x
    simp only [mem_coneComplex_space_iff]
  rw [hcone] at hsimple
  have hnewW : frontier (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b) ⊆ W := by
    rw [← himage]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have heq : H x = x := H.injective (hfix hnot)
    exact hnot (heq.symm ▸ hSW hx)
  obtain ⟨T, G, hT, hcard, hG, hGimage, hGfix⟩ := hsimple.2 W hWconv hW hnewW
  refine ⟨T, H.trans G, hT, hcard, hH.trans hG, ?_, ?_⟩
  · change (G ∘ H) '' _ = _
    rw [image_comp, himage, hGimage]
  · intro x hx
    change G (H x) = x
    rw [hfix hx]
    exact hGfix hx

theorem isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_upper (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces) {a : ℝ} (hap : a < ℓ p)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ ℓ p < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, ℓ p < ℓ y) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Icc a (ℓ p))) := by
  have hzero' : heightIndex (frontier K.space) (-ℓ) = 0 := by
    have heq : heightIndex (frontier K.space) (-ℓ) = heightIndex (frontier K.space) ℓ := by
      change heightIndex (frontier K.space) (fun x => -ℓ x) = heightIndex (frontier K.space) ℓ
      have hsing : heightSingularPoints (frontier K.space) (fun x => -ℓ x) =
          heightSingularPoints (frontier K.space) ℓ := by
        ext x
        simp only [heightSingularPoints, neg_inj]
      rw [heightIndex, heightIndex, hsing]
      apply tsum_congr
      intro x
      simp only [levelPolygons, neg_inj]
    exact heq.trans hzero
  have hinj' : InjOn (-ℓ) K.vertices :=
    fun _ hx _ hy h => hinj hx hy (neg_injective h)
  have hgap' : ∀ v ∈ K.vertices, v ≠ p → (-ℓ) v < (-ℓ) p ∨ -a < (-ℓ) v := by
    intro v hv hne
    rcases hgap v hv hne with h | h
    · exact Or.inr (neg_lt_neg h)
    · exact Or.inl (neg_lt_neg h)
  have h := isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_lower I K hK hS hreg
      hconn
    (-ℓ) (neg_ne_zero.mpr hℓ) hinj' hzero' hp (neg_lt_neg hap) hgap'
    (habove.imp fun _ hx => ⟨hx.1, neg_lt_neg hx.2⟩)
    (hbelow.imp fun _ hx => ⟨hx.1, neg_lt_neg hx.2⟩)
  have hset : (-ℓ) ⁻¹' Icc ((-ℓ) p) (-a) = ℓ ⁻¹' Icc a (ℓ p) := by
    ext x
    simp only [mem_preimage, mem_Icc, neg_apply, neg_le_neg_iff]
    exact and_comm
  rwa [hset] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SlabEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SublevelEmbedding.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_sublevel_of_lt_other_vertices (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hp : p ∈ K.vertices) (hpr : ℓ p < r)
    (hother : ∀ v ∈ K.vertices, v ≠ p → r < ℓ v)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = r})) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Iic r)) := by
  classical
  obtain ⟨L, hLfin, hspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  have hL : IsConeBase p L := isConeBase_of_subset_fiber ℓ L (hspace.trans_le inter_subset_right)
      hpr.ne
  have hcone : K.space ∩ ℓ ⁻¹' Iic r = (coneComplex hL).space := by
    convert inter_le_eq_coneComplex_space_of_lt_other_vertices K ℓ.toAffineMap hp hpr hother L hL
        hspace using 1
    · ext x
      rfl
    · ext x
      simp only [mem_coneComplex_space_iff]
  rw [hcone]
  convert I.isSimplyEmbedded_frontier_coneComplex L p hL hLfin (hspace.symm ▸ hD) using 1

theorem isSimplyEmbedded_frontier_superlevel_of_other_vertices_lt (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hp : p ∈ K.vertices) (hpr : r < ℓ p)
    (hother : ∀ v ∈ K.vertices, v ≠ p → ℓ v < r)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = r})) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Ici r)) := by
  have hD' : IsPLBall 2 (K.space ∩ {x | (-ℓ) x = -r}) := by
    simpa only [LinearMap.neg_apply, neg_inj] using hD
  have h := isSimplyEmbedded_frontier_sublevel_of_lt_other_vertices I K (-ℓ) hp (neg_lt_neg hpr)
    (fun v hv hne => neg_lt_neg (hother v hv hne)) hD'
  have hset : (-ℓ) ⁻¹' Iic (-r) = ℓ ⁻¹' Ici r := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Ici, LinearMap.neg_apply, neg_le_neg_iff]
  rwa [hset] at h

theorem isSimplyEmbedded_frontier_sublevel_of_heightIndex_eq_zero (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) (r : ℝ)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < r) (habove : ∃ y ∈ frontier K.space, r < ℓ y) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Iic r)) := by
  classical
  have hcompact := (isPolyhedron_space K).isCompact
  let V := (SimplicialComplex.finite_vertices K).toFinset
  have hV (v : EuclideanSpace ℝ (Fin 3)) : v ∈ V ↔ v ∈ K.vertices := Set.Finite.mem_toFinset _
  have hfiber (a : ℝ) (ha : ∃ x ∈ frontier K.space, ℓ x < a)
      (hb : ∃ x ∈ frontier K.space, a < ℓ x) :
      ∃ g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (K.space ∩ {x | ℓ x = a}) ∧
        g '' stdSimplexBoundary 2 = frontier K.space ∩ {x | ℓ x = a} := by
    obtain ⟨_, _, _, _, g, hg, hgb⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
      K hK hS (by simp) hreg hconn ℓ hℓ hinj hzero a ha hb
    exact ⟨g, hg, hgb⟩
  have hrec : ∀ n : ℕ, ∀ a : ℝ, (V.filter (fun v => ℓ v ≤ a)).card = n →
      (∃ x ∈ frontier K.space, ℓ x < a) → (∃ x ∈ frontier K.space, a < ℓ x) →
      IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Iic a)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b hn hbelowB haboveB
      obtain ⟨x, hx, hxb⟩ := hbelowB
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hcompact.isClosed.frontier_subset hx)
      obtain ⟨v, hv, hvb⟩ : ∃ v ∈ s, ℓ v < b := by
        by_contra h
        push Not at h
        have hge : b ≤ ℓ x := convexHull_min (s := (s : Set (EuclideanSpace ℝ (Fin 3))))
          (t := ℓ.toLinearMap ⁻¹' Ici b) (fun v hv => h v hv)
          ((convex_Ici b).linear_preimage ℓ.toLinearMap) hxs
        exact hxb.not_ge hge
      have hvK : v ∈ K.vertices := K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
      let U := V.filter (fun v => ℓ v ≤ b)
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨(hV v).mpr hvK, hvb.le⟩
      obtain ⟨p, hpU, hpmax⟩ := U.exists_max_image ℓ ⟨v, hvU⟩
      have hpK : p ∈ K.vertices := (hV p).mp (Finset.mem_filter.mp hpU).1
      have hpb : ℓ p ≤ b := (Finset.mem_filter.mp hpU).2
      by_cases hrest : (U.erase p).Nonempty
      · obtain ⟨q, hq, hqmax⟩ := (U.erase p).exists_max_image ℓ hrest
        have hqU := Finset.mem_of_mem_erase hq
        have hqK : q ∈ K.vertices := (hV q).mp (Finset.mem_filter.mp hqU).1
        have hqp : ℓ q < ℓ p := lt_of_le_of_ne (hpmax q hqU)
          (fun h => (Finset.ne_of_mem_erase hq) (hinj hqK hpK h))
        obtain ⟨a, hqa, hap⟩ := exists_between hqp
        have hab : a < b := hap.trans_le hpb
        have hbelowA : ∃ x ∈ frontier K.space, ℓ x < a :=
          (Topology.exists_mem_frontier_apply_lt_iff hcompact ℓ a).mpr
            ⟨q, K.vertices_subset_space hqK, hqa⟩
        have haboveA : ∃ x ∈ frontier K.space, a < ℓ x :=
          haboveB.imp fun _ hx => ⟨hx.1, hab.trans hx.2⟩
        have hsmallsub : V.filter (fun v => ℓ v ≤ a) ⊆ U := by
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv'.1, hv'.2.trans hab.le⟩
        have hpnot : p ∉ V.filter (fun v => ℓ v ≤ a) := fun h =>
          hap.not_ge (Finset.mem_filter.mp h).2
        have hsmall : (V.filter (fun v => ℓ v ≤ a)).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsmallsub, fun h => hpnot (h.symm ▸ hpU)⟩)
        have hleft := ih _ hsmall a rfl hbelowA haboveA
        have hgap (w : EuclideanSpace ℝ (Fin 3)) (hw : w ∈ K.vertices) (hwp : w ≠ p) :
            ℓ w < a ∨ b < ℓ w := by
          by_cases hwb : ℓ w ≤ b
          · exact Or.inl ((hqmax w (Finset.mem_erase.mpr
              ⟨hwp, Finset.mem_filter.mpr ⟨(hV w).mpr hw, hwb⟩⟩)).trans_lt hqa)
          · exact Or.inr (lt_of_not_ge hwb)
        have hbelowP : ∃ x ∈ frontier K.space, ℓ x < ℓ p :=
          hbelowA.imp fun _ hx => ⟨hx.1, hx.2.trans hap⟩
        have haboveP : ∃ x ∈ frontier K.space, ℓ p < ℓ x :=
          haboveB.imp fun _ hx => ⟨hx.1, hpb.trans_lt hx.2⟩
        have hslab := isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_upper I K hK
            hS
          hreg hconn ℓ hℓ hinj hzero hpK hap
          (fun w hw hwp => (hgap w hw hwp).imp_right (fun h => hpb.trans_lt h)) hbelowA haboveP
        obtain ⟨ga, hga, hgaB⟩ := hfiber a hbelowA haboveA
        have hleftP := isSimplyEmbedded_frontier_sublevel_of_slab I hcompact.isClosed ℓ hℓ hap hleft
            hslab hga hgaB
        rcases hpb.lt_or_eq with hpb | hpb
        · have hslab' := isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_lower I K
            hK hS
            hreg hconn ℓ hℓ hinj hzero hpK hpb
            (fun w hw hwp => (hgap w hw hwp).imp_left (fun h => h.trans hap)) hbelowP haboveB
          obtain ⟨gp, hgp, hgpB⟩ := hfiber (ℓ p) hbelowP haboveP
          exact isSimplyEmbedded_frontier_sublevel_of_slab I hcompact.isClosed ℓ hℓ hpb hleftP
              hslab' hgp hgpB
        · exact hpb ▸ hleftP
      · have hvp : v = p := by
          by_contra h
          exact hrest ⟨v, Finset.mem_erase.mpr ⟨h, hvU⟩⟩
        have hother : ∀ w ∈ K.vertices, w ≠ p → b < ℓ w := by
          intro w hw hwp
          by_contra h
          exact hrest ⟨w, Finset.mem_erase.mpr ⟨hwp,
            Finset.mem_filter.mpr ⟨(hV w).mpr hw, le_of_not_gt h⟩⟩⟩
        obtain ⟨gb, hgb, -⟩ := hfiber b ⟨x, hx, hxb⟩ haboveB
        exact isSimplyEmbedded_frontier_sublevel_of_lt_other_vertices I K ℓ.toLinearMap hpK
          (hvp ▸ hvb) hother ⟨gb, hgb⟩
  exact hrec _ r rfl hbelow habove

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SublevelEmbedding.lean ======
