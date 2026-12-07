-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/RelativeMesh.lean, DifferentialGeometry/Topology/PiecewiseLinear/RelativePieceNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/PieceTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/RelativeExhaustion.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocallyFinitePieceTowerExistence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.RelativeSubdivision
import Submission.DG.Topology.PiecewiseLinear.ExhaustionGeneral
import Submission.DG.Topology.PiecewiseLinear.RelativeDerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.SubdivisionTransport
import Submission.DG.Topology.PiecewiseLinear.LocallyFinitePieceTower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativeMesh.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isSubdivision_diam_lt_preserving_subcomplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {N : ℕ} (hcard : ∀ s ∈ K.faces, s.card ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ ∀ s ∈ R.faces,
        convexHull ℝ (s : Set E) ⊆ (regularNeighborhoodIn K A.space).space ∨
          diam (convexHull ℝ (s : Set E)) < ε := by
  classical
  let B := restrict K A.spaceᶜ
  have := (restrict_faces_finite K A.spaceᶜ).to_subtype
  obtain ⟨B', hB', hfinB', -, hdiam⟩ :=
    exists_isSubdivision_diam_lt B (fun s hs => hcard s hs.1) hε
  have := hfinB'.to_subtype
  have hAB : Disjoint A.space B.space := by
    rw [Set.disjoint_left]
    exact fun x hx hxb => restrict_space_subset K A.spaceᶜ hxb hx
  obtain ⟨R, hR, hfin, hAR, -, -, hfaces⟩ :=
    exists_isSubdivision_extension_of_disjoint_with_face_control hA
      (restrict_faces_subset K A.spaceᶜ) hAB hB'
  refine ⟨R, hR, hfin, hAR, fun s hs => ?_⟩
  rcases hfaces s hs with hsB | ⟨t, ht, htB, hst⟩
  · exact Or.inr (hdiam s hsB)
  · left
    have hmeet : (convexHull ℝ (t : Set E) ∩ A.space).Nonempty := by
      by_contra h
      apply htB
      refine ⟨ht, fun x hx hxA => h ⟨x, hx, hxA⟩⟩
    exact hst.trans ((regularNeighborhoodIn K A.space).convexHull_subset_space
      ⟨ht, t, ht, Finset.Subset.refl t, hmeet⟩)

theorem regularNeighborhoodIn_space_subset_cthickening
    (K : Geometry.SimplicialComplex ℝ E) {A D S : Set E} {ε r : ℝ}
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hfaces : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ D ∨
      diam (convexHull ℝ (s : Set E)) < ε)
    (hDS : D ⊆ S) (hAS : A ⊆ cthickening r S) :
    (regularNeighborhoodIn K A).space ⊆ cthickening (ε + r) S := by
  intro x hx
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyA⟩, hxs⟩ :=
    (regularNeighborhoodIn K A).mem_space_iff.mp hx
  have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
  rcases hfaces t ht with htD | hdiam
  · exact self_subset_cthickening S (hDS (htD hxt))
  · apply cthickening_cthickening_subset hε hr S
    exact mem_cthickening_of_dist_le x y ε (cthickening r S) (hAS hyA)
      ((dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hxt hyt).trans
        hdiam.le)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativeMesh.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativePieceNeighborhood.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [T2Space X]

open Classical in
theorem PLPieceIn.isPLSphere_geometricLink_of_mem_interior {Y : Set X}
    (T : PLPieceIn E (m + 1) X Y) {v : E} (hv : {v} ∈ T.complex.faces)
    (hY : T.map v ∈ interior Y) :
    IsPLSphere m (SimplicialComplex.geometricLink T.complex {v}).space := by
  have := T.finite_faces.to_subtype
  obtain ⟨R, hR, hfin, hstars⟩ :=
    exists_isSubdivision_closedStar_subset (n := m + 1) T.complex T.continuousOn
  have := hfin.to_subtype
  have hvR := hR.singleton_mem hv
  obtain ⟨e, he, hstar⟩ := hstars v hvR
  let T' := T.subdivide R hR hfin
  have hvspace : v ∈ R.space := R.convexHull_subset_space hvR (by simp)
  have hlink := T'.isPLSphere_geometricLink_of_image_mem_nhds hvR e he hstar
    (T'.image_mem_nhds_of_mem_nhds hvspace (mem_interior_iff_mem_nhds.mp hY)
      (closedStar_mem_nhdsWithin R v))
  exact (isPLSphere_geometricLink_iff_of_isSubdivision hR hv).mp hlink

open Classical in
theorem PLPieceIn.exists_manifold_neighborhood_preserving_subcomplex {Q : Set X}
    (T : PLPieceIn E (m + 1) X Q) (A : Geometry.SimplicialComplex ℝ E)
    (hA : A.faces ⊆ T.complex.faces)
    (hAQ : T.map '' (regularNeighborhoodIn T.complex A.space).space ⊆ interior Q)
    {C : Set X} (hC : IsCompact C) (hCQ : C ⊆ interior Q) :
    ∃ P : Set X, ∃ T' : PLPieceIn E (m + 1) X P,
      ∃ L : Geometry.SimplicialComplex ℝ E,
        IsCombinatorialManifoldWithBoundary (m + 1) T'.complex ∧
          L.faces ⊆ T'.complex.faces ∧ A.faces ⊆ L.faces ∧ C ⊆ T'.map '' L.space ∧
            C ⊆ interior P ∧ P ⊆ interior Q ∧ T'.map = T.map ∧
              T'.map '' (regularNeighborhoodIn T'.complex L.space).space ⊆ interior P := by
  have := T.finite_faces.to_subtype
  have hcompact := (PiecewiseLinear.isPolyhedron_space T.complex).isCompact
  obtain ⟨O, hO, hpre⟩ := continuousOn_iff'.mp T.continuousOn (interior Q) isOpen_interior
  let D := (regularNeighborhoodIn T.complex A.space).space
  let C' := T.complex.space ∩ T.map ⁻¹' C
  have hC' : IsCompact C' := hcompact.of_isClosed_subset
    (T.continuousOn.preimage_isClosed_of_isClosed hcompact.isClosed hC.isClosed) inter_subset_left
  have hD : IsCompact D := (PiecewiseLinear.isPolyhedron_space
    (regularNeighborhoodIn T.complex A.space)).isCompact
  have hC'O : C' ⊆ O := by
    intro x hx
    have hh : x ∈ T.map ⁻¹' interior Q ∩ T.complex.space := ⟨hCQ hx.2, hx.1⟩
    rw [hpre] at hh
    exact hh.1
  have hDO : D ⊆ O := by
    intro x hx
    have hh : x ∈ T.map ⁻¹' interior Q ∩ T.complex.space :=
      ⟨hAQ ⟨x, hx, rfl⟩, space_regularNeighborhoodIn_subset _ _ hx⟩
    rw [hpre] at hh
    exact hh.1
  have hAD : A.space ⊆ D := fun x hx =>
    mem_of_mem_nhdsWithin (space_mono_of_faces_subset hA hx)
      (regularNeighborhoodIn_mem_nhdsWithin T.complex A.space hx)
  obtain ⟨δ, hδ, hthick⟩ := (hC'.union hD).exists_cthickening_subset_open hO
    (union_subset hC'O hDO)
  let ε := δ / 4
  have hε : 0 < ε := div_pos hδ (by norm_num)
  obtain ⟨R, hR, hfinR, hAR, hfaces⟩ := exists_isSubdivision_diam_lt_preserving_subcomplex
    T.complex A hA (fun s hs => card_le_finrank_succ_of_mem_faces T.complex hs) hε
  have := hfinR.to_subtype
  let L₀ := regularNeighborhoodIn R (C' ∪ A.space)
  let L₁ := regularNeighborhoodIn R L₀.space
  have hbase : C' ∪ A.space ⊆ cthickening 0 (C' ∪ D) :=
    (union_subset subset_union_left (hAD.trans subset_union_right)).trans
      (self_subset_cthickening _)
  have hbound₀ : L₀.space ⊆ cthickening ε (C' ∪ D) := by
    simpa only [add_zero] using regularNeighborhoodIn_space_subset_cthickening R hε.le le_rfl
      hfaces subset_union_right hbase
  have hbound₁ : L₁.space ⊆ cthickening (ε + ε) (C' ∪ D) :=
    regularNeighborhoodIn_space_subset_cthickening R hε.le hε.le hfaces subset_union_right hbound₀
  have houter : (regularNeighborhoodIn R L₁.space).space ⊆ O :=
    (regularNeighborhoodIn_space_subset_cthickening R hε.le (add_nonneg hε.le hε.le)
      hfaces subset_union_right hbound₁).trans
        ((cthickening_mono (by dsimp [ε]; linarith) _).trans hthick)
  have hAL₀ : A.faces ⊆ L₀.faces := by
    intro s hs
    exact ⟨hAR hs, s, hAR hs, Finset.Subset.refl s,
      s.centroid ℝ id, s.centroid_mem_convexHull (A.nonempty_of_mem_faces hs),
        Or.inr (A.convexHull_subset_space hs
          (s.centroid_mem_convexHull (A.nonempty_of_mem_faces hs)))⟩
  have hL₀R : L₀.faces ⊆ R.faces := fun _ hs => hs.1
  have hL₁R : L₁.faces ⊆ R.faces := fun _ hs => hs.1
  have hL₀L₁ : L₀.space ⊆ L₁.space := fun x hx =>
    mem_of_mem_nhdsWithin (space_mono_of_faces_subset hL₀R hx)
      (regularNeighborhoodIn_mem_nhdsWithin R L₀.space hx)
  have hdeep : ∀ x ∈ A.space, L₁.space ∈ 𝓝[R.space] x := fun x hx =>
    regularNeighborhoodIn_mem_nhdsWithin R L₀.space (space_mono_of_faces_subset hAL₀ hx)
  have hC'L₀ : C' ⊆ L₀.space := fun x hx =>
    mem_of_mem_nhdsWithin (hR.space_eq.symm ▸ hx.1)
      (regularNeighborhoodIn_mem_nhdsWithin R (C' ∪ A.space) (Or.inl hx))
  have hlocal : IsLocallyCombinatorialManifoldWithBoundary m R L₁.space := by
    rintro v hv ⟨s, hs, hvs, x, hxs, hxL⟩
    have hvO : v ∈ O := houter ((regularNeighborhoodIn R L₁.space).convexHull_subset_space
      ⟨hs, s, hs, Finset.Subset.refl s, x, hxs, hxL⟩ (subset_convexHull ℝ _ hvs))
    have hvK : v ∈ T.complex.space := hR.space_eq ▸ R.convexHull_subset_space hv (by simp)
    have hm : v ∈ O ∩ T.complex.space := ⟨hvO, hvK⟩
    rw [← hpre] at hm
    exact Or.inl ((T.subdivide R hR hfinR).isPLSphere_geometricLink_of_mem_interior hv hm.1)
  let N := relativeDerivedNeighborhood hAR L₁
  have hNspace : N.space = (derivedNeighborhood R L₁).space :=
    relativeDerivedNeighborhood_space hAR L₁ hL₁R hdeep
  have hman : IsCombinatorialManifoldWithBoundary (m + 1) N :=
    hlocal.relativeDerivedNeighborhood hAR L₁ hL₁R hdeep
  have hNsub := relativeDerivedNeighborhood_faces_subset hAR L₁
  have hNfin := relativeSecondDerived_faces_finite hAR
  have hNbase := relativeSecondDerived_isSubdivision hAR
  have hL₀DN : L₀.space ⊆ (derivedNeighborhood R L₁).space := fun x hx =>
    mem_of_mem_nhdsWithin (space_mono_of_faces_subset hL₀R hx)
      (derivedNeighborhood_mem_nhdsWithin hL₁R (hL₀L₁ hx))
  have hNO : N.space ⊆ O := by
    rw [hNspace]
    apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst
    exact ((regularNeighborhoodIn R L₁.space).convexHull_subset_space
      ⟨ht, t, ht, Finset.Subset.refl t, s.centroid ℝ id, hst,
        L₁.convexHull_subset_space hs (s.centroid_mem_convexHull (L₁.nonempty_of_mem_faces
            hs))⟩).trans
          houter
  let L := PiecewiseLinear.restrict N L₀.space
  have hLspace : L.space = L₀.space := by
    apply Subset.antisymm (restrict_space_subset _ _)
    intro x hx
    obtain ⟨s, hs, hxs⟩ :=
      (PiecewiseLinear.restrict (relativeSecondDerived hAR) L₀.space).mem_space_iff.mp
      ((hNbase.restrict L₀ hL₀R).space_eq.symm ▸ hx)
    exact L.convexHull_subset_space ⟨⟨hs.1, hs.2.trans hL₀DN⟩, hs.2⟩ hxs
  have hAL : A.faces ⊆ L.faces := by
    intro s hs
    have hsL₀ := L₀.convexHull_subset_space (hAL₀ hs)
    exact ⟨⟨faces_subset_relativeSecondDerived hAR hs, hsL₀.trans hL₀DN⟩, hsL₀⟩
  have hregL : (regularNeighborhoodIn N L.space).space ⊆ L₁.space := by
    have hsub : (regularNeighborhoodIn N L.space).space ⊆
        (regularNeighborhoodIn (relativeSecondDerived hAR) L.space).space := by
      intro x hx
      obtain ⟨s, ⟨hs, t, ht, hst, hmeet⟩, hxs⟩ :=
        (regularNeighborhoodIn N L.space).mem_space_iff.mp hx
      exact (regularNeighborhoodIn (relativeSecondDerived hAR) L.space).convexHull_subset_space
        ⟨hNsub hs, t, hNsub ht, hst, hmeet⟩ hxs
    have hh := hsub.trans (regularNeighborhoodIn_space_subset_of_isSubdivision hNbase L.space)
    simpa only [hLspace] using hh
  let T' := (T.subdivide (relativeSecondDerived hAR) (hNbase.trans hR) hNfin).restrict N hNsub
  have hNK : N.space ⊆ T.complex.space :=
    (relativeDerivedNeighborhood_space_subset hAR L₁).trans hR.space_eq.subset
  have hL₁interior : T.map '' L₁.space ⊆ interior (T.map '' N.space) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxK : x ∈ T.complex.space := hR.space_eq ▸ space_mono_of_faces_subset hL₁R hx
    have hxO : x ∈ O := houter (mem_of_mem_nhdsWithin
      (space_mono_of_faces_subset hL₁R hx) (regularNeighborhoodIn_mem_nhdsWithin R L₁.space hx))
    have hm : x ∈ O ∩ T.complex.space := ⟨hxO, hxK⟩
    rw [← hpre] at hm
    apply mem_interior_iff_mem_nhds.mpr
    apply T.image_mem_nhds_of_mem_nhds hxK (mem_interior_iff_mem_nhds.mp hm.1)
    rw [← hR.space_eq]
    exact relativeDerivedNeighborhood_mem_nhdsWithin hAR L₁ hL₁R hdeep hx
  have hCimage : C ⊆ T'.map '' L.space := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := T.bijOn.surjOn (interior_subset (hCQ hy))
    exact ⟨x, hLspace.symm ▸ hC'L₀ ⟨hx, hy⟩, rfl⟩
  refine ⟨T.map '' N.space, T', L, hman, restrict_faces_subset _ _, hAL, hCimage, ?_, ?_, rfl, ?_⟩
  · exact hCimage.trans ((image_mono (hLspace.subset.trans hL₀L₁)).trans hL₁interior)
  · rintro _ ⟨x, hx, rfl⟩
    have hm : x ∈ O ∩ T.complex.space := ⟨hNO hx, hNK hx⟩
    rw [← hpre] at hm
    exact hm.1
  · exact (image_mono hregL).trans hL₁interior

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativePieceNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PieceTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isGlueIso_of_faces_eq_linearEquiv [DecidableEq E] [DecidableEq F]
    (K : Geometry.SimplicialComplex ℝ E) (K' : Geometry.SimplicialComplex ℝ F) (L : E ≃ₗ[ℝ] F)
    (hfaces : K'.faces = simplicialImageFaces K L) : IsGlueIso K K' L L.symm := by
  refine ⟨fun s hs => hfaces.symm.subset ⟨s, hs, rfl⟩, ?_,
    fun _ _ v _ => L.symm_apply_apply v, fun _ _ v _ => L.apply_symm_apply v⟩
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hfaces.subset ht
  rw [Finset.image_image]
  have heq : s.image (L.symm ∘ L) = s.image id :=
    Finset.image_congr fun v _ => L.symm_apply_apply v
  rwa [heq, Finset.image_id]

theorem PLPieceIn.exists_transport_with_regularNeighborhood
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces) :
    ∃ T' : PLPieceIn F n X Y, ∃ B' : Geometry.SimplicialComplex ℝ F,
      B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' L L.symm ∧
        (∀ x ∈ B.space, T'.map (L x) = T.map x) ∧
          T'.map '' (regularNeighborhoodIn T'.complex B'.space).space =
            T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  obtain ⟨T', hfaces, hmap⟩ := T.exists_transport L
  have hiso := isGlueIso_of_faces_eq_linearEquiv T.complex T'.complex L hfaces
  obtain ⟨B', hB', hisoB⟩ := hiso.exists_subcomplex B hB
  have hsub := space_mono_of_faces_subset hB
  have hsimp : EqOn (simplicialMap T.complex L) L T.complex.space :=
    simplicialMap_eq_of_forall_affineOn T.complex L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have hsimpB : EqOn (simplicialMap B L) L B.space :=
    simplicialMap_eq_of_forall_affineOn B L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have himageB : simplicialMap T.complex L '' B.space = B'.space :=
    ((hsimp.mono hsub).image_eq.trans hsimpB.image_eq.symm).trans hisoB.image_left
  have hreg : L '' (regularNeighborhoodIn T.complex B.space).space =
      (regularNeighborhoodIn T'.complex B'.space).space := by
    have hh := hiso.image_regularNeighborhoodIn hsub
    rw [himageB] at hh
    exact (hsimp.mono (space_regularNeighborhoodIn_subset _ _)).image_eq.symm.trans hh
  refine ⟨T', B', hB', hisoB, fun x hx => hmap x (hsub hx), ?_⟩
  rw [← hreg, image_image]
  exact (show EqOn (T'.map ∘ L) T.map (regularNeighborhoodIn T.complex B.space).space from
    fun x hx => hmap x (space_regularNeighborhoodIn_subset _ _ hx)).image_eq

open Classical in
theorem PLPieceIn.exists_pLPiece_with_regularNeighborhood [FiniteDimensional ℝ E] [DecidableEq E]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : PLPieceIn E n X Y) (B : Geometry.SimplicialComplex ℝ E)
    (hB : B.faces ⊆ T.complex.faces) :
    ∃ T' : PLPiece n X Y,
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : E → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → E,
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space =
                  T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  obtain ⟨T', B', hB', hiso, hmap, hreg⟩ := T.exists_transport_with_regularNeighborhood L B hB
  refine ⟨⟨Module.finrank ℝ E, T'⟩, B', L, L.symm, hB', hiso, ?_, hreg⟩
  intro x hx
  have heq := simplicialMap_eq_of_forall_affineOn B L
    (fun _ _ => ⟨(L : E →ₗ[ℝ] _).toAffineMap, fun _ _ => rfl⟩) hx
  exact (congrArg T'.map heq).trans (hmap x hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PieceTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativeExhaustion.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [T2Space X] [HasGroupoid X (plGroupoid n)]

open Classical in
theorem PLPiece.exists_union_chart_with_regularNeighborhood {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (hdis : Disjoint (T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space)
      (e.symm '' C)) :
    ∃ T' : PLPiece n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space ⊆
                  T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space := by
  have hdis' : Disjoint (regularNeighborhoodIn T.piece.complex B.space).space
      (T.piece.complex.space ∩ T.piece.map ⁻¹' (e.symm '' C)) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩ hy.2
  obtain ⟨Q, A, φ, φ', hA, hiso, hmap, hreg⟩ :=
    T.piece.exists_glue_chart_with_regularNeighborhood e he hC hCe B hB hdis'
  obtain ⟨T', B', ψ, ψ', hB', hiso', hmap', hreg'⟩ := Q.exists_pLPiece_with_regularNeighborhood A hA
  refine ⟨T', B', ψ ∘ φ, φ' ∘ ψ', hB', hiso.trans hiso', ?_, hreg'.subset.trans hreg⟩
  intro x hx
  rw [← hiso.simplicialMap_comp ψ hx]
  exact (hmap' _ (hiso.mapsTo_left hx)).trans (hmap x hx)

open Classical in
theorem PLPiece.exists_union_charts_with_regularNeighborhood {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces) {ι : Type*} (V : ι → Set X)
    (hV : ∀ i, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      e ∈ atlas (EuclideanSpace ℝ (Fin n)) X ∧
        ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧ C ⊆ e.target ∧ V i = e.symm '' C)
    (t : Finset ι)
    (hdis : ∀ i ∈ t, Disjoint (T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space)
      (V i)) :
    ∃ T' : PLPiece n X (Y ∪ ⋃ i ∈ t, V i),
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space ⊆
                  T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space := by
  revert hdis
  induction t using Finset.induction_on with
  | empty =>
    intro _
    have hset : Y ∪ ⋃ i ∈ (∅ : Finset ι), V i = Y := by simp
    rw [hset]
    refine ⟨T, B, id, id, hB, ⟨fun s hs => by simpa using hs,
      fun s hs => by simpa using hs, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, Subset.refl _⟩
    intro x hx
    exact congrArg T.piece.map (simplicialMap_eq_of_forall_affineOn B id
      (fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩) hx)
  | @insert a t _ ih =>
    intro hdis
    obtain ⟨T₁, B₁, φ, φ', hB₁, hiso, hmap, hreg⟩ :=
      ih (fun i hi => hdis i (Finset.mem_insert_of_mem hi))
    obtain ⟨e, he, C, hC, hCe, hVa⟩ := hV a
    have hdis₁ : Disjoint (T₁.piece.map '' (regularNeighborhoodIn T₁.piece.complex B₁.space).space)
        (e.symm '' C) := hVa ▸ (hdis a (Finset.mem_insert_self a t)).mono_left hreg
    have hset : (Y ∪ ⋃ i ∈ t, V i) ∪ e.symm '' C = Y ∪ ⋃ i ∈ insert a t, V i := by
      rw [Finset.set_biUnion_insert, ← hVa]
      ext x
      simp only [mem_union]
      tauto
    rw [← hset]
    obtain ⟨T₂, B₂, ψ, ψ', hB₂, hiso', hmap', hreg'⟩ :=
      T₁.exists_union_chart_with_regularNeighborhood B₁ hB₁ e he hC hCe hdis₁
    refine ⟨T₂, B₂, ψ ∘ φ, φ' ∘ ψ', hB₂, hiso.trans hiso', ?_, hreg'.trans hreg⟩
    intro x hx
    rw [← hiso.simplicialMap_comp ψ hx]
    exact (hmap' _ (hiso.mapsTo_left hx)).trans (hmap x hx)

open Classical in
theorem PLPiece.exists_neighborhood_preserving_subcomplex {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces)
    (hBY : T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space ⊆ interior Y)
    {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hYU : Y ⊆ U) (hCU : C ⊆ U) :
    ∃ Q : Set X, ∃ T' : PLPiece n X Q,
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            Y ∪ C ⊆ interior Q ∧ Q ⊆ U ∧ B'.faces ⊆ T'.piece.complex.faces ∧
              IsGlueIso B B' φ φ' ∧
                (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x) ∧
                  T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space ⊆
                    T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space := by
  let D := T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space
  have hDc : IsCompact D :=
    (T.piece.restrict (regularNeighborhoodIn T.piece.complex B.space) (fun _ hs => hs.1)).isCompact
  let S := (Y ∪ C) \ interior Y
  have hS : IsCompact S := (T.piece.isCompact.union hC).diff isOpen_interior
  have hSU : S ⊆ U \ D := by
    intro x hx
    exact ⟨hx.1.elim (fun h => hYU h) (fun h => hCU h), fun h => hx.2 (hBY h)⟩
  have hlocal : ∀ x : S, ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope P ∧
      P ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).target ∧
        (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).symm '' P ∈ 𝓝 (x : X) ∧
          (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).symm '' P ⊆ U \ D := fun x =>
    exists_isHPolytope_image_symm_mem_nhds_subset (hU.sdiff hDc.isClosed) (hSU x.property)
  choose P hP hPe hPx hPU using hlocal
  let V : S → Set X := fun x => (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).symm '' P x
  have hcover : S ⊆ ⋃ x : S, interior (V x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hPx ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : S => interior (V x))
    (fun _ => isOpen_interior) hcover
  have hV : ∀ i : S, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      e ∈ atlas (EuclideanSpace ℝ (Fin n)) X ∧
        ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope P ∧ P ⊆ e.target ∧ V i = e.symm '' P :=
    fun i => ⟨chartAt _ (i : X), chart_mem_atlas _ _, P i, hP i, hPe i, rfl⟩
  have hdis : ∀ i ∈ t, Disjoint D (V i) := by
    intro i _
    rw [Set.disjoint_left]
    exact fun x hx hy => (hPU i hy).2 hx
  obtain ⟨T', B', φ, φ', hB', hiso, hmap, hreg⟩ :=
    T.exists_union_charts_with_regularNeighborhood B hB V hV t hdis
  refine ⟨Y ∪ ⋃ i ∈ t, V i, T', B', φ, φ', ?_, ?_, hB', hiso, hmap, hreg⟩
  · intro x hx
    by_cases hxY : x ∈ interior Y
    · exact interior_mono subset_union_left hxY
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht ⟨hx, hxY⟩)
      exact interior_mono (fun y hy => Or.inr (mem_iUnion₂.mpr ⟨i, hi, hy⟩)) hxi
  · refine union_subset hYU (iUnion₂_subset fun i _ => ?_)
    exact (hPU i).trans sdiff_subset

open Classical in
theorem PLPiece.exists_manifold_neighborhood_with_core {m : ℕ} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [T2Space X] [HasGroupoid X (plGroupoid (m + 1))] {Y : Set X} (T : PLPiece (m + 1) X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces)
    (hBY : T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space ⊆ interior Y)
    {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hYU : Y ⊆ U) (hCU : C ⊆ U) :
    ∃ P : Set X, ∃ T' : PLPiece (m + 1) X P,
      ∃ L A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            IsCombinatorialManifoldWithBoundary (m + 1) T'.piece.complex ∧ P ⊆ U ∧
              L.faces ⊆ T'.piece.complex.faces ∧ Y ∪ C ⊆ T'.piece.map '' L.space ∧
                Y ∪ C ⊆ interior P ∧
                  T'.piece.map '' (regularNeighborhoodIn T'.piece.complex L.space).space ⊆
                    interior P ∧ A.faces ⊆ L.faces ∧ IsGlueIso B A φ φ' ∧
                      ∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x := by
  obtain ⟨Q, TQ, A, φ, φ', hYQ, hQU, hA, hiso, hmap, hreg⟩ :=
    T.exists_neighborhood_preserving_subcomplex B hB hBY hC hU hYU hCU
  have hAQ : TQ.piece.map '' (regularNeighborhoodIn TQ.piece.complex A.space).space ⊆
      interior Q := hreg.trans (hBY.trans (interior_subset.trans (fun _ hy => hYQ (Or.inl hy))))
  obtain ⟨P, TP, L, hman, hL, hAL, hcover, hYP, hPQ, hTP, hdeep⟩ :=
    TQ.piece.exists_manifold_neighborhood_preserving_subcomplex A hA hAQ
      (T.piece.isCompact.union hC) hYQ
  refine ⟨P, ⟨TQ.ambientDim, TP⟩, L, A, φ, φ', hman,
    hPQ.trans (interior_subset.trans hQU), hL, hcover, hYP, hdeep, hAL, hiso, ?_⟩
  intro x hx
  change TP.map (simplicialMap B φ x) = T.piece.map x
  rw [hTP]
  exact hmap x hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativeExhaustion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFinitePieceTowerExistence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private structure ManifoldPieceWithInteriorCore (m : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (U : Set X) where
  support : Set X
  piece : PLPiece (m + 1) X support
  core : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin piece.ambientDim))
  manifold : IsCombinatorialManifoldWithBoundary (m + 1) piece.piece.complex
  subset : support ⊆ U
  core_le : core.faces ⊆ piece.piece.complex.faces
  regularNeighborhood_subset : piece.piece.map ''
    (regularNeighborhoodIn piece.piece.complex core.space).space ⊆ interior support

variable {m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [T2Space X] [SecondCountableTopology X]
  [Nonempty X] [HasGroupoid X (plGroupoid (m + 1))]

theorem exists_locallyFinitePieceTower_of_isOpen {U : Set X} (hU : IsOpen U) :
    ∃ T : LocallyFinitePieceTower (m + 1) X U,
      ∀ i, IsCombinatorialManifoldWithBoundary (m + 1) (T.piece i).piece.complex := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1)))
      X
  have := hU.locallyCompactSpace
  let C : ℕ → Set X := fun i => ((↑) : U → X) '' compactCovering U i
  have hC : ∀ i, IsCompact (C i) := fun i =>
    (isCompact_compactCovering U i).image continuous_subtype_val
  have hCU : ∀ i, C i ⊆ U := by
    rintro i x ⟨y, _, rfl⟩
    exact y.property
  have hcover : ∀ x ∈ U, ∃ i, x ∈ C i := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    exact ⟨i, ⟨x, hx⟩, hi, rfl⟩
  let S := ManifoldPieceWithInteriorCore m X U
  let start : S := {
    support := ∅
    piece := ⟨0, PLPieceIn.empty (EuclideanSpace ℝ (Fin 0))⟩
    core := ⊥
    manifold := by intro v hv; exact False.elim hv
    subset := empty_subset _
    core_le := fun _ hs => False.elim hs
    regularNeighborhood_subset := by
      rintro _ ⟨x, hx, rfl⟩
      have hxK := space_regularNeighborhoodIn_subset _ _ hx
      change x ∈ (⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space at hxK
      simp only [space_bot, Set.mem_empty_iff_false] at hxK }
  have hstep : ∀ i (P : S), ∃ Q : S,
      ∃ A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin Q.piece.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin P.piece.ambientDim) → EuclideanSpace ℝ (Fin Q.piece.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin Q.piece.ambientDim) → EuclideanSpace ℝ (Fin
              P.piece.ambientDim),
            P.support ∪ C i ⊆ Q.piece.piece.map '' Q.core.space ∧
              P.support ∪ C i ⊆ interior Q.support ∧ A.faces ⊆ Q.core.faces ∧
                IsGlueIso P.core A φ φ' ∧ ∀ x ∈ P.core.space,
                  Q.piece.piece.map (simplicialMap P.core φ x) = P.piece.piece.map x := by
    intro i P
    obtain ⟨Y, T, L, A, φ, φ', hman, hYU, hL, hcover, hinterior, hdeep, hA, hiso, hmap⟩ :=
      P.piece.exists_manifold_neighborhood_with_core P.core P.core_le P.regularNeighborhood_subset
        (hC i) hU P.subset (hCU i)
    exact ⟨⟨Y, T, L, hman, hYU, hL, hdeep⟩, A, φ, φ', hcover, hinterior, hA, hiso, hmap⟩
  choose f A φ φ' hcore hinterior hA hiso hmap using hstep
  let seq : ℕ → S := Nat.rec start (fun i P => f i P)
  let T : LocallyFinitePieceTower (m + 1) X U := {
    N := fun i => (seq i).support
    piece := fun i => (seq i).piece
    subset_nhdsWithin := fun i x hx => mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (hinterior i (seq i) (Or.inl hx)))
    iUnion_eq := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact (seq i).subset hi
      · intro x hx
        obtain ⟨i, hi⟩ := hcover x hx
        exact mem_iUnion.mpr ⟨i + 1, interior_subset (hinterior i (seq i) (Or.inr hi))⟩
    core := fun i => (seq i).core
    core_le := fun i => (seq i).core_le
    subset_core := fun i _ hx => hcore i (seq i) (Or.inl hx)
    coreImage := fun i => A i (seq i)
    coreImage_le := fun i => hA i (seq i)
    embed := fun i => φ i (seq i)
    embedInv := fun i => φ' i (seq i)
    embed_isGlueIso := fun i => hiso i (seq i)
    map_embed := fun i => hmap i (seq i) }
  exact ⟨T, fun i => (seq i).manifold⟩

theorem isLocallyFinitePolyhedralManifoldWithBoundary_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) U :=
  exists_locallyFinitePieceTower_of_isOpen hU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFinitePieceTowerExistence.lean ======
