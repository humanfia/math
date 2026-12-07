-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SplittingDiskBoundaryTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterRecognition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTopInteriors.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualOuterSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSplitSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.GraphDualCellRestriction
import Submission.DG.Topology.PiecewiseLinear.PLDiskCapRemoval
import Submission.DG.Topology.PiecewiseLinear.SplittingDiskRim
import Submission.DG.Topology.PiecewiseLinear.UpperLinkBoundary
import Submission.DG.Topology.PiecewiseLinear.UpperLinkSubcomplex
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualSubcomplex
import Submission.DG.Topology.PiecewiseLinear.Section34CompactOuterFace
import Submission.DG.Topology.PiecewiseLinear.GraphDualCellIncidence
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualCellInteriors

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SplittingDiskBoundaryTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundaryComplex_starComplex_eq_geometricLink {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {v : E}
    (hv : {v} ∈ K.faces)
    (hlink : IsPLSphere n (SimplicialComplex.geometricLink K {v}).space) :
    boundaryComplex (n + 1) (starComplex K v) =
      SimplicialComplex.geometricLink K {v} := by
  ext s
  rw [hK.mem_boundaryComplex_starComplex_faces_iff hv hlink,
    SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨hs, hvs⟩
    exact ⟨K.nonempty_of_mem_faces hs.1, hvs, hs.2⟩
  · rintro ⟨hne, hvs, hins⟩
    exact ⟨⟨K.down_closed hins (Finset.subset_insert _ _) hne, hins⟩, hvs⟩

open Classical in
theorem boundaryComplex_splittingDisk_eq_upperLink
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {e : Finset E}
    (he : e ∈ K.faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    boundaryComplex 2 (splittingDisk K e he) =
      upperLink (dualCell K e he) {e.centroid ℝ id} := by
  let D := dualCell K e he
  let _ : Finite D.faces := (dualCell_faces_finite K he).to_subtype
  have hDball : IsPLBall 2 D.space := by
    exact hK.isPLBall_dualCell K he (k := 1) hcard (by omega)
  have hc : {e.centroid ℝ id} ∈ D.faces := singleton_centroid_mem_dualCell K he
  have hlink : IsPLSphere 1
      (SimplicialComplex.geometricLink D {e.centroid ℝ id}).space := by
    rw [show D = dualCell K e he from rfl, geometricLink_dualCell K he]
    exact hK.isPLSphere_upperLink_of_not_mem_boundaryComplex K he hebd
      (k := 1) hcard (by omega)
  have hsub := barycentricSubdivision_isSubdivision D
  have hlink' : IsPLSphere 1
      (SimplicialComplex.geometricLink (barycentricSubdivision D)
        {e.centroid ℝ id}).space :=
    (isPLSphere_geometricLink_iff_of_isSubdivision hsub hc).mpr hlink
  change boundaryComplex 2 (starComplex (barycentricSubdivision D) (e.centroid ℝ id)) = _
  rw [boundaryComplex_starComplex_eq_geometricLink _
    hDball.isCombinatorialManifoldWithBoundary.barycentricSubdivision
    (hsub.singleton_mem hc) hlink', geometricLink_barycentricSubdivision_singleton D hc]

open Classical in
theorem boundaryComplex_splittingDisk_inter_subcomplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ A.faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    (boundaryComplex 2 (splittingDisk K e (hAK he))).space ∩ A.space =
      (upperLink (dualCell A e he) {e.centroid ℝ id}).space := by
  rw [boundaryComplex_splittingDisk_eq_upperLink K hK (hAK he) hcard hebd]
  have hsub : (upperLink (dualCell K e (hAK he)) {e.centroid ℝ id}).space ⊆
      (dualCell K e (hAK he)).space := by
    exact (space_mono_of_faces_subset (upperLink_faces_subset _ _)).trans
      (barycentricSubdivision_isSubdivision _).space_eq.subset
  calc
    _ = (upperLink (dualCell K e (hAK he)) {e.centroid ℝ id}).space ∩
        (dualCell A e he).space := by
      rw [← dualCell_space_inter_subcomplex K A hAK he]
      ext x
      exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    _ = _ := upperLink_space_inter_subcomplex _ _
      (dualCell_faces_subset_of_subcomplex K A hAK he) _

open Classical in
theorem isPLBall_boundary_splittingDisk_inter_subcomplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ (boundaryComplex 3 A).faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    IsPLBall 1 ((boundaryComplex 2 (splittingDisk K e
      (hAK (boundaryComplex_faces_subset 3 A he)))).space ∩ A.space) := by
  have heA := boundaryComplex_faces_subset 3 A he
  rw [boundaryComplex_splittingDisk_inter_subcomplex K A hK hAK heA hcard hebd]
  let D := dualCell A e heA
  let _ : Finite D.faces := (dualCell_faces_finite A heA).to_subtype
  have hDball : IsPLBall 2 D.space :=
    hA.isPLBall_dualCell A heA (k := 1) hcard (by omega)
  have hc : {e.centroid ℝ id} ∈ D.faces := singleton_centroid_mem_dualCell A heA
  have hcbd : {e.centroid ℝ id} ∈ (boundaryComplex 2 D).faces := by
    apply (hDball.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_faces_iff D).mpr
    refine ⟨hc, by simp, ?_⟩
    rw [Finset.card_singleton, show 2 - 1 = 1 from rfl,
      show D = dualCell A e heA from rfl, geometricLink_dualCell A heA]
    exact hA.isPLBall_upperLink_of_mem_boundaryComplex A he (k := 1) hcard
  exact hDball.isCombinatorialManifoldWithBoundary.isPLBall_upperLink_of_mem_boundaryComplex
    D hcbd (k := 0) (Finset.card_singleton _)

open Classical in
theorem isPLBall_closure_boundary_splittingDisk_sdiff
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ (boundaryComplex 3 A).faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    IsPLBall 1 (closure ((boundaryComplex 2 (splittingDisk K e
      (hAK (boundaryComplex_faces_subset 3 A he)))).space \ A.space)) := by
  have heK := hAK (boundaryComplex_faces_subset 3 A he)
  let D := splittingDisk K e heK
  let _ : Finite D.faces := (splittingDisk_faces_finite K heK).to_subtype
  have hD : IsPLBall 2 D.space :=
    hK.isPLBall_splittingDisk K heK (k := 1) hcard (by omega)
  have hS := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have htrace := isPLBall_boundary_splittingDisk_inter_subcomplex K A hK hA hAK
    he hcard hebd
  have h := hS.isPLBall_closure_sdiff_one htrace inter_subset_left
  have heq : (boundaryComplex 2 D).space \ ((boundaryComplex 2 D).space ∩ A.space) =
      (boundaryComplex 2 D).space \ A.space := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  exact heq ▸ h

open Classical in
theorem exists_parametrizations_boundary_splittingDisk_complement
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ (boundaryComplex 3 A).faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    let S := (boundaryComplex 2 (splittingDisk K e
      (hAK (boundaryComplex_faces_subset 3 A he)))).space
    ∃ γ δ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (S ∩ A.space) ∧
      IsPLHomeomorphOn δ (Icc 0 1) (closure (S \ A.space)) ∧
      δ 0 = γ 0 ∧ δ 1 = γ 1 ∧
      (S ∩ A.space) ∩ closure (S \ A.space) = {γ 0, γ 1} := by
  dsimp only
  have heK := hAK (boundaryComplex_faces_subset 3 A he)
  let D := splittingDisk K e heK
  let _ : Finite D.faces := (splittingDisk_faces_finite K heK).to_subtype
  have hD : IsPLBall 2 D.space :=
    hK.isPLBall_splittingDisk K heK (k := 1) hcard (by omega)
  have hS := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have htrace := isPLBall_boundary_splittingDisk_inter_subcomplex K A hK hA hAK
    he hcard hebd
  obtain ⟨γ, hγ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one htrace
  obtain ⟨δ, hδ, hδ0, hδ1, hmeet, -⟩ :=
    hS.exists_isPLHomeomorphOn_closure_sdiff hγ inter_subset_left
  have heq : (boundaryComplex 2 D).space \ ((boundaryComplex 2 D).space ∩ A.space) =
      (boundaryComplex 2 D).space \ A.space := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [heq] at hδ hmeet
  exact ⟨γ, δ, hγ, hδ, hδ0, hδ1, hmeet⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SplittingDiskBoundaryTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterRecognition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
private theorem exists_parametrization_compact_outerFace
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K) :
    ∃ r : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (compactDualCutCell M K hKM (.outerFace o)) ∧
      r '' stdSimplexBoundary 2 = compactDualCutCell M K hKM (.outerFace o) ∩
        (K.space ∪ ⋃ e : Section34CompactEdgeIndex K K, compactDualSplitDisk M K hKM e) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let L := restrict K (section34CompactGraphSkeleton K)
  let v := o.1.1.centroid ℝ id
  have hvs : {v} = o.1.1 := singleton_centroid_eq_compactVertexIndex o.1
  have hvL : {v} ∈ L.faces := by
    rw [hvs]
    exact ⟨o.1.2.1, o.1.2.2.2⟩
  have hvB : {v} ∈ (boundaryComplex 3 K).faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K)
      (show {v} ∈ K.faces by rw [hvs]; exact o.1.2.1)
      (by simpa only [Finset.centroid_singleton, id_eq] using
        centroid_mem_openSimplex (Finset.singleton_nonempty v))
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact o.2 (hvs ▸ Finset.mem_singleton_self v)
  have hBTransport : @boundaryComplex E3 _ _ dNative 3 K = boundaryComplex 3 K :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 K)
      (Subsingleton.elim _ _)
  have hvBNative : {v} ∈ (@boundaryComplex E3 _ _ dNative 3 K).faces := hBTransport.symm ▸ hvB
  obtain ⟨r, hr, hrb⟩ := exists_isPLHomeomorphOn_graphDualCell_outer_boundary M K L hM hK hKM
    (restrict_faces_subset K _)
    (fun _ hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs)
    hint hvL hvBNative
  have hU : (⋃ e : {e : Finset E3 // e ∈ L.faces ∧ e.card = 2},
      (splittingDisk M e.1 (hKM ((restrict_faces_subset K _) e.2.1))).space) =
        ⋃ e : Section34CompactEdgeIndex K K, compactDualSplitDisk M K hKM e := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨e.1, e.2.1.1, e.2.2, e.2.1.2⟩, hxe⟩
    · intro hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨e.1, ⟨e.2.1, e.2.2.2⟩, e.2.2.1⟩, hxe⟩
  rw [hU] at hr hrb
  exact ⟨r, hr, hrb⟩

open Classical in
theorem isPLBall_compactDualCutCell_outerFace
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K) :
    IsPLBall 2 (compactDualCutCell M K hKM (.outerFace o)) := by
  obtain ⟨r, hr, -⟩ := exists_parametrization_compact_outerFace M K hM hK hKM hint o
  exact ⟨r, hr⟩

open Classical in
theorem compactDualCutBoundary_outerFace_eq_inter
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K) :
    compactDualCutBoundary M K hKM (.outerFace o) =
      compactDualCutCell M K hKM (.outerFace o) ∩
        (K.space ∪ ⋃ e : Section34CompactEdgeIndex K K, compactDualSplitDisk M K hKM e) := by
  obtain ⟨r, hr, hrb⟩ := exists_parametrization_compact_outerFace M K hM hK hKM hint o
  let R := restrict (secondDerived M) (compactDualCutCell M K hKM (.outerFace o))
  let _ : Finite R.faces := (restrict_faces_finite (secondDerived M) _).to_subtype
  have hR := restrict_compactDualCutCell_space M K hKM (.outerFace o)
  exact (hr.image_stdSimplexBoundary_eq_boundaryComplex R hR).symm.trans hrb

theorem compactDualCutCell_outerFace_inter_base_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K) :
    compactDualCutCell M K hKM (.outerFace o) ∩ K.space ⊆
      compactDualCutBoundary M K hKM (.outerFace o) := by
  rw [compactDualCutBoundary_outerFace_eq_inter M K hM hK hKM hint o]
  exact fun _ hx => ⟨hx.1, Or.inl hx.2⟩

open Classical in
private theorem exists_parametrization_compact_outerArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    ∃ r : (Fin 2 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (compactDualCutCell M K hKM (.outerArc q)) ∧
      r '' stdSimplexBoundary 1 = compactDualCutCell M K hKM (.outerArc q) ∩ K.space := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let D := splittingDisk M q.1.1 (hKM q.1.2.1)
  let _ : Finite D.faces := (splittingDisk_faces_finite M (hKM q.1.2.1)).to_subtype
  let S := (boundaryComplex 2 D).space
  have hDTransport : @boundaryComplex E3 _ _ dNative 2 D = boundaryComplex 2 D :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 2 D)
      (Subsingleton.elim _ _)
  have hOuter : compactDualCutCell M K hKM (.outerArc q) = closure (S \ K.space) := by
    change closure ((@boundaryComplex E3 _ _ dNative 2 D).space \ K.space) = _
    rw [hDTransport]
  rw [hOuter]
  have heB : q.1.1 ∈ (boundaryComplex 3 K).faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) q.1.2.1
      (centroid_mem_openSimplex_of_mem_faces K q.1.1 q.1.2.1)
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact q.2 (q.1.1.centroid_mem_convexHull (K.nonempty_of_mem_faces q.1.2.1))
  have heM : q.1.1 ∉ (boundaryComplex 3 M).faces :=
    hM.notMem_boundaryComplex_faces_of_forall_mem_interior (by simp) (hKM q.1.2.1)
      (fun v hv => hint (K.subset_space q.1.2.1 hv))
  obtain ⟨γ, δ, -, hδ, hδ0, hδ1, hmeet⟩ :=
    exists_parametrizations_boundary_splittingDisk_complement M K hM hK hKM heB q.1.2.2.1 heM
  obtain ⟨hr, hrb⟩ := hδ.image_stdSimplexBoundary_one_of_Icc
  refine ⟨_, hr, ?_⟩
  rw [hrb, hδ0, hδ1, ← hmeet]
  have hsub : closure (S \ K.space) ⊆ S :=
    closure_minimal sdiff_subset (isPolyhedron_space (boundaryComplex 2 D)).isClosed
  change (S ∩ K.space) ∩ closure (S \ K.space) = closure (S \ K.space) ∩ K.space
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩

open Classical in
theorem isPLBall_compactDualCutCell_outerArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    IsPLBall 1 (compactDualCutCell M K hKM (.outerArc q)) := by
  obtain ⟨r, hr, -⟩ := exists_parametrization_compact_outerArc M K hM hK hKM hint q
  exact ⟨r, hr⟩

open Classical in
theorem compactDualCutBoundary_outerArc_eq_inter
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.outerArc q) =
      compactDualCutCell M K hKM (.outerArc q) ∩ K.space := by
  obtain ⟨r, hr, hrb⟩ := exists_parametrization_compact_outerArc M K hM hK hKM hint q
  let R := restrict (secondDerived M) (compactDualCutCell M K hKM (.outerArc q))
  let _ : Finite R.faces := (restrict_faces_finite (secondDerived M) _).to_subtype
  have hR := restrict_compactDualCutCell_space M K hKM (.outerArc q)
  exact (hr.image_stdSimplexBoundary_eq_boundaryComplex R hR).symm.trans hrb

theorem compactDualCutCell_outerArc_inter_base_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutCell M K hKM (.outerArc q) ∩ K.space ⊆
      compactDualCutBoundary M K hKM (.outerArc q) := by
  exact (compactDualCutBoundary_outerArc_eq_inter M K hM hK hKM hint q).symm.subset

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterRecognition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTopInteriors.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactDualOuterFace_subset_vertexBall
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (o : Section34CompactOuterVertexIndex K K) :
    compactDualCutCell M K hKM (.outerFace o) ⊆ compactDualVertexBall M K o.1 := by
  have hclosed := isClosed_compactDualVertexBall M K o.1
  exact closure_minimal (sdiff_subset.trans hclosed.frontier_subset) hclosed

theorem compactDualOuterArc_subset_splitDisk
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutCell M K hKM (.outerArc q) ⊆ compactDualSplitDisk M K hKM q.1 := by
  exact closure_minimal (sdiff_subset.trans
    (space_mono_of_faces_subset (boundaryComplex_faces_subset 2 _)))
    (isClosed_compactDualSplitDisk M K hKM q.1)

theorem compactDualSplitDisk_inter_vertex_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (w : Section34CompactVertexIndex K K) (e : Section34CompactEdgeIndex K K) :
    compactDualVertexBall M K w ∩ compactDualSplitDisk M K hKM e ⊆
      compactDualCutBoundary M K hKM (.vertexBall w) := by
  classical
  let v := w.1.centroid ℝ id
  let L := restrict K (section34CompactGraphSkeleton K)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ s ∈ L.faces, s.card ≤ 2 :=
    fun _ hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs
  have hvM : {v} ∈ M.faces := hKM (centroid_mem_vertices_compactVertexIndex w)
  have heL : e.1 ∈ L.faces := ⟨e.2.1, e.2.2.2⟩
  rw [compactDualCutBoundary_vertexBall_eq_frontier M K hKM hM w]
  rintro x ⟨hxV, hxD⟩
  have hve : v ∈ e.1 := mem_of_graphDualCell_inter_splittingDisk_nonempty M L hvM
    (hKM e.2.1) ⟨x, hxV, hxD⟩
  have hc : 1 < e.1.card := by rw [e.2.2.1]; omega
  obtain ⟨u, hue, huv⟩ := Finset.exists_mem_ne hc v
  have huK : {u} ∈ K.faces := K.down_closed e.2.1
    (Finset.singleton_subset_iff.mpr hue) (Finset.singleton_nonempty u)
  have huL : {u} ∈ L.faces :=
    ⟨huK, convexHull_subset_section34CompactGraphSkeleton huK (by simp)⟩
  have hEq := graphDualCell_space_inter_of_mem M L hLM hcard heL hve hue huv.symm
  have hI : IsPLBall 2 ((graphDualCell M L v).space ∩ (graphDualCell M L u).space) := by
    rw [hEq]
    exact hM.isPLBall_splittingDisk M (hLM heL) (k := 1) e.2.2.1 (by decide)
  have hbd := (hM.isPLBall_graphDualCell M L hLM hcard huL).inter_subset_frontier_of_isPLBall
    hI (by decide)
  have hxI : x ∈ (graphDualCell M L v).space ∩ (graphDualCell M L u).space := by
    rw [hEq]
    exact hxD
  exact hbd hxI

theorem compactDualVertexBall_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (w : Section34CompactVertexIndex K K) (l : Section34CompactLabelOf K K)
    (hne : .vertexBall w ≠ l) :
    compactDualVertexBall M K w ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.vertexBall w) := by
  classical
  cases l with
  | vertexBall v =>
    exact compactDualVertexBall_inter_subset_boundary M K hKM hM w v
      (fun h => hne (congrArg Section34BoundedLabel.vertexBall h))
  | tetraBall t => exact compactDualVertexBall_inter_residual_subset_boundary M K hKM hM w t.1
  | splitDisk e => exact compactDualSplitDisk_inter_vertex_subset_boundary M K hKM hM w e
  | faceDisk s => exact compactDualVertexBall_inter_residual_subset_boundary M K hKM hM w s.1
  | patch p =>
    intro x hx
    exact compactDualVertexBall_inter_residual_subset_boundary M K hKM hM w p.1.1.1
      ⟨hx.1, hx.2.1⟩
  | faceArc a =>
    intro x hx
    exact compactDualVertexBall_inter_residual_subset_boundary M K hKM hM w a.1.1.1
      ⟨hx.1, hx.2.2⟩
  | edgeArc i =>
    intro x hx
    exact compactDualVertexBall_inter_residual_subset_boundary M K hKM hM w i.1.1.1
      ⟨hx.1, hx.2.1⟩
  | markedPoint p =>
    intro x hx
    exact compactDualVertexBall_inter_residual_subset_boundary M K hKM hM w p.1.1.1
      ⟨hx.1, hx.2.2⟩
  | outerFace o =>
    intro x hx
    by_cases hwo : w = o.1
    · subst w
      rw [compactDualCutBoundary_vertexBall_eq_frontier M K hKM hM o.1]
      exact closure_minimal sdiff_subset isClosed_frontier hx.2
    · exact compactDualVertexBall_inter_subset_boundary M K hKM hM w o.1 hwo
        ⟨hx.1, compactDualOuterFace_subset_vertexBall M K hKM o hx.2⟩
  | outerArc q =>
    intro x hx
    exact compactDualSplitDisk_inter_vertex_subset_boundary M K hKM hM w q.1
      ⟨hx.1, compactDualOuterArc_subset_splitDisk M K hKM q hx.2⟩

theorem compactDualTetraBall_inter_faceDisk_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (t : Section34CompactSimplexIndex K 4)
    (s : Section34CompactSimplexIndex K 3) :
    compactDualResidualCell M K t.1 ∩ compactDualResidualCell M K s.1 ⊆
      compactDualCutBoundary M K hKM (.tetraBall t) := by
  classical
  rw [(isPLCellOn_compactDualTetraBall M K hKM t).boundary_eq_frontier]
  have hsub (u : Finset E3) :
      compactDualResidualCell M K u ⊆ convexHull ℝ (u : Set E3) :=
    closure_minimal sdiff_subset (u.finite_toSet.isCompact_convexHull ℝ).isClosed
  rintro x ⟨hxt, hxs⟩
  refine ⟨subset_closure hxt, fun hxint => ?_⟩
  have hxopen : x ∈ openSimplex t.1 := by
    rw [← interior_convexHull_eq_openSimplex (K.indep t.2.1)
      (by rw [t.2.2, finrank_euclideanSpace_fin])]
    exact interior_mono (hsub t.1) hxint
  have hts := face_subset_of_mem_openSimplex_of_mem_convexHull K t.2.1 s.2.1 hxopen
    (hsub s.1 hxs)
  have hcard := Finset.card_le_card hts
  rw [t.2.2, s.2.2] at hcard
  omega

theorem compactDualTetraBall_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : Section34CompactSimplexIndex K 4) (l : Section34CompactLabelOf K K)
    (hne : .tetraBall t ≠ l) :
    compactDualResidualCell M K t.1 ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.tetraBall t) := by
  have hN := compactDualResidualCell_inter_neighborhood_subset_boundary M K hKM hM t
  cases l with
  | vertexBall w =>
    exact (inter_subset_inter_right _ (compactDualVertexBall_subset_neighborhood M K w)).trans hN
  | tetraBall u =>
    exact compactDualResidualCell_inter_subset_boundary M K hKM t u
      (fun h => hne (congrArg Section34BoundedLabel.tetraBall h))
  | splitDisk e =>
    exact (inter_subset_inter_right _
      (compactDualSplitDisk_subset_neighborhood M K hKM e)).trans hN
  | faceDisk s => exact compactDualTetraBall_inter_faceDisk_subset_boundary M K hKM t s
  | patch p =>
    intro x hx
    exact hN ⟨hx.1, compactDualVertexBall_subset_neighborhood M K p.1.2 hx.2.2⟩
  | faceArc a =>
    intro x hx
    exact compactDualTetraBall_inter_faceDisk_subset_boundary M K hKM t a.1.1
      ⟨hx.1, hx.2.2⟩
  | edgeArc i =>
    intro x hx
    exact hN ⟨hx.1, compactDualSplitDisk_subset_neighborhood M K hKM i.1.2 hx.2.2⟩
  | markedPoint p =>
    intro x hx
    exact hN ⟨hx.1, compactDualSplitDisk_subset_neighborhood M K hKM p.1.2 hx.2.1⟩
  | outerFace o =>
    intro x hx
    exact hN ⟨hx.1, compactDualVertexBall_subset_neighborhood M K o.1
      (compactDualOuterFace_subset_vertexBall M K hKM o hx.2)⟩
  | outerArc q =>
    intro x hx
    exact hN ⟨hx.1, compactDualSplitDisk_subset_neighborhood M K hKM q.1
      (compactDualOuterArc_subset_splitDisk M K hKM q hx.2)⟩

theorem compactDualCutCell_inter_subset_boundary_of_left_dim_eq_three
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (l m : Section34CompactLabelOf K K) (hl : section34BoundedDim l = 3) (hlm : l ≠ m) :
    compactDualCutCell M K hKM l ∩ compactDualCutCell M K hKM m ⊆
      compactDualCutBoundary M K hKM l := by
  rcases section34BoundedDim_eq_three hl with ⟨w, rfl⟩ | ⟨t, rfl⟩
  · exact compactDualVertexBall_inter_cell_subset_boundary M K hKM hM w m hlm
  · exact compactDualTetraBall_inter_cell_subset_boundary M K hKM hM t m hlm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTopInteriors.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualOuterSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualVertexBall_inter_subset_splitDisks
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w v : Section34CompactVertexIndex K K) (hwv : w ≠ v) :
    compactDualVertexBall M K w ∩ compactDualVertexBall M K v ⊆
      ⋃ e : Section34CompactEdgeIndex K K, compactDualSplitDisk M K hKM e := by
  let : DecidableEq E3 := Classical.decEq E3
  let L := restrict K (section34CompactGraphSkeleton K)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ s ∈ L.faces, s.card ≤ 2 :=
    fun _ hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs
  have hvertex (p : Section34CompactVertexIndex K K) : {p.1.centroid ℝ id} ∈ L.faces := by
    rw [singleton_centroid_eq_compactVertexIndex p]
    exact ⟨p.2.1, p.2.2.2⟩
  have hne : w.1.centroid ℝ id ≠ v.1.centroid ℝ id := by
    intro h
    apply hwv
    apply Subtype.ext
    rw [← singleton_centroid_eq_compactVertexIndex w,
      ← singleton_centroid_eq_compactVertexIndex v, h]
  intro x hx
  by_cases he : {w.1.centroid ℝ id, v.1.centroid ℝ id} ∈ L.faces
  · let e : Section34CompactEdgeIndex K K :=
      ⟨{w.1.centroid ℝ id, v.1.centroid ℝ id}, he.1, Finset.card_pair hne, he.2⟩
    refine mem_iUnion.mpr ⟨e, ?_⟩
    change x ∈ (splittingDisk M {w.1.centroid ℝ id, v.1.centroid ℝ id} (hLM he)).space
    rw [← graphDualCell_space_inter M L hLM hcard hne he]
    exact hx
  · have hzero := graphDualCell_space_inter_eq_empty M L hLM hcard
      (hvertex w) (hvertex v) hne he
    exact ((eq_empty_iff_forall_notMem.mp hzero) x hx).elim

open Classical in
theorem disjoint_compactDualSplitDisk (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) (e f : Section34CompactEdgeIndex K K) (hef : e ≠ f) :
    Disjoint (compactDualSplitDisk M K hKM e) (compactDualSplitDisk M K hKM f) :=
  disjoint_splittingDisk_space M (hKM e.2.1) (hKM f.2.1)
    (fun h => hef (Subtype.ext h)) (by rw [e.2.2.1, f.2.2.1])

open Classical in
theorem compactDualOuterArc_subset_splitBoundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutCell M K hKM (.outerArc q) ⊆
      compactDualCutBoundary M K hKM (.splitDisk q.1) := by
  let D := splittingDisk M q.1.1 (hKM q.1.2.1)
  let _ : Finite D.faces := (splittingDisk_faces_finite M (hKM q.1.2.1)).to_subtype
  let _ : Finite (boundaryComplex 2 D).faces := (boundaryComplex_faces_finite 2 D).to_subtype
  rw [compactDualCutBoundary_splitDisk M K hKM q.1]
  exact closure_minimal sdiff_subset (isPolyhedron_space (boundaryComplex 2 D)).isClosed

open Classical in
theorem compactDualOuterFace_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K)
    (l : Section34CompactLabelOf K K) (hl : section34BoundedDim l ≤ 2)
    (hne : .outerFace o ≠ l) :
    compactDualCutCell M K hKM (.outerFace o) ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.outerFace o) := by
  rw [compactDualCutBoundary_outerFace_eq_inter M K hM hK hKM hint o]
  intro x hx
  refine ⟨hx.1, ?_⟩
  cases l with
  | vertexBall w => simp [section34BoundedDim] at hl
  | tetraBall t => simp [section34BoundedDim] at hl
  | splitDisk e => exact Or.inr (mem_iUnion.mpr ⟨e, hx.2⟩)
  | faceDisk s => exact Or.inl (compactDualResidualCell_subset_space M K s.2.1 hx.2)
  | patch p => exact Or.inl (compactDualResidualCell_subset_space M K p.1.1.2.1 hx.2.1)
  | faceArc a => exact Or.inl (compactDualResidualCell_subset_space M K a.1.1.2.1 hx.2.2)
  | edgeArc i => exact Or.inl (compactDualResidualCell_subset_space M K i.1.1.2.1 hx.2.1)
  | markedPoint p => exact Or.inl (compactDualResidualCell_subset_space M K p.1.1.2.1 hx.2.2)
  | outerFace p =>
    have hop : o.1 ≠ p.1 := fun h => hne
      (congrArg Section34BoundedLabel.outerFace (Subtype.ext h))
    exact Or.inr (compactDualVertexBall_inter_subset_splitDisks M K hKM o.1 p.1 hop
      ⟨compactDualOuterFace_subset_vertexBall M K hKM o hx.1,
        compactDualOuterFace_subset_vertexBall M K hKM p hx.2⟩)
  | outerArc q =>
    exact Or.inr (mem_iUnion.mpr ⟨q.1, compactDualOuterArc_subset_splitDisk M K hKM q hx.2⟩)

open Classical in
theorem compactDualOuterArc_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K)
    (l : Section34CompactLabelOf K K) (hl : section34BoundedDim l ≤ 2)
    (hne : .outerArc q ≠ l) :
    compactDualCutCell M K hKM (.outerArc q) ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.outerArc q) ∪ compactDualCutBoundary M K hKM l := by
  have hbase := compactDualCutCell_outerArc_inter_base_subset_boundary M K hM hK hKM hint q
  intro x hx
  cases l with
  | vertexBall w => simp [section34BoundedDim] at hl
  | tetraBall t => simp [section34BoundedDim] at hl
  | splitDisk e =>
    by_cases hqe : q.1 = e
    · subst e
      exact Or.inr (compactDualOuterArc_subset_splitBoundary M K hKM q hx.1)
    · exact (Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM q.1 e hqe)
        (compactDualOuterArc_subset_splitDisk M K hKM q hx.1) hx.2).elim
  | faceDisk s =>
    exact Or.inl (hbase ⟨hx.1, compactDualResidualCell_subset_space M K s.2.1 hx.2⟩)
  | patch p =>
    exact Or.inl (hbase ⟨hx.1, compactDualResidualCell_subset_space M K p.1.1.2.1 hx.2.1⟩)
  | faceArc a =>
    exact Or.inl (hbase ⟨hx.1, compactDualResidualCell_subset_space M K a.1.1.2.1 hx.2.2⟩)
  | edgeArc i =>
    exact Or.inl (hbase ⟨hx.1, compactDualResidualCell_subset_space M K i.1.1.2.1 hx.2.1⟩)
  | markedPoint p =>
    exact Or.inl (hbase ⟨hx.1, compactDualResidualCell_subset_space M K p.1.1.2.1 hx.2.2⟩)
  | outerFace o =>
    exact Or.inr (compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
      (.outerArc q) (by simp [section34BoundedDim]) (by simp) ⟨hx.2, hx.1⟩)
  | outerArc r =>
    have hqr : q.1 ≠ r.1 := fun h => hne
      (congrArg Section34BoundedLabel.outerArc (Subtype.ext h))
    exact (Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM q.1 r.1 hqr)
      (compactDualOuterArc_subset_splitDisk M K hKM q hx.1)
      (compactDualOuterArc_subset_splitDisk M K hKM r hx.2)).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualOuterSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSplitSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_splitDisk_eq_inter_frontier
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : Section34CompactEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.splitDisk e) =
      compactDualSplitDisk M K hKM e ∩ frontier (compactDualNeighborhood M K) := by
  let L := restrict K (section34CompactGraphSkeleton K)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have heL : e.1 ∈ L.faces := ⟨e.2.1, e.2.2.2⟩
  have hLi : ∀ v ∈ L.vertices, v ∈ interior M.space := by
    intro v hv
    exact hint (K.convexHull_subset_space hv.1 (subset_convexHull ℝ _
      (Finset.mem_singleton_self v)))
  obtain ⟨r, hr, hrim⟩ :=
    hM.exists_isPLHomeomorphOn_splittingDisk_inter_frontier (n := 2) (k := 1)
      (show Module.finrank ℝ E3 = 2 + 1 from finrank_euclideanSpace_fin)
      hLM hLi heL e.2.2.1 (by decide) (fun s hs => by
        rw [e.2.2.1]
        exact card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs)
  have hlocal : IsPLCellOn 2 (compactDualSplitDisk M K hKM e)
      (r '' stdSimplexBoundary 2) := isPLCellOn_id_of_isPLBall hr
  have hbd := (isPLCellOn_compactDualSplitDisk M K hKM hM e).boundary_eq hlocal
  have hverts : L.vertices = K.vertices :=
    vertices_eq_setOf_restrict_section34CompactGraphSkeleton.symm
  rw [hbd]
  rw [hverts] at hrim
  exact hrim.symm

open Classical in
theorem compactDualSplitDisk_inter_residual_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : Section34CompactEdgeIndex K K) (s : Finset E3) :
    compactDualSplitDisk M K hKM e ∩ compactDualResidualCell M K s ⊆
      compactDualCutBoundary M K hKM (.splitDisk e) := by
  have havoid : compactDualResidualCell M K s ⊆
      (interior (compactDualNeighborhood M K))ᶜ := by
    apply closure_minimal
    · exact fun _ hx hxi => hx.2 (interior_subset hxi)
    · exact isOpen_interior.isClosed_compl
  rw [compactDualCutBoundary_splitDisk_eq_inter_frontier M K hM hKM hint e]
  rintro x ⟨hxD, hxR⟩
  exact ⟨hxD, subset_closure (compactDualSplitDisk_subset_neighborhood M K hKM e hxD),
    havoid hxR⟩

open Classical in
theorem compactDualSplitDisk_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : Section34CompactEdgeIndex K K)
    (l : Section34CompactLabelOf K K) (hl : section34BoundedDim l ≤ 2)
    (hne : .splitDisk e ≠ l) :
    compactDualSplitDisk M K hKM e ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.splitDisk e) ∪ compactDualCutBoundary M K hKM l := by
  intro x hx
  cases l with
  | vertexBall w => simp [section34BoundedDim] at hl
  | tetraBall t => simp [section34BoundedDim] at hl
  | splitDisk f =>
    exact (Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM e f
      (fun h => hne (congrArg Section34BoundedLabel.splitDisk h))) hx.1 hx.2).elim
  | faceDisk s =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e s.1 hx)
  | patch p =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      p.1.1.1 ⟨hx.1, hx.2.1⟩)
  | faceArc a =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      a.1.1.1 ⟨hx.1, hx.2.2⟩)
  | edgeArc i =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      i.1.1.1 ⟨hx.1, hx.2.1⟩)
  | markedPoint p =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      p.1.1.1 ⟨hx.1, hx.2.2⟩)
  | outerFace o =>
    exact Or.inr (compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
      (.splitDisk e) (by simp [section34BoundedDim]) (by simp) ⟨hx.2, hx.1⟩)
  | outerArc q =>
    by_cases heq : e = q.1
    · subst e
      exact Or.inl (compactDualOuterArc_subset_splitBoundary M K hKM q hx.2)
    · exact (Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM e q.1 heq) hx.1
        (compactDualOuterArc_subset_splitDisk M K hKM q hx.2)).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSplitSeparation.lean ======
