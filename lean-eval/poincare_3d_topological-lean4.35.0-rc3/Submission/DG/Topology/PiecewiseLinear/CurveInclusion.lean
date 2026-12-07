-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ManifoldSubspace.lean, DifferentialGeometry/Topology/PiecewiseLinear/FiniteGraphCircles.lean, DifferentialGeometry/Topology/PiecewiseLinear/CurveInclusion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Projection
import Submission.DG.Topology.InvarianceOfDomainManifold
import Submission.DG.Topology.PiecewiseLinear.VertexChart
import Mathlib.Data.ENat.BigOperators
import Submission.DG.Topology.PiecewiseLinear.HeightIndex
import Submission.DG.Topology.PiecewiseLinear.PolygonalSchoenflies
import Submission.DG.Topology.PiecewiseLinear.SphereInclusion
import Submission.DG.Topology.SimplicialComplex.EdgeGraph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ManifoldSubspace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eventually_mem_space_iff_sub_mem_submodule
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {n : ℕ}
    (hK : IsCombinatorialManifold (n + 1) K) (P : Submodule ℝ E)
    (hdim : Module.finrank ℝ P = n + 1) {x : E} (hx : x ∈ K.space)
    (hsub : ∀ᶠ y in 𝓝 x, y ∈ K.space → y - x ∈ P) :
    ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y - x ∈ P := by
  classical
  let _ := combinatorialChartedSpace K hK
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  let π : E →L[ℝ] P := (P.projectionOnto Q hPQ).toContinuousLinearMap
  let e : P ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using hdim)
  let f : E → EuclideanSpace ℝ (Fin (n + 1)) := fun y => e (π (y - x))
  have hf : Continuous f := e.continuous.comp (π.continuous.comp (continuous_id.sub
      continuous_const))
  have hinj : ∀ {y z : E}, y - x ∈ P → z - x ∈ P → f y = f z → y = z := by
    intro y z hy hz hyz
    have hp := e.injective hyz
    change P.projectionOnto Q hPQ (y - x) = P.projectionOnto Q hPQ (z - x) at hp
    rw [P.projectionOnto_apply_of_mem_left hPQ hy, P.projectionOnto_apply_of_mem_left hPQ hz] at hp
    have heq := congrArg (fun p : P => (p : E) + x) hp
    simpa only [sub_add_cancel] using heq
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hsub
  let V : Set K.space := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hcont : Continuous (fun y : K.space => f y) := hf.comp continuous_subtype_val
  have hfinj : InjOn (fun y : K.space => f y) V := by
    intro y hy z hz hyz
    exact Subtype.ext (hinj (hUsub hy y.property) (hUsub hz z.property) hyz)
  have hopen : IsOpen ((fun y : K.space => f y) '' V) :=
    DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E := EuclideanSpace ℝ (Fin (n + 1))) hV hcont.continuousOn hfinj
  have hpoint : f x ∈ (fun y : K.space => f y) '' V := ⟨⟨x, hx⟩, hxU, rfl⟩
  have hlocal := hf.continuousAt.eventually (hopen.mem_nhds hpoint)
  filter_upwards [hsub, hlocal] with y hy hyimage
  refine ⟨hy, fun hyP => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hyimage
  have hzy' : (z : E) = y := hinj (hUsub hz z.property) hyP hzy
  exact hzy' ▸ z.property

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ManifoldSubspace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FiniteGraphCircles.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem convexHull_subset_of_isPLSphere_one_of_mem_openSimplex
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hcard : ∀ s ∈ G.faces, s.card ≤ 2) {J : Set E} (hJ : IsPLSphere 1 J)
    (hJG : J ⊆ G.space) {s : Finset E} (hs : s ∈ G.faces) (hsCard : s.card = 2)
    {x : E} (hxs : x ∈ openSimplex s) (hxJ : x ∈ J) : convexHull ℝ (s : Set E) ⊆ J := by
  classical
  obtain ⟨H, hHfin, hHspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite H.faces := hHfin.to_subtype
  have hH : IsCombinatorialManifold 1 H :=
    (hHspace.symm ▸ hJ).isCombinatorialManifold
  have hdim : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = 1 := by
    have h := (G.indep hs).finrank_vectorSpan (show Fintype.card s = 1 + 1 by
      simpa only [Fintype.card_coe] using hsCard)
    have hrange : Set.range ((↑) : s → E) = (s : Set E) := by ext y; simp
    rwa [hrange] at h
  have hlocal : ∀ y ∈ openSimplex s, y ∈ J → J ∈ 𝓝[openSimplex s] y := by
    intro y hys hyJ
    have hGlocal := eventually_mem_space_iff_sub_mem_vectorSpan G hs
      (fun t ht _ => (hcard t ht).trans_eq hsCard.symm) hys
    have hsub : ∀ᶠ z in 𝓝 y, z ∈ H.space → z - y ∈ vectorSpan ℝ (s : Set E) := by
      filter_upwards [hGlocal] with z hz hzH
      exact hz.mp (hJG (hHspace ▸ hzH))
    have hHlocal := eventually_mem_space_iff_sub_mem_submodule H hH
      (vectorSpan ℝ (s : Set E)) hdim (hHspace.symm ▸ hyJ) hsub
    have hgerm : ∀ᶠ z in 𝓝 y, z ∈ G.space → z ∈ J := by
      filter_upwards [hGlocal, hHlocal] with z hzG hzH hz
      exact hHspace ▸ hzH.mpr (hzG.mp hz)
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨{z | z ∈ G.space → z ∈ J}, hgerm, ?_⟩
    rintro z ⟨hz, hzs⟩
    exact hz (G.convexHull_subset_space hs (openSimplex_subset_convexHull s hzs))
  let _ : PreconnectedSpace (openSimplex s) :=
    Subtype.preconnectedSpace (convex_openSimplex s).isPreconnected
  have hclosed : IsClosed ((↑) ⁻¹' J : Set (openSimplex s)) :=
    hJ.isPolyhedron.isClosed.preimage continuous_subtype_val
  have hopen : IsOpen ((↑) ⁻¹' J : Set (openSimplex s)) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hn := hlocal y y.property hy
    rwa [nhdsWithin_eq_map_subtype_coe] at hn
  have hfull : ((↑) ⁻¹' J : Set (openSimplex s)) = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨x, hxs⟩, hxJ⟩
  have hsub : openSimplex s ⊆ J := fun y hy =>
    (show (⟨y, hy⟩ : openSimplex s) ∈ ((↑) ⁻¹' J : Set (openSimplex s)) by rw [hfull]; trivial)
  exact (convexHull_subset_closure_openSimplex (G.nonempty_of_mem_faces hs)).trans
    (closure_minimal hsub hJ.isPolyhedron.isClosed)

theorem restrict_space_eq_of_isPLSphere_one (G : Geometry.SimplicialComplex ℝ E)
    [Finite G.faces] (hcard : ∀ s ∈ G.faces, s.card ≤ 2) {J : Set E}
    (hJ : IsPLSphere 1 J) (hJG : J ⊆ G.space) : (restrict G J).space = J := by
  classical
  refine Subset.antisymm (restrict_space_subset G J) ?_
  intro x hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex G (hJG hx)
  have hsub : convexHull ℝ (s : Set E) ⊆ J := by
    by_cases hsc : s.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsc
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
          openSimplex_subset_convexHull _ hxs
      simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, ← hxv] using hx
    · have hsCard : s.card = 2 := by
        have := Finset.card_pos.mpr (G.nonempty_of_mem_faces hs)
        have := hcard s hs
        omega
      exact convexHull_subset_of_isPLSphere_one_of_mem_openSimplex G hcard hJ hJG hs hsCard hxs hx
  exact (restrict G J).convexHull_subset_space ⟨hs, hsub⟩ (openSimplex_subset_convexHull s hxs)

theorem finite_isPLSphere_one_subsets (G : Geometry.SimplicialComplex ℝ E)
    [Finite G.faces] (hcard : ∀ s ∈ G.faces, s.card ≤ 2) :
    {J | IsPLSphere 1 J ∧ J ⊆ G.space}.Finite := by
  classical
  let F := (Set.toFinite G.faces).toFinset
  let carrier : Finset (Finset E) → Set E := fun A => ⋃ s ∈ A, convexHull ℝ (s : Set E)
  apply (F.powerset.finite_toSet.image carrier).subset
  rintro J ⟨hJ, hJG⟩
  let A := F.filter (fun s : Finset E => convexHull ℝ (s : Set E) ⊆ J)
  refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  rw [← restrict_space_eq_of_isPLSphere_one G hcard hJ hJG]
  ext x
  rw [(restrict G J).mem_space_iff]
  simp only [carrier, mem_iUnion, exists_prop, A, F, Finset.mem_filter,
    Set.Finite.mem_toFinset, mem_restrict_faces_iff]

theorem finite_levelPolygons (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hcardK : ∀ s ∈ K.faces, s.card ≤ 3) {n : ℕ} (hdimE : Module.finrank ℝ E = n + 1)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) (r : ℝ) :
    (levelPolygons K.space ℓ r).Finite := by
  obtain ⟨G, hGfin, hGspace, hcard, _⟩ :=
    exists_triangulation_fiber_of_injOn_vertices K hcardK hdimE ℓ hℓ hinj r
  let _ : Finite G.faces := hGfin.to_subtype
  simpa only [levelPolygons, hGspace] using finite_isPLSphere_one_subsets G hcard

theorem heightIndex_lt_top (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) :
    heightIndex K.space ℓ < ⊤ := by
  let _ := (finite_heightSingularPoints K hK.isCombinatorialManifoldWithBoundary
    hdimE ℓ hℓ hinj).fintype
  rw [heightIndex, tsum_fintype]
  apply ENat.sum_lt_top.mpr
  intro p _
  exact lt_of_le_of_lt tsub_le_self (finite_levelPolygons K (fun s hs => hK.card_le K hs)
    hdimE ℓ hℓ hinj (ℓ p)).encard_lt_top

theorem natCast_toNat_heightIndex (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) :
    ((heightIndex K.space ℓ).toNat : ℕ∞) = heightIndex K.space ℓ :=
  ENat.natCast_toNat (heightIndex_lt_top K hK hdimE ℓ hℓ hinj).ne

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FiniteGraphCircles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CurveInclusion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem neighbors_eq_of_le_of_neighborSet_ncard_eq_two
    (H G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (hHG : H ≤ G)
    (hH : IsCombinatorialManifold 1 H) {v : E} (hv : v ∈ H.vertices)
    (hdegree : {w | w ≠ v ∧ {v, w} ∈ G.faces}.ncard = 2) :
    {w | w ≠ v ∧ {v, w} ∈ H.faces} = {w | w ≠ v ∧ {v, w} ∈ G.faces} := by
  let _ : Finite H.faces := ((Set.toFinite G.faces).subset hHG).to_subtype
  obtain ⟨a, b, hab, hpair⟩ := (isCombinatorialManifold_one_iff H).mp hH |>.2 v hv
  refine Set.eq_of_subset_of_ncard_le (fun w hw => ⟨hw.1, hHG hw.2⟩) ?_ ?_
  · rw [hpair, Set.ncard_pair hab, hdegree]
  · exact ((SimplicialComplex.finite_vertices G).subset (fun w hw =>
      G.down_closed hw.2 (by simp) (Finset.singleton_nonempty w)))

open Classical in
theorem face_mem_of_vertex_mem_of_le_of_neighborSet_ncard_eq_two
    (H G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (hHG : H ≤ G)
    (hH : IsCombinatorialManifold 1 H) (hcard : ∀ s ∈ G.faces, s.card ≤ 2)
    {s : Finset E} (hs : s ∈ G.faces) {v : E} (hvs : v ∈ s) (hv : v ∈ H.vertices)
    (hdegree : {w | w ≠ v ∧ {v, w} ∈ G.faces}.ncard = 2) : s ∈ H.faces := by
  by_cases hcard₁ : s.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard₁
    exact Finset.mem_singleton.mp hvs ▸ hv
  · have hcard₂ : s.card = 2 := by
      have := Finset.card_pos.mpr (G.nonempty_of_mem_faces hs)
      have := hcard s hs
      omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard₂
    have hn := neighbors_eq_of_le_of_neighborSet_ncard_eq_two H G hHG hH hv hdegree
    rcases Finset.mem_insert.mp hvs with rfl | hvb
    · have hb : b ∈ {w | w ≠ v ∧ {v, w} ∈ H.faces} := hn.symm ▸ And.intro hab.symm hs
      exact hb.2
    · have hvb' : v = b := Finset.mem_singleton.mp hvb
      subst v
      have ha : a ∈ {w | w ≠ b ∧ {b, w} ∈ H.faces} := by
        rw [hn]
        exact ⟨hab, by simpa only [Finset.pair_comm] using hs⟩
      simpa only [Finset.pair_comm] using ha.2

open Classical in
theorem neighbors_eq_of_le_isCombinatorialManifold_one
    (H K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hHK : H ≤ K)
    (hH : IsCombinatorialManifold 1 H) (hK : IsCombinatorialManifold 1 K)
    {v : E} (hv : v ∈ H.vertices) :
    {w | w ≠ v ∧ {v, w} ∈ H.faces} = {w | w ≠ v ∧ {v, w} ∈ K.faces} := by
  obtain ⟨a, b, hab, hpair⟩ := (isCombinatorialManifold_one_iff K).mp hK |>.2 v (hHK hv)
  apply neighbors_eq_of_le_of_neighborSet_ncard_eq_two H K hHK hH hv
  rw [hpair, Set.ncard_pair hab]

open Classical in
theorem face_mem_of_vertex_mem_of_le_isCombinatorialManifold_one
    (H K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hHK : H ≤ K)
    (hH : IsCombinatorialManifold 1 H) (hK : IsCombinatorialManifold 1 K)
    {s : Finset E} (hs : s ∈ K.faces) {v : E} (hvs : v ∈ s) (hv : v ∈ H.vertices) :
    s ∈ H.faces := by
  obtain ⟨a, b, hab, hpair⟩ := (isCombinatorialManifold_one_iff K).mp hK |>.2 v (hHK hv)
  apply face_mem_of_vertex_mem_of_le_of_neighborSet_ncard_eq_two H K hHK hH
    (fun t ht => hK.card_le K ht) hs hvs hv
  rw [hpair, Set.ncard_pair hab]

open Classical in
theorem face_mem_of_inter_space_nonempty_of_le_isCombinatorialManifold_one
    (H K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hHK : H ≤ K)
    (hH : IsCombinatorialManifold 1 H) (hK : IsCombinatorialManifold 1 K)
    {s : Finset E} (hs : s ∈ K.faces)
    (hinter : (convexHull ℝ (s : Set E) ∩ H.space).Nonempty) : s ∈ H.faces := by
  obtain ⟨x, hxs, hxH⟩ := hinter
  obtain ⟨t, ht, hxt⟩ := H.mem_space_iff.mp hxH
  obtain ⟨v, hvs, hvt⟩ := convexHull_nonempty_iff.mp
    ⟨x, K.inter_subset_convexHull hs (hHK ht) ⟨hxs, hxt⟩⟩
  exact face_mem_of_vertex_mem_of_le_isCombinatorialManifold_one H K hHK hH hK hs hvs
    (H.down_closed ht (Finset.singleton_subset_iff.mpr hvt) (Finset.singleton_nonempty v))

theorem isClopen_preimage_space_of_le_isCombinatorialManifold_one
    (H K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hHK : H ≤ K)
    (hH : IsCombinatorialManifold 1 H) (hK : IsCombinatorialManifold 1 K) :
    IsClopen ((↑) ⁻¹' H.space : Set K.space) := by
  classical
  let _ : Finite H.faces := ((Set.toFinite K.faces).subset hHK).to_subtype
  have hdiff : K.space \ H.space = ⋃ s ∈ K.faces \ H.faces, convexHull ℝ (s : Set E) := by
    ext x
    constructor
    · rintro ⟨hxK, hxH⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
      exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨⟨hs, fun h => hxH (H.convexHull_subset_space h hxs)⟩,
          hxs⟩⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      refine ⟨K.convexHull_subset_space hs.1 hxs, fun hxH => ?_⟩
      exact hs.2 (face_mem_of_inter_space_nonempty_of_le_isCombinatorialManifold_one
        H K hHK hH hK hs.1 ⟨x, hxs, hxH⟩)
  have hclosed : IsClosed (K.space \ H.space) := by
    rw [hdiff]
    have hfaces : (K.faces \ H.faces).Finite := (Set.toFinite K.faces).subset sdiff_subset
    exact hfaces.isClosed_biUnion
      (fun s _ => (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
  refine ⟨(isPolyhedron_space H).isClosed.preimage continuous_subtype_val, ?_⟩
  apply isClosed_compl_iff.mp
  convert hclosed.preimage continuous_subtype_val using 1
  ext x
  simp only [mem_compl_iff, mem_preimage, mem_sdiff, x.property, true_and]

theorem space_eq_of_le_isCombinatorialManifold_one
    (H K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hHK : H ≤ K)
    (hH : IsCombinatorialManifold 1 H) (hK : IsCombinatorialManifold 1 K)
    (hconnected : IsPreconnected K.space) (hne : H.space.Nonempty) : H.space = K.space := by
  let _ : PreconnectedSpace K.space := Subtype.preconnectedSpace hconnected
  have hsub : H.space ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := H.mem_space_iff.mp hx
    exact K.convexHull_subset_space (hHK hs) hxs
  have hnonempty : (((↑) ⁻¹' H.space : Set K.space)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hsub hx⟩, hx⟩
  have hfull := (isClopen_preimage_space_of_le_isCombinatorialManifold_one H K hHK hH hK).eq_univ
      hnonempty
  apply Subset.antisymm hsub
  intro x hx
  exact (show (⟨x, hx⟩ : K.space) ∈ ((↑) ⁻¹' H.space : Set K.space) by rw [hfull]; trivial)

omit [FiniteDimensional ℝ E] in
theorem IsPLSphere.isConnected_one {S : Set E} (hS : IsPLSphere 1 S) : IsConnected S :=
  hS.isConnected

theorem eq_of_subset_of_isPLSphere_one {S T : Set E}
    (hS : IsPLSphere 1 S) (hT : IsPLSphere 1 T) (hST : S ⊆ T) : S = T :=
  eq_of_subset_of_isPLSphere hS hT hST

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CurveInclusion.lean ======
