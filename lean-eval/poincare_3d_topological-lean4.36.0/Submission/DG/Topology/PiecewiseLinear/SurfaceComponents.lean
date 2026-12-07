-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ConeComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConeComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/StarComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceComponents.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.PiecewiseLinear.SimplexAvoiding
import Submission.DG.Topology.PiecewiseLinear.SphereDisk
import Submission.DG.Topology.PiecewiseLinear.BallInterior
import Submission.DG.Topology.PiecewiseLinear.ConeIntersection
import Submission.DG.Topology.Connected.ClosedCover
import Submission.DG.Topology.PiecewiseLinear.ConeBase
import Submission.DG.Topology.PiecewiseLinear.SubcomplexComplementLink
import Submission.DG.Topology.PiecewiseLinear.StarIntersection
import Submission.DG.Topology.PiecewiseLinear.LinkSubdivision
import Submission.DG.Topology.PiecewiseLinear.ClosedStarNeighborhood
import Submission.DG.Topology.PiecewiseLinear.BoundaryInvariance
import Submission.DG.Topology.PiecewiseLinear.PolyhedronLocalConnectedness
import Submission.DG.Topology.Connected.LocalSeparation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeComplement.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem image_radial_prod_Icc_eq_coneComplex_space
    {K : Geometry.SimplicialComplex ℝ E} {p : E} (hp : IsConeBase p K) (hK : K.space.Nonempty) :
    (fun z : E × ℝ => p + z.2 • (z.1 - p)) '' (K.space ×ˢ Icc (0 : ℝ) 1) =
      (coneComplex hp).space := by
  apply Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    by_cases ht : z.2 = 0
    · simpa only [ht, zero_smul, add_zero] using apex_mem_coneComplex_space hp
    · exact (mem_coneComplex_space_iff hp).mpr
        (Or.inr ⟨z.1, hz.1, z.2, lt_of_le_of_ne hz.2.1 (Ne.symm ht), hz.2.2, rfl⟩)
  · intro x hx
    rcases (mem_coneComplex_space_iff hp).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · obtain ⟨z, hz⟩ := hK
      exact ⟨(z, 0), ⟨hz, le_rfl, zero_le_one⟩, by simp⟩
    · exact ⟨(z, t), ⟨hz, ht.le, ht1⟩, rfl⟩

theorem coneComplex_sdiff_coneComplex_eq_image
    {K L : Geometry.SimplicialComplex ℝ E} {p : E} (hp : IsConeBase p K)
    (hLK : L.faces ⊆ K.faces) :
    (coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space =
      (fun z : E × ℝ => p + z.2 • (z.1 - p)) '' ((K.space \ L.space) ×ˢ Ioc (0 : ℝ) 1) := by
  apply Subset.antisymm
  · rintro x ⟨hxK, hxL⟩
    rcases (mem_coneComplex_space_iff hp).mp hxK with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact (hxL (apex_mem_coneComplex_space _)).elim
    · refine ⟨(z, t), ⟨⟨hz, ?_⟩, ht, ht1⟩, rfl⟩
      intro hzL
      exact hxL ((mem_coneComplex_space_iff _).mpr (Or.inr ⟨z, hzL, t, ht, ht1, rfl⟩))
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨(mem_coneComplex_space_iff hp).mpr (Or.inr ⟨z.1, hz.1.1, z.2, hz.2.1, hz.2.2, rfl⟩), ?_⟩
    intro hxL
    rcases (mem_coneComplex_space_iff (hp.of_faces_subset hLK)).mp hxL with hxp | ⟨w, hw, t, ht, -,
        hxt⟩
    · exact ne_of_mem_of_notMem_of_radial hz.1.1 hp.notMem_space hz.2.1 rfl hxp
    · have heq := hp.radial.eq_of_add_smul_eq hz.1.1 (space_mono_of_faces_subset hLK hw)
        hz.2.1 ht hxt
      exact hz.1.2 (heq.symm ▸ hw)

theorem IsConeBase.isConnected_sdiff_coneComplex
    {K L : Geometry.SimplicialComplex ℝ E} {p : E} (hp : IsConeBase p K)
    (hLK : L.faces ⊆ K.faces) (hconn : IsConnected (K.space \ L.space)) :
    IsConnected ((coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space) := by
  rw [coneComplex_sdiff_coneComplex_eq_image hp hLK]
  exact (hconn.prod (isConnected_Ioc (by norm_num : (0 : ℝ) < 1))).image _
    ((continuous_const.add (continuous_snd.smul (continuous_fst.sub
        continuous_const))).continuousOn)

theorem IsConeBase.closure_sdiff_coneComplex
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {p : E} (hp : IsConeBase p K)
    (hLK : L.faces ⊆ K.faces) (hK : K.space.Nonempty)
    (hdense : closure (K.space \ L.space) = K.space) :
    closure ((coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space) =
      (coneComplex hp).space := by
  have hcompact : IsCompact (coneComplex hp).space :=
    (coneComplex_faces_finite hp (Set.toFinite K.faces)).isCompact_biUnion
      (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  apply Subset.antisymm (closure_minimal sdiff_subset hcompact.isClosed)
  have hdom : closure ((K.space \ L.space) ×ˢ Ioc (0 : ℝ) 1) = K.space ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, hdense, closure_Ioc zero_ne_one]
  have hcont : Continuous (fun z : E × ℝ => p + z.2 • (z.1 - p)) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have h := image_closure_subset_closure_image (s := (K.space \ L.space) ×ˢ Ioc (0 : ℝ) 1) hcont
  rwa [hdom, image_radial_prod_Icc_eq_coneComplex_space hp hK,
    ← coneComplex_sdiff_coneComplex_eq_image hp hLK] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

theorem IsConeBase.exists_connectedComponentIn_pair_sdiff
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {p : E}
    (hp : IsConeBase p K) (hLK : L.faces ⊆ K.faces)
    (hK : IsPLSphere 2 K.space) (hL : IsPLSphere 1 L.space) :
    ∃ x ∈ (coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space,
      ∃ y ∈ (coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space,
        let C₀ := connectedComponentIn
          ((coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space) x
        let C₁ := connectedComponentIn
          ((coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space) y
        Disjoint C₀ C₁ ∧
        C₀ ∪ C₁ = (coneComplex hp).space \ (coneComplex (hp.of_faces_subset hLK)).space ∧
        IsPLBall 3 (closure C₀) ∧ IsPLBall 3 (closure C₁) ∧
        closure C₀ ∪ closure C₁ = (coneComplex hp).space ∧
        closure C₀ ∩ closure C₁ = (coneComplex (hp.of_faces_subset hLK)).space := by
  obtain ⟨D₀, D₁, hDunion, hDinter, f₀, f₁, hf₀, hf₁, hf₀L, hf₁L⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hK hL
      (space_mono_of_faces_subset hLK)
  have hD₀ : IsPLBall 2 D₀ := ⟨f₀, hf₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨f₁, hf₁⟩
  let Q : Bool → Set E := fun b => if b then D₁ else D₀
  have hQ : ∀ b, IsPolyhedron (Q b) := by
    intro b
    cases b <;> simp only [Q, Bool.false_eq_true, ↓reduceIte]
    · exact hD₀.isPolyhedron
    · exact hD₁.isPolyhedron
  have hQK : ∀ b, Q b ⊆ K.space := by
    intro b
    cases b <;> simp only [Q, Bool.false_eq_true, ↓reduceIte]
    · exact subset_union_left.trans hDunion.subset
    · exact subset_union_right.trans hDunion.subset
  obtain ⟨T, hT, hTfinite, hQT⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  let : Finite T.faces := hTfinite.to_subtype
  let A₀ := restrict T D₀
  let A₁ := restrict T D₁
  have hA₀ : A₀.space = D₀ := restrict_space_of_eq_biUnion T D₀ (hQT false)
  have hA₁ : A₁.space = D₁ := restrict_space_of_eq_biUnion T D₁ (hQT true)
  have hA₀T : A₀.faces ⊆ T.faces := restrict_faces_subset T D₀
  have hA₁T : A₁.faces ⊆ T.faces := restrict_faces_subset T D₁
  let : Finite A₀.faces := (restrict_faces_finite T D₀).to_subtype
  let : Finite A₁.faces := (restrict_faces_finite T D₁).to_subtype
  let hpT := hp.of_isSubdivision hT
  let hp₀ := hpT.of_faces_subset hA₀T
  let hp₁ := hpT.of_faces_subset hA₁T
  have hB₀ : (restrict A₀ A₁.space).space = L.space := by
    rw [restrict_space_eq_inter_of_faces_subset T A₀ A₁ hA₀T hA₁T, hA₀, hA₁, hDinter]
  have hB₁ : (restrict A₁ A₀.space).space = L.space := by
    rw [restrict_space_eq_inter_of_faces_subset T A₁ A₀ hA₁T hA₀T, hA₁, hA₀,
      inter_comm, hDinter]
  let hB₀A := restrict_faces_subset A₀ A₁.space
  let hB₁A := restrict_faces_subset A₁ A₀.space
  let C₀ := (coneComplex hp₀).space
  let C₁ := (coneComplex hp₁).space
  let J := (coneComplex (hp.of_faces_subset hLK)).space
  have hJ₀ : (coneComplex (hp₀.of_faces_subset hB₀A)).space = J := by
    ext z
    simp only [J, mem_coneComplex_space_iff, hB₀]
  have hJ₁ : (coneComplex (hp₁.of_faces_subset hB₁A)).space = J := by
    ext z
    simp only [J, mem_coneComplex_space_iff, hB₁]
  have hC₀ : IsPLBall 3 C₀ := hp₀.isPLBall_of_isPLBall (hA₀ ▸ hD₀)
  have hC₁ : IsPLBall 3 C₁ := hp₁.isPLBall_of_isPLBall (hA₁ ▸ hD₁)
  have hCunion : C₀ ∪ C₁ = (coneComplex hp).space := by
    ext z
    simp only [C₀, C₁, mem_union, mem_coneComplex_space_iff, hA₀, hA₁]
    constructor
    · rintro ((rfl | ⟨w, hw, t, ht, ht1, hzt⟩) | (rfl | ⟨w, hw, t, ht, ht1, hzt⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hDunion.subset (Or.inl hw), t, ht, ht1, hzt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hDunion.subset (Or.inr hw), t, ht, ht1, hzt⟩
    · rintro (rfl | ⟨w, hw, t, ht, ht1, hzt⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases hDunion.symm.subset hw with hw | hw
        · exact Or.inl (Or.inr ⟨w, hw, t, ht, ht1, hzt⟩)
        · exact Or.inr (Or.inr ⟨w, hw, t, ht, ht1, hzt⟩)
  have hCinter : C₀ ∩ C₁ = J := by
    exact (coneComplex_space_inter hpT hA₀T hA₁T hB₀A
      (restrict_space_eq_inter_of_faces_subset T A₀ A₁ hA₀T hA₁T).symm).trans hJ₀
  have hconn₀ : IsConnected (C₀ \ J) := by
    rw [← hJ₀]
    apply hp₀.isConnected_sdiff_coneComplex hB₀A
    rw [hA₀, hB₀, ← hf₀L]
    exact hf₀.isConnected_sdiff_image_stdSimplexBoundary
  have hconn₁ : IsConnected (C₁ \ J) := by
    rw [← hJ₁]
    apply hp₁.isConnected_sdiff_coneComplex hB₁A
    rw [hA₁, hB₁, ← hf₁L]
    exact hf₁.isConnected_sdiff_image_stdSimplexBoundary
  have hclosure₀ : closure (C₀ \ J) = C₀ := by
    rw [← hJ₀]
    apply hp₀.closure_sdiff_coneComplex hB₀A (hA₀ ▸ hD₀.nonempty)
    rw [hA₀, hB₀, ← hf₀L]
    exact hf₀.closure_sdiff_image_stdSimplexBoundary
  have hclosure₁ : closure (C₁ \ J) = C₁ := by
    rw [← hJ₁]
    apply hp₁.closure_sdiff_coneComplex hB₁A (hA₁ ▸ hD₁.nonempty)
    rw [hA₁, hB₁, ← hf₁L]
    exact hf₁.closure_sdiff_image_stdSimplexBoundary
  have hdiff₀ : C₀ \ J = C₀ \ C₁ := by
    rw [← hCinter]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdiff₁ : C₁ \ J = C₁ \ C₀ := by
    rw [← hCinter]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  obtain ⟨x, hx⟩ := hconn₀.nonempty
  obtain ⟨y, hy⟩ := hconn₁.nonempty
  have hcomponent₀ : connectedComponentIn ((coneComplex hp).space \ J) x = C₀ \ J := by
    have h := Topology.connectedComponentIn_sdiff_inter_eq_sdiff hC₀.isPolyhedron.isClosed
      hC₁.isPolyhedron.isClosed (hdiff₀ ▸ hconn₀.isPreconnected) (hdiff₀ ▸ hx)
    rwa [hCunion, hCinter, ← hdiff₀] at h
  have hcomponent₁ : connectedComponentIn ((coneComplex hp).space \ J) y = C₁ \ J := by
    have h := Topology.connectedComponentIn_sdiff_inter_eq_sdiff hC₁.isPolyhedron.isClosed
      hC₀.isPolyhedron.isClosed (hdiff₁ ▸ hconn₁.isPreconnected) (hdiff₁ ▸ hy)
    rwa [union_comm C₁ C₀, inter_comm C₁ C₀, hCunion, hCinter, ← hdiff₁] at h
  refine ⟨x, ⟨hCunion.subset (Or.inl hx.1), hx.2⟩,
    y, ⟨hCunion.subset (Or.inr hy.1), hy.2⟩, ?_⟩
  dsimp only
  change Disjoint (connectedComponentIn ((coneComplex hp).space \ J) x)
    (connectedComponentIn ((coneComplex hp).space \ J) y) ∧ _
  rw [hcomponent₀, hcomponent₁]
  refine ⟨disjoint_left.mpr (fun z hz₀ hz₁ => hz₀.2 (hCinter.subset ⟨hz₀.1, hz₁.1⟩)), ?_, ?_⟩
  · rw [← union_sdiff_distrib, hCunion]
  · rw [hclosure₀, hclosure₁]
    exact ⟨hC₀, hC₁, hCunion, hCinter⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StarComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_connectedComponentIn_pair_closedStar_sdiff
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hLK : L.faces ⊆ K.faces) {p : E} (hp : {p} ∈ L.faces)
    (hK : IsPLSphere 2 (SimplicialComplex.geometricLink K {p}).space)
    (hL : IsPLSphere 1 (SimplicialComplex.geometricLink L {p}).space) :
    ∃ x ∈ closedStar (barycentricSubdivision K) p \ L.space,
      ∃ y ∈ closedStar (barycentricSubdivision K) p \ L.space,
        let C₀ := connectedComponentIn (closedStar (barycentricSubdivision K) p \ L.space) x
        let C₁ := connectedComponentIn (closedStar (barycentricSubdivision K) p \ L.space) y
        Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = closedStar (barycentricSubdivision K) p \ L.space ∧
        IsPLBall 3 (closure C₀) ∧ IsPLBall 3 (closure C₁) ∧
        closure C₀ ∪ closure C₁ = closedStar (barycentricSubdivision K) p ∧
        closure C₀ ∩ closure C₁ = closedStar (barycentricSubdivision K) p ∩ L.space := by
  classical
  let : Finite L.faces := ((Set.toFinite K.faces).subset hLK).to_subtype
  let K' := barycentricSubdivision K
  let L' := barycentricSubdivision L
  have hpK' : {p} ∈ K'.faces := (barycentricSubdivision_isSubdivision K).singleton_mem (hLK hp)
  have hpL' : {p} ∈ L'.faces := (barycentricSubdivision_isSubdivision L).singleton_mem hp
  have hL'K' : L'.faces ⊆ K'.faces := barycentricSubdivision_faces_subset hLK
  have hlinks : (SimplicialComplex.geometricLink L' {p}).faces ⊆
      (SimplicialComplex.geometricLink K' {p}).faces := by
    intro t ht
    rw [SimplicialComplex.mem_geometricLink_singleton] at ht ⊢
    exact ⟨ht.1, ht.2.1, hL'K' ht.2.2⟩
  have hK' : IsPLSphere 2 (SimplicialComplex.geometricLink K' {p}).space :=
    (isPLSphere_geometricLink_iff_of_isSubdivision (barycentricSubdivision_isSubdivision K)
      (hLK hp)).mpr hK
  have hL' : IsPLSphere 1 (SimplicialComplex.geometricLink L' {p}).space :=
    (isPLSphere_geometricLink_iff_of_isSubdivision (barycentricSubdivision_isSubdivision L) hp).mpr
        hL
  have h := (isConeBase_geometricLink K').exists_connectedComponentIn_pair_sdiff hlinks hK' hL'
  rw [← closedStar_eq_coneComplex_space K' hpK',
    ← closedStar_eq_coneComplex_space L' hpL'] at h
  have hinter : closedStar K' p ∩ L.space = closedStar L' p :=
    closedStar_barycentricSubdivision_inter_space_eq hLK hp
  have hdiff : closedStar K' p \ closedStar L' p = closedStar K' p \ L.space := by
    rw [← hinter]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hdiff, ← hinter] at h
  exact h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StarComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_neighborhood_pair_sdiff
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) {p : E} (hp : p ∈ L.space)
    (hpB : p ∉ (boundaryComplex 3 K).space) {U : Set E} (hU : U ∈ 𝓝[K.space] p) :
    ∃ C : Set E, IsPLBall 3 C ∧ C ⊆ K.space ∩ U ∧ C ∈ 𝓝[K.space] p ∧
      IsPLBall 2 (C ∩ L.space) ∧
      ∃ x ∈ C \ L.space, ∃ y ∈ C \ L.space,
        let C₀ := connectedComponentIn (C \ L.space) x
        let C₁ := connectedComponentIn (C \ L.space) y
        Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = C \ L.space ∧
        IsPLBall 3 (closure C₀) ∧ IsPLBall 3 (closure C₁) ∧
        closure C₀ ∪ closure C₁ = C ∧ closure C₀ ∩ closure C₁ = C ∩ L.space := by
  classical
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨R, hR, hRfin, hpR, hRV⟩ :=
    exists_isSubdivision_closedStar_subset_of_mem_nhds K (hLK hp) hV
  let : Finite R.faces := hRfin.to_subtype
  obtain ⟨T, hT, hTfin, hTL⟩ :=
    exists_isSubdivision_restrict_isSubdivision R L (by rwa [hR.space_eq])
  let : Finite T.faces := hTfin.to_subtype
  have hTK : IsSubdivision T K := hT.trans hR
  have hpT : {p} ∈ T.faces := hT.singleton_mem hpR
  let A := restrict T L.space
  let : Finite A.faces := (restrict_faces_finite T L.space).to_subtype
  have hA : A.space = L.space := hTL.space_eq
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T L.space
  have hpA : {p} ∈ A.faces := by
    refine ⟨hpT, ?_⟩
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hp
  have hAM : IsCombinatorialManifold 2 A := hL.of_isSubdivision hTL
  have hKlink : IsPLSphere 2 (SimplicialComplex.geometricLink T {p}).space := by
    rcases hK.of_isSubdivision hTK p hpT with hsphere | hball
    · exact hsphere
    · exact (hpB ((isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision
        K T hK hTK hpT).mp hball)).elim
  let C := closedStar (PiecewiseLinear.barycentricSubdivision T) p
  have hpTb : {p} ∈ (PiecewiseLinear.barycentricSubdivision T).faces :=
    (barycentricSubdivision_isSubdivision T).singleton_mem hpT
  have hC : IsPLBall 3 C := isPLBall_closedStar (PiecewiseLinear.barycentricSubdivision T) hpTb
    ((isPLSphere_geometricLink_iff_of_isSubdivision (barycentricSubdivision_isSubdivision T)
      hpT).mpr hKlink)
  have hCsub : C ⊆ K.space := by
    rw [← hTK.space_eq, ← (barycentricSubdivision_isSubdivision T).space_eq]
    exact closedStar_subset_space (PiecewiseLinear.barycentricSubdivision T) p
  have hCV : C ⊆ V :=
    (closedStar_subset_of_isSubdivision (barycentricSubdivision_isSubdivision T) p).trans
      ((closedStar_subset_of_isSubdivision hT p).trans hRV)
  have hCnhds : C ∈ 𝓝[K.space] p := by
    rw [← hTK.space_eq, ← (barycentricSubdivision_isSubdivision T).space_eq]
    exact closedStar_mem_nhdsWithin (PiecewiseLinear.barycentricSubdivision T) p
  have htrace : C ∩ L.space = closedStar (PiecewiseLinear.barycentricSubdivision A) p := by
    rw [← hA]
    exact closedStar_barycentricSubdivision_inter_space_eq hAT hpA
  have htraceball : IsPLBall 2 (C ∩ L.space) := by
    rw [htrace]
    exact (hAM.of_isSubdivision (barycentricSubdivision_isSubdivision A)).isPLBall_closedStar
      ((barycentricSubdivision_isSubdivision A).singleton_mem hpA)
  refine ⟨C, hC, fun z hz => ⟨hCsub hz, hVU ⟨hCV hz, hCsub hz⟩⟩, hCnhds, htraceball, ?_⟩
  have hcomponents := exists_connectedComponentIn_pair_closedStar_sdiff hAT hpA hKlink (hAM p hpA)
  rwa [hA] at hcomponents

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem local_separation_of_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space) :
    ∀ p ∈ L.space, ∃ C ∈ 𝓝[K.space] p, C ⊆ K.space ∧
      ∃ A B : Set E, IsConnected A ∧ IsConnected B ∧ A ∪ B = C \ L.space ∧
        C ∩ L.space ⊆ closure A ∧ C ∩ L.space ⊆ closure B := by
  intro p hp
  obtain ⟨C, -, hCsub, hCnhds, -, a, ha, b, hb, -, hunion, -, -, -, hinter⟩ :=
    hK.exists_isPLBall_neighborhood_pair_sdiff hL hLK hp
      (fun hpB => disjoint_left.mp hB hp hpB) Filter.univ_mem
  exact ⟨C, hCnhds, hCsub.trans inter_subset_left,
    connectedComponentIn (C \ L.space) a, connectedComponentIn (C \ L.space) b,
    isConnected_connectedComponentIn_iff.mpr ha, isConnected_connectedComponentIn_iff.mpr hb,
    hunion, hinter.symm.subset.trans inter_subset_left, hinter.symm.subset.trans inter_subset_right⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.subset_closure_connectedComponentIn_sdiff_of_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconn : IsPreconnected L.space) {x : E}
    (hx : (L.space ∩ closure (connectedComponentIn (K.space \ L.space) x)).Nonempty) :
    L.space ⊆ closure (connectedComponentIn (K.space \ L.space) x) :=
  Topology.subset_closure_connectedComponentIn_of_local_separation hLK hconn
    (local_separation_of_surface hK hL hLK hB) hx

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_connectedComponentIn_pair_adjacent_to_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconn : IsConnected L.space) :
    ∃ a ∈ K.space \ L.space, ∃ b ∈ K.space \ L.space, ∀ x : E,
      (L.space ∩ closure (connectedComponentIn (K.space \ L.space) x)).Nonempty →
        connectedComponentIn (K.space \ L.space) x = connectedComponentIn (K.space \ L.space) a ∨
        connectedComponentIn (K.space \ L.space) x = connectedComponentIn (K.space \ L.space) b :=
  Topology.exists_connectedComponentIn_pair_of_local_separation hLK hconn
    (local_separation_of_surface hK hL hLK hB)

open Classical in
theorem
    IsCombinatorialManifoldWithBoundary.exists_connectedComponentIn_pair_sdiff_of_separating_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconnK : IsPreconnected K.space) (hconnL : IsConnected L.space)
    (hsep : ¬IsPreconnected (K.space \ L.space)) :
    ∃ a ∈ K.space \ L.space, ∃ b ∈ K.space \ L.space,
      let A := connectedComponentIn (K.space \ L.space) a
      let B := connectedComponentIn (K.space \ L.space) b
      Disjoint A B ∧ A ∪ B = K.space \ L.space ∧
      closure A ∪ closure B = K.space ∧ closure A ∩ closure B = L.space := by
  let : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  exact Topology.exists_connectedComponentIn_pair_sdiff_of_local_separation hconnK
    (isPolyhedron_space K).isClosed hconnL (isPolyhedron_space L).isClosed hLK
    (local_separation_of_surface hK hL hLK hB) hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceComponents.lean ======
