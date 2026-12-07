-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/MarkedSolidTorusSandwich.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactFaceTorusCycle.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactRimCoreBuffer.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactRimNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLBallImageComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactExteriorNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphRecognition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCutAndGraph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SpineNeighborhood
import Submission.DG.Topology.PiecewiseLinear.CyclicBallUnion
import Submission.DG.Topology.PiecewiseLinear.GraphDualCellIncidence
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualCells
import Submission.DG.Topology.PiecewiseLinear.Section34CompactMarkedCaps
import Submission.DG.Topology.PiecewiseLinear.MarkedBridgePrism
import Submission.DG.Topology.PiecewiseLinear.MarkedPrismCycleBuffer
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRayEmbedding
import Submission.DG.Topology.OpenEmbeddingFrontier
import Submission.DG.Topology.ClosedBallImage
import Submission.DG.Topology.PiecewiseLinear.BicollarEmbedding
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFaceEnvelopes
import Submission.DG.Topology.Simplex.NormedBall
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualTetraBuffer
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualCutFrame
import Submission.DG.Topology.PiecewiseLinear.Section34CompactIncidentEdges
import Submission.DG.Topology.PiecewiseLinear.ConvexPolytope
import Submission.DG.Topology.PiecewiseLinear.PseudoCell

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedSolidTorusSandwich.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Disk" => Metric.closedBall (0 : Plane) 1
local notation "Circle" => Metric.sphere (0 : Plane) 1

theorem IsSpine.image {P R : Set E3} {h : E3 → E3}
    (hR : IsSpine P R) (hh : IsEmbedding (P.domRestrict h)) :
    IsSpine (h '' P) (h '' R) := by
  obtain ⟨Φ, p, hp, hR⟩ := hR
  let e := hh.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict h P))
  refine ⟨Φ.trans e, p, hp, ?_⟩
  rw [hR]
  simp only [image_image]
  rfl

theorem exists_toroidalShell_sandwich_of_marked_product_image
    {P R T V : Set E3} {h : E3 → E3}
    (hh : IsEmbedding (V.domRestrict h)) (hPV : P ⊆ V)
    (Φ : (Disk × Circle) ≃ₜ P)
    (hR : R = Subtype.val '' (Φ '' {z | (z.1 : Plane) = 0}))
    (hRT : h '' R ⊆ interior T) (hTP : T ⊆ interior (h '' P)) :
    ∃ S₁ S₂ : Set E3, IsTopologicalSolidTorus S₁ ∧ IsTopologicalSolidTorus S₂ ∧
      S₁ ⊆ interior T ∧ T ⊆ interior S₂ ∧
      IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) ∧
      IsSpine S₁ (h '' R) := by
  have hP : IsEmbedding (P.domRestrict h) := hh.comp (IsEmbedding.inclusion hPV)
  have hspine : IsSpine P R := by
    refine ⟨Φ, 0, ?_, hR⟩
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  have hspineImage := hspine.image hP
  obtain ⟨S₁, hS₁, hS₁T, -, hshell, hcore⟩ :=
    hspineImage.exists_inner_torus_of_isOpen isOpen_interior hRT
  let e := hP.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict h P))
  exact ⟨S₁, h '' P, hS₁, ⟨(Φ.trans e).symm⟩, hS₁T, hTP, hshell, hcore⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedSolidTorusSandwich.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactFaceTorusCycle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem section34CompactFaceTorus_compactDual_eq
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (f : E3 → E3) (s : Section34CompactSimplexIndex K 3) :
    section34CompactFaceTorus
      (section34CompactVertexBallImage (compactDualCutCell M K hKM) f) s =
        f '' (⋃ v ∈ (s.1 : Set E3),
          (graphDualCell M (restrict K (section34CompactGraphSkeleton K)) v).space) := by
  let : DecidableEq E3 := Classical.decEq E3
  apply Subset.antisymm
  · intro y hy
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.mp hy
    let w := a.1.2
    have hvK := centroid_mem_vertices_compactVertexIndex w
    have hvw : w.1.centroid ℝ id ∈ w.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      simp only [Finset.centroid_singleton, id_eq, Finset.mem_singleton]
    have hws : Section34Incident w.1 s.1 := ha ▸ a.2
    have hvs := mem_of_mem_convexHull_of_singleton_mem K hvK s.2.1 (hws hvw)
    exact image_mono (subset_iUnion₂_of_subset (w.1.centroid ℝ id) hvs subset_rfl) hy
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    have hvK : {v} ∈ K.faces := K.down_closed s.2.1
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    let w : Section34CompactVertexIndex K K := ⟨{v}, hvK, by simp,
      convexHull_subset_section34CompactGraphSkeleton hvK (by simp)⟩
    let a : Section34CompactArcIndex K K := ⟨(s, w), by
      change (({v} : Finset E3) : Set E3) ⊆ convexHull ℝ (s.1 : Set E3)
      rw [Finset.coe_singleton, singleton_subset_iff]
      exact subset_convexHull ℝ _ hv⟩
    refine mem_iUnion₂.mpr ⟨a, rfl, x, ?_, rfl⟩
    simpa only [compactDualCutCell, compactDualVertexBall, a, w,
      Finset.centroid_singleton, id_eq] using hxv

open Classical in
theorem isCombinatorialSolidTorus_image_iUnion_graphDualCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (s : Section34CompactSimplexIndex K 3) {f : E3 → E3}
    (hf : IsPLHomeomorphOn f (compactDualNeighborhood M K)
      (f '' compactDualNeighborhood M K)) :
    IsCombinatorialSolidTorus (f '' (⋃ v ∈ (s.1 : Set E3),
      (graphDualCell M (restrict K (section34CompactGraphSkeleton K)) v).space)) := by
  let : DecidableEq E3 := Classical.decEq E3
  let L := restrict K (section34CompactGraphSkeleton K)
  let e : Fin 3 ≃ s.1 := (Fintype.equivFinOfCardEq (by simpa using s.2.2)).symm
  let v (i : Fin 3) : E3 := e i
  let C (i : Fin 3) := (graphDualCell M L (v i)).space
  have hv (i : Fin 3) : v i ∈ s.1 := (e i).2
  have hvK (i : Fin 3) : {v i} ∈ K.faces := K.down_closed s.2.1
    (Finset.singleton_subset_iff.mpr (hv i)) (Finset.singleton_nonempty _)
  have hvL (i : Fin 3) : {v i} ∈ L.faces :=
    ⟨hvK i, convexHull_subset_section34CompactGraphSkeleton (hvK i) (by simp)⟩
  have hinj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ t ∈ L.faces, t.card ≤ 2 :=
    fun _ ht => card_le_two_of_mem_restrict_section34CompactGraphSkeleton ht
  have hCN (i : Fin 3) : C i ⊆ compactDualNeighborhood M K :=
    subset_iUnion₂_of_subset (v i) (hvK i) subset_rfl
  have hC (i : Fin 3) : IsPLBall 3 (C i) :=
    hM.isPLBall_graphDualCell M L hLM hcard (hvL i)
  have hCC (i j : Fin 3) (hij : i ≠ j) : IsPLBall 2 (C i ∩ C j) := by
    have hne : v i ≠ v j := fun h => hij (hinj h)
    have hpair : {v i, v j} ⊆ s.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv i
      · exact hv j
    have heK := K.down_closed s.2.1 hpair (Finset.insert_nonempty _ _)
    have heL : {v i, v j} ∈ L.faces := ⟨heK,
      convexHull_subset_section34CompactGraphSkeleton heK (by rw [Finset.card_pair hne])⟩
    rw [show C i ∩ C j = (splittingDisk M {v i, v j} (hKM heK)).space from
      graphDualCell_space_inter M L hLM hcard hne heL]
    exact hM.isPLBall_splittingDisk M (hKM heK) (k := 1) (Finset.card_pair hne) (by decide)
  have hAdj : ∀ i j : Fin 3, i ≠ j → (SimpleGraph.cycleGraph 3).Adj i j := by decide
  have hball : IsCombinatorialSolidTorus (⋃ i : Fin 3, f '' C i) := by
    apply isCombinatorialSolidTorus_iUnion_of_cycle (n := 0)
      (fun i => f '' C i)
    · intro i
      exact (hC i).of_isPLHomeomorphOn (hf.restrict (hC i).isPolyhedron (hCN i))
    · intro i j hij
      have hd := hCC i j hij.ne
      rw [← hf.bijOn.injOn.image_inter (hCN i) (hCN j)]
      exact hd.of_isPLHomeomorphOn (hf.restrict hd.isPolyhedron
        (inter_subset_left.trans (hCN i)))
    · intro i j hij hnot
      exact (hnot (hAdj i j hij)).elim
    · intro i j k hij hik hjk
      rw [← hf.bijOn.injOn.image_inter (hCN i) (hCN j),
        ← hf.bijOn.injOn.image_inter (inter_subset_left.trans (hCN i)) (hCN k)]
      have htr := graphDualCell_triple_inter_eq_empty M L hLM hcard
        (hvL i) (hvL j) (hvL k) (fun h => hij (hinj h))
        (fun h => hik (hinj h)) (fun h => hjk (hinj h))
      change f '' ((C i ∩ C j) ∩ C k) = ∅
      rw [htr, image_empty]
  have heq : (⋃ i : Fin 3, C i) = ⋃ z ∈ (s.1 : Set E3), (graphDualCell M L z).space := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion₂_of_subset (v i) (hv i) subset_rfl
    · refine iUnion₂_subset fun z hz => ?_
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      have hiz : v i = z := congrArg Subtype.val hi
      exact subset_iUnion_of_subset i (by rw [← hiz])
  rw [← image_iUnion, heq] at hball
  exact hball

open Classical in
theorem isCombinatorialSolidTorus_compactFaceTorus_of_cycle
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    {f : E3 → E3} (hf : IsPLHomeomorphOn f (compactDualNeighborhood M K)
      (f '' compactDualNeighborhood M K)) (s : Section34CompactSimplexIndex K 3) :
    IsCombinatorialSolidTorus (section34CompactFaceTorus
      (section34CompactVertexBallImage (compactDualCutCell M K hKM) f) s) := by
  rw [section34CompactFaceTorus_compactDual_eq M K hKM f s]
  exact isCombinatorialSolidTorus_image_iUnion_graphDualCells M K hM hKM s hf

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactFaceTorusCycle.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactRimCoreBuffer.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => (stdCenter 1 : Fin 3 → ℝ)

theorem exists_marked_graphDualCell_prisms_triangle
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) (s : Section34CompactSimplexIndex K 3)
    (v : Fin 3 → E3) (hv : ∀ i, v i ∈ s.1) (hinj : Function.Injective v) :
    let L := restrict K (section34CompactGraphSkeleton K)
    let C := fun i => (graphDualCell M L (v i)).space
    ∃ ρ : Fin 3 → (Fin 3 → ℝ) × ℝ → E3,
      (∀ i, IsPLHomeomorphOn (ρ i) (Δ ×ˢ Icc (0 : ℝ) 1) (C i)) ∧
      (∀ i, ρ i '' (Δ ×ˢ {(0 : ℝ)}) = C (i + 2) ∩ C i) ∧
      (∀ i, ρ i '' (Δ ×ˢ {(1 : ℝ)}) = C i ∩ C (i + 1)) ∧
      (∀ i, ρ i (p, 1) = ρ (i + 1) (p, 0)) ∧
      ∀ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) = section34CompactSimplexRim s.1 ∩ C i := by
  classical
  let L := restrict K (section34CompactGraphSkeleton K)
  let C := fun i => (graphDualCell M L (v i)).space
  have hvK (i : Fin 3) : {v i} ∈ K.faces := K.down_closed s.2.1
    (Finset.singleton_subset_iff.mpr (hv i)) (Finset.singleton_nonempty _)
  have hvL (i : Fin 3) : {v i} ∈ L.faces :=
    ⟨hvK i, convexHull_subset_section34CompactGraphSkeleton (hvK i) (by simp)⟩
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ t ∈ L.faces, t.card ≤ 2 :=
    fun _ ht => card_le_two_of_mem_restrict_section34CompactGraphSkeleton ht
  have hC (i : Fin 3) : IsPLBall 3 (C i) :=
    hM.isPLBall_graphDualCell M L hLM hcard (hvL i)
  have hprev (i : Fin 3) : i + 2 ≠ i := by decide +revert
  have hnext (i : Fin 3) : i ≠ i + 1 := by decide +revert
  have hprevnext (i : Fin 3) : i + 2 ≠ i + 1 := by decide +revert
  have hcyc (i : Fin 3) : (i + 2) + 1 = i := by decide +revert
  have hcyc' (i : Fin 3) : (i + 1) + 2 = i := by decide +revert
  obtain ⟨r, hr⟩ := exists_centered_graphDualCell_caps_triangle M K hM hKM hKint s v hv hinj
  have hr0 (i : Fin 3) : IsPLHomeomorphOn (r (i + 2)) Δ (C (i + 2) ∩ C i) := by
    simpa only [hcyc] using (hr (i + 2)).1
  have hr1 (i : Fin 3) : IsPLHomeomorphOn (r i) Δ (C i ∩ C (i + 1)) := (hr i).1
  have hD0 (i : Fin 3) : C (i + 2) ∩ C i ⊆ frontier (C i) := by
    have hd : IsPLBall 2 (C i ∩ C (i + 2)) := by
      rw [inter_comm]
      exact ⟨r (i + 2), hr0 i⟩
    exact fun _ hx => (hC (i + 2)).inter_subset_frontier_of_isPLBall hd (by decide)
      ⟨hx.2, hx.1⟩
  have hD1 (i : Fin 3) : C i ∩ C (i + 1) ⊆ frontier (C i) :=
    (hC (i + 1)).inter_subset_frontier_of_isPLBall ⟨r i, hr1 i⟩ (by decide)
  have hdis (i : Fin 3) : Disjoint (C (i + 2) ∩ C i) (C i ∩ C (i + 1)) := by
    have ht := graphDualCell_triple_inter_eq_empty M L hLM hcard
      (hvL (i + 2)) (hvL i) (hvL (i + 1))
      (fun h => hprev i (hinj h)) (fun h => hprevnext i (hinj h))
      (fun h => hnext i (hinj h))
    exact disjoint_left.mpr fun x hx hy =>
      Set.notMem_empty x (ht ▸ show x ∈ (C (i + 2) ∩ C i) ∩ C (i + 1) from ⟨hx, hy.2⟩)
  have hprism (i : Fin 3) := exists_marked_prism_of_isBridgeDisk (hC i) (hD0 i) (hD1 i)
    (hdis i) (hr0 i) (hr1 i) (hr i).2.2
  choose ρ hρ hρ0 hρ1 hmark0 hmark1 haxis using hprism
  refine ⟨ρ, hρ, hρ0, hρ1, fun i => ?_, haxis⟩
  rw [hmark1, hmark0, hcyc']

theorem exists_compactRimCoreBuffer
    {M K : Geometry.SimplicialComplex ℝ E3} [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) (s : Section34CompactSimplexIndex K 3) :
    let L := restrict K (section34CompactGraphSkeleton K)
    let Ns := ⋃ v ∈ (s.1 : Set E3), (graphDualCell M L v).space
    ∃ P : Set E3, P ⊆ interior M.space ∧ Ns ⊆ interior P ∧
      ∃ Φ : (Metric.closedBall (0 : E2) 1 × Metric.sphere (0 : E2) 1) ≃ₜ P,
        section34CompactSimplexRim s.1 =
          Subtype.val '' (Φ '' {q | (q.1 : E2) = 0}) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  let L := restrict K (section34CompactGraphSkeleton K)
  let e : Fin 3 ≃ s.1 := (Fintype.equivFinOfCardEq (by simpa using s.2.2)).symm
  let v (i : Fin 3) : E3 := e i
  let C (i : Fin 3) := (graphDualCell M L (v i)).space
  have hv (i : Fin 3) : v i ∈ s.1 := (e i).2
  have hinj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcyc' (i : Fin 3) : (i + 1) + 2 = i := by decide +revert
  obtain ⟨ρ, hρ, hρ0, hρ1, hmark, haxis⟩ :=
    exists_marked_graphDualCell_prisms_triangle M K hM hKM hKint s v hv hinj
  have hmeet (i : Fin 3) : C i ∩ C (i + 1) = ρ i '' (Δ ×ˢ {(1 : ℝ)}) :=
    (hρ1 i).symm
  have hcap (i : Fin 3) : ρ i '' (Δ ×ˢ {(1 : ℝ)}) =
      ρ (i + 1) '' (Δ ×ˢ {(0 : ℝ)}) := by
    rw [hρ1, hρ0, hcyc']
  have hfar (i j : Fin 3) (hij : i ≠ j) (hji : j ≠ i + 1) (hij' : i ≠ j + 1) :
      Disjoint (C i) (C j) := by
    have hc : ∀ i j : Fin 3, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → False := by decide
    exact (hc i j hij hji hij').elim
  have hNint : (derivedNeighborhood M L).space ⊆ interior M.space :=
    derivedNeighborhood_space_subset_interior (A := M) (K := L) (n := 2) (by simp) hM hLM
      ((space_mono_of_faces_subset (restrict_faces_subset K _)).trans hKint)
  obtain ⟨P, hPM, hCP, Φ, hΦ⟩ := exists_thickening_marked_cycle 0 C ρ hρ hmeet hcap hfar
    hmark isOpen_interior (fun i => (graphDualCell_space_subset M L (v i)).trans hNint)
  have heq : (⋃ i : Fin 3, C i) = ⋃ z ∈ (s.1 : Set E3), (graphDualCell M L z).space := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion₂_of_subset (v i) (hv i) subset_rfl
    · refine iUnion₂_subset fun z hz => ?_
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      have hiz : v i = z := congrArg Subtype.val hi
      exact subset_iUnion_of_subset i (by rw [← hiz])
  have hrim : section34CompactSimplexRim s.1 ⊆ ⋃ i, C i := by
    rw [heq]
    exact section34CompactSimplexRim_subset_iUnion_graphDualCells M K hKM s
  have haxes : (⋃ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1)) =
      section34CompactSimplexRim s.1 := by
    simp_rw [haxis]
    rw [← inter_iUnion, inter_eq_left.mpr hrim]
  exact ⟨P, hPM, heq ▸ hCP, Φ, haxes.symm.trans hΦ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactRimCoreBuffer.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactRimNeighborhoods.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_compactRimNeighborhoods
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) {V : Set E3} (hV : IsOpen V)
    (hMV : M.space ⊆ V) {h : E3 → E3} (hh : ContinuousOn h V) (hinj : InjOn h V) :
    let L := restrict K (section34CompactGraphSkeleton K)
    ∃ P : Section34CompactSimplexIndex K 3 → Set E3,
      (∀ s, P s ⊆ interior M.space) ∧
      (∀ s, (⋃ v ∈ (s.1 : Set E3), (graphDualCell M L v).space) ⊆ interior (P s)) ∧
      ∃ Φ : ∀ s, (Metric.closedBall (0 : E2) 1 × Metric.sphere (0 : E2) 1) ≃ₜ P s,
        (∀ s, section34CompactSimplexRim s.1 =
          Subtype.val '' (Φ s '' {q | (q.1 : E2) = 0})) ∧
        ∃ W : E3 → Set E3, (∀ v, IsOpen (W v)) ∧
          (∀ v ∈ K.vertices, h '' (graphDualCell M L v).space ⊆ W v) ∧
          ∀ (s : Section34CompactSimplexIndex K 3) v, v ∈ s.1 →
            W v ⊆ interior (h '' P s) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let L := restrict K (section34CompactGraphSkeleton K)
  let _ : Finite (Section34CompactSimplexIndex K 3) :=
    finite_section34CompactSimplexIndex ((Set.toFinite M.faces).subset hKM) 3
  choose P hPM hNP Φ hΦ using fun s => exists_compactRimCoreBuffer hM hKM hKint s
  have hPV (s : Section34CompactSimplexIndex K 3) : P s ⊆ V :=
    (hPM s).trans (interior_subset.trans hMV)
  let W (v : E3) := ⋂ (s : Section34CompactSimplexIndex K 3) (_ : v ∈ s.1),
    interior (h '' P s)
  refine ⟨P, hPM, hNP, Φ, hΦ, W, fun v => isOpen_iInter_of_finite fun s =>
    isOpen_iInter_of_finite fun _ => isOpen_interior, ?_, ?_⟩
  · intro v _
    refine subset_iInter fun s => subset_iInter fun hvs => ?_
    rw [interior_image_eq_image_interior hV hh hinj (hPV s)]
    exact image_mono fun x hx => hNP s (mem_iUnion₂.mpr ⟨v, hvs, hx⟩)
  · intro s v hvs
    exact iInter_subset_of_subset s (iInter_subset_of_subset hvs subset_rfl)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactRimNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLBallImageComplement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.isConnected_compl_image {P U : Set E3} (hP : IsPLBall 3 P)
    (hU : IsOpen U) {f : E3 → E3} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hPU : P ⊆ U) : IsConnected (f '' P)ᶜ := by
  obtain ⟨g, hg⟩ := id hP
  have hcell : IsTopologicalCell 3 P :=
    ⟨hg.homeomorph.symm.trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm)⟩
  obtain ⟨φ⟩ := hcell.image_of_continuousOn_injOn (hf.mono hPU) (hinj.mono hPU)
  exact isConnected_compl_of_homeomorphClosedBall_of_isBicollared
    (by rw [← Module.finrank_eq_rank']; norm_num) φ
    (hP.isBicollared_frontier_image hU hf hinj hPU)

theorem IsPLBall.not_isBounded_connectedComponentIn_compl_of_subset_image
    {P U O : Set E3} (hP : IsPLBall 3 P) (hU : IsOpen U) {f : E3 → E3}
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hPU : P ⊆ U) (hOP : O ⊆ f '' P)
    {y : E3} (hy : y ∉ f '' P) :
    ¬ Bornology.IsBounded (connectedComponentIn Oᶜ y) := by
  have hconn := hP.isConnected_compl_image hU hf hinj hPU
  have hsub : (f '' P)ᶜ ⊆ connectedComponentIn Oᶜ y :=
    hconn.isPreconnected.subset_connectedComponentIn hy (compl_subset_compl.mpr hOP)
  have hcpt : IsCompact (f '' P) :=
    hP.isPolyhedron.isCompact.image_of_continuousOn (hf.mono hPU)
  intro hb
  have huniv : Bornology.IsBounded (univ : Set E3) := by
    simpa only [union_compl_self] using hcpt.isBounded.union (hb.subset hsub)
  have hcptU : IsCompact (univ : Set E3) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ, huniv⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace E3))
    (isCompact_univ_iff.mp hcptU)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLBallImageComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactExteriorNeighborhoods.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactExterior_of_ballBuffers
    (K : Geometry.SimplicialComplex ℝ E3) {V : Set E3} (hV : IsOpen V)
    {h : E3 → E3} (hh : ContinuousOn h V) (hinj : InjOn h V) (hKV : K.space ⊆ V)
    (tgtV : Section34CompactVertexIndex K K → Set E3)
    (B : Section34CompactSimplexIndex K 4 → Set E3)
    (hB : ∀ t, IsPLBall 3 (B t)) (hBV : ∀ t, B t ⊆ V)
    (htB : ∀ t, convexHull ℝ (t.1 : Set E3) ⊆ B t)
    (hBF : ∀ t, Disjoint (B t) (K.vertices \ (t.1 : Set E3)))
    (hwB : ∀ t w, Section34Incident w.1 t.1 → tgtV w ⊆ h '' B t) :
    Section34CompactExterior K K h tgtV (fun s => h '' convexHull ℝ (s.1 : Set E3)) := by
  intro t w hwt y hy
  have hobs : section34CompactTetraObstacle tgtV
      (fun s => h '' convexHull ℝ (s.1 : Set E3)) t ⊆ h '' B t := by
    apply union_subset
    · refine iUnion₂_subset fun p hp => ?_
      exact hwB t p.1.2 (hp ▸ p.2)
    · refine iUnion₂_subset fun s hs => image_mono ?_
      exact (convexHull_min hs (convex_convexHull ℝ _)).trans (htB t)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp w.2.2.1
  have hvK : v ∈ K.vertices := by
    change {v} ∈ K.faces
    rw [← hv]
    exact w.2.1
  have hvV : v ∈ V := hKV (K.convexHull_subset_space w.2.1
    (subset_convexHull ℝ _ (by rw [hv]; simp)))
  have hvt : v ∉ t.1 := by
    intro hvt
    apply hwt
    change (w.1 : Set E3) ⊆ convexHull ℝ (t.1 : Set E3)
    rw [hv, Finset.coe_singleton, singleton_subset_iff]
    exact subset_convexHull ℝ _ hvt
  have hyv : y = h v := by
    simpa only [hv, Finset.coe_singleton, image_singleton, mem_singleton_iff] using hy
  have hyB : y ∉ h '' B t := by
    rintro ⟨x, hx, hxy⟩
    have hxv : x = v := hinj (hBV t hx) hvV (hxy.trans hyv)
    exact Set.disjoint_left.mp (hBF t) (hxv ▸ hx) ⟨hvK, hvt⟩
  exact (hB t).not_isBounded_connectedComponentIn_compl_of_subset_image
    hV hh hinj (hBV t) hobs hyB

open Classical in
theorem exists_compactExteriorNeighborhoods
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) {V : Set E3} (hV : IsOpen V)
    (hMV : M.space ⊆ V) {h : E3 → E3} (hh : ContinuousOn h V) (hinj : InjOn h V) :
    let L := restrict K (section34CompactGraphSkeleton K)
    ∃ W : E3 → Set E3, (∀ v, IsOpen (W v)) ∧
      (∀ v ∈ K.vertices, h '' (graphDualCell M L v).space ⊆ W v) ∧
      ∀ f : E3 → E3, (∀ v ∈ K.vertices, f '' (graphDualCell M L v).space ⊆ W v) →
        Section34CompactExterior K K h
          (section34CompactVertexBallImage (compactDualCutCell M K hKM) f)
          (fun s => h '' convexHull ℝ (s.1 : Set E3)) := by
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let L := restrict K (section34CompactGraphSkeleton K)
  let _ : Finite (Section34CompactSimplexIndex K 4) :=
    finite_section34CompactSimplexIndex ((Set.toFinite M.faces).subset hKM) 4
  choose B hB hBM hAB hBF using
    fun t => exists_compactTetraExteriorBuffer M K hM hKM hKint t
  have hBV (t : Section34CompactSimplexIndex K 4) : B t ⊆ V :=
    (hBM t).trans (interior_subset.trans hMV)
  let W (v : E3) := ⋂ (t : Section34CompactSimplexIndex K 4) (_ : v ∈ t.1),
    interior (h '' B t)
  refine ⟨W, fun v => isOpen_iInter_of_finite fun t =>
    isOpen_iInter_of_finite fun _ => isOpen_interior, ?_, ?_⟩
  · intro v _
    refine subset_iInter fun t => subset_iInter fun hvt => ?_
    rw [interior_image_eq_image_interior hV hh hinj (hBV t)]
    exact image_mono (fun x hx => hAB t (Or.inr (mem_iUnion₂.mpr ⟨v, hvt, hx⟩)))
  · intro f hf
    apply compactExterior_of_ballBuffers K hV hh hinj
      ((space_mono_of_faces_subset hKM).trans hMV) _ B hB hBV
    · intro t
      exact fun x hx => interior_subset (hAB t (Or.inl hx))
    · exact hBF
    · intro t w hwt
      let v := w.1.centroid ℝ id
      have hvK : v ∈ K.vertices := centroid_mem_vertices_compactVertexIndex w
      have hvw : v ∈ w.1 := by
        rw [← singleton_centroid_eq_compactVertexIndex w]
        exact Finset.mem_singleton_self _
      have hvt : v ∈ t.1 :=
        mem_of_mem_convexHull_of_singleton_mem K hvK t.2.1 (hwt hvw)
      change f '' (graphDualCell M L v).space ⊆ h '' B t
      exact (hf v hvK).trans ((iInter_subset_of_subset t
        (iInter_subset_of_subset hvt subset_rfl)).trans interior_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactExteriorNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphRecognition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem mem_interior_subfamily {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {D : ι → Set X} (hD : ∀ i, IsClosed (D i)) {J : Set ι} {x : X}
    (hx : x ∈ interior (⋃ i, D i)) (hforeign : ∀ i ∉ J, x ∉ D i) :
    x ∈ interior (⋃ i ∈ J, D i) := by
  classical
  let F := ⋃ i ∉ J, D i
  have hF : IsClosed F :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hD i
  have hxF : x ∉ F := by
    intro hxF
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
    obtain ⟨hiJ, hxi⟩ := mem_iUnion.mp hi
    exact hforeign i hiJ hxi
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((isOpen_interior.sdiff hF).mem_nhds ⟨hx, hxF⟩) ?_
  rintro y ⟨hy, hyF⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (interior_subset hy)
  by_cases hi : i ∈ J
  · exact mem_iUnion₂.mpr ⟨i, hi, hyi⟩
  · exact (hyF (mem_iUnion₂.mpr ⟨i, hi, hyi⟩)).elim

theorem image_graphSkeleton_inter_convexHull_subset_interior_graphDualCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] [Finite K.faces]
    {f h : E3 → E3} (hf : ContinuousOn f (compactDualNeighborhood M K))
    (hN : f '' compactDualNeighborhood M K ∈ nhdsSet (h '' section34CompactGraphSkeleton K))
    (havoid : ∀ v ∈ K.vertices, ∀ s ∈ K.faces, v ∉ s →
      Disjoint (f '' (graphDualCell M (restrict K (section34CompactGraphSkeleton K)) v).space)
        (h '' convexHull ℝ (s : Set E3))) {s : Finset E3} (hs : s ∈ K.faces) :
    h '' (section34CompactGraphSkeleton K ∩ convexHull ℝ (s : Set E3)) ⊆
      interior (f '' (⋃ v ∈ (s : Set E3),
        (graphDualCell M (restrict K (section34CompactGraphSkeleton K)) v).space)) := by
  classical
  let L := restrict K (section34CompactGraphSkeleton K)
  let D (v : K.vertices) := f '' (graphDualCell M L v).space
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  have hD : ∀ v, IsClosed (D v) := by
    intro v
    let _ : Finite (graphDualCell M L v).faces := (graphDualCell_faces_finite M L v).to_subtype
    exact ((SimplicialComplex.isCompact_geometricSpace _).image_of_continuousOn
      (hf.mono (subset_iUnion₂_of_subset (v : E3) v.2 subset_rfl))).isClosed
  have hDN : (⋃ v, D v) = f '' compactDualNeighborhood M K := by
    simp only [D, ← image_iUnion, iUnion_coe_set, compactDualNeighborhood, L]
  rintro y ⟨x, hx, rfl⟩
  have hxN : h x ∈ interior (⋃ v, D v) := by
    rw [hDN]
    exact subset_interior_iff_mem_nhdsSet.mpr hN ⟨x, hx.1, rfl⟩
  have hxJ := mem_interior_subfamily hD (J := {v : K.vertices | (v : E3) ∈ s}) hxN
    (fun v hv hvD => (Set.disjoint_left.mp (havoid v v.2 s hs hv)) hvD ⟨x, hx.2, rfl⟩)
  apply interior_mono ?_ hxJ
  refine iUnion₂_subset fun v hv => image_mono ?_
  exact subset_iUnion₂_of_subset (v : E3) hv subset_rfl

theorem section34CompactGraphRecognition
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {f h : E3 → E3}
    (hf : ContinuousOn f (compactDualNeighborhood M K))
    (hN : f '' compactDualNeighborhood M K ∈ nhdsSet (h '' section34CompactGraphSkeleton K))
    (havoid : ∀ v ∈ K.vertices, ∀ s ∈ K.faces, v ∉ s →
      Disjoint (f '' (graphDualCell M (restrict K (section34CompactGraphSkeleton K)) v).space)
        (h '' convexHull ℝ (s : Set E3))) :
    (∀ w : Section34CompactVertexIndex K K, h '' (w.1 : Set E3) ⊆
      interior (section34CompactVertexBallImage (compactDualCutCell M K hKM) f w)) ∧
    (∀ (e : Section34CompactEdgeIndex K K) (s : Section34CompactSimplexIndex K 3),
      (section34CompactSplitDiskImage (compactDualCutCell M K hKM) f e ∩
        h '' convexHull ℝ (s.1 : Set E3)).Nonempty → Section34Incident e.1 s.1) ∧
    (∀ (w : Section34CompactVertexIndex K K) (s : Section34CompactSimplexIndex K 3),
      (section34CompactVertexBallImage (compactDualCutCell M K hKM) f w ∩
        h '' convexHull ℝ (s.1 : Set E3)).Nonempty → Section34Incident w.1 s.1) ∧
    (∀ s : Section34CompactSimplexIndex K 3, h '' section34CompactSimplexRim s.1 ⊆
      interior (section34CompactFaceTorus
        (section34CompactVertexBallImage (compactDualCutCell M K hKM) f) s)) := by
  classical
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  have hinc (w : Section34CompactVertexIndex K K) (s : Finset E3) (hs : s ∈ K.faces)
      (hx : (f '' compactDualVertexBall M K w ∩ h '' convexHull ℝ (s : Set E3)).Nonempty) :
      Section34Incident w.1 s := by
    by_contra hnot
    have hv : w.1.centroid ℝ id ∉ s := by
      intro hv
      apply hnot
      rw [Section34Incident, ← singleton_centroid_eq_compactVertexIndex w,
        Finset.coe_singleton, singleton_subset_iff]
      exact subset_convexHull ℝ _ hv
    obtain ⟨x, hx⟩ := hx
    exact (Set.disjoint_left.mp (havoid _ (centroid_mem_vertices_compactVertexIndex w)
      s hs hv)) hx.1 hx.2
  refine ⟨?_, ?_, fun w s => hinc w s.1 s.2.1, ?_⟩
  · intro w
    have hw := image_graphSkeleton_inter_convexHull_subset_interior_graphDualCells
      M K hf hN havoid w.2.1
    have hsrc : (w.1 : Set E3) ⊆
        section34CompactGraphSkeleton K ∩ convexHull ℝ (w.1 : Set E3) :=
      subset_inter ((subset_convexHull ℝ _).trans w.2.2.2) (subset_convexHull ℝ _)
    have hout := (image_mono hsrc).trans hw
    have hset : (w.1 : Set E3) = {w.1.centroid ℝ id} := by
      simpa only [Finset.coe_singleton] using
        congrArg (fun t : Finset E3 => (t : Set E3))
          (singleton_centroid_eq_compactVertexIndex w).symm
    simpa only [hset, biUnion_singleton, compactDualVertexBall, section34CompactVertexBallImage,
      compactDualCutCell] using hout
  · intro e s hx
    obtain ⟨w, w', -, he, hD⟩ := compactDualSplitDisk_eq_inter_vertexBalls M K hKM e
    obtain ⟨x, hxD, hxs⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hxD
    change z ∈ compactDualSplitDisk M K hKM e at hz
    rw [hD] at hz
    have hw := hinc w s.1 s.2.1 ⟨f z, ⟨z, hz.1, rfl⟩, hxs⟩
    have hw' := hinc w' s.1 s.2.1 ⟨f z, ⟨z, hz.2, rfl⟩, hxs⟩
    change (e.1 : Set E3) ⊆ convexHull ℝ (s.1 : Set E3)
    rw [he]
    exact union_subset hw hw'
  · intro s
    rw [section34CompactFaceTorus_compactDual_eq M K hKM f s]
    exact (image_mono (subset_inter
      (section34CompactSimplexRim_subset_graphSkeleton s.2.1 s.2.2.le)
      (section34CompactSimplexRim_subset s.1))).trans
        (image_graphSkeleton_inter_convexHull_subset_interior_graphDualCells
          M K hf hN havoid s.2.1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphRecognition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCarriers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem dist_le_two_mul_of_forall_mem_Icc {c y : E3} {r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ i, y i ∈ Icc (c i - r) (c i + r)) : dist y c ≤ 2 * r := by
  rw [EuclideanSpace.dist_eq]
  have hi : ∀ i, dist (y i) (c i) ^ 2 ≤ r ^ 2 := fun i => by
    rw [Real.dist_eq, sq_abs]
    exact sq_le_sq' (by linarith [(hy i).1]) (by linarith [(hy i).2])
  have hsum : ∑ i, dist (y i) (c i) ^ 2 ≤ (2 * r) ^ 2 := by
    calc ∑ i, dist (y i) (c i) ^ 2 ≤ ∑ _i : Fin 3, r ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = 3 * r ^ 2 := by simp
      _ ≤ (2 * r) ^ 2 := by nlinarith
  calc √(∑ i, dist (y i) (c i) ^ 2) ≤ √((2 * r) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * r := Real.sqrt_sq (by linarith)

theorem exists_isPLCellOn_frontier_subset_interior_of_diam_lt {S : Set E3}
    (hS : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) (hdiam : Metric.diam S < ε / 4) :
    ∃ H : Set E3, IsPLCellOn 3 H (frontier H) ∧ S ⊆ interior H ∧
      ∀ y ∈ H, ∀ z ∈ H, dist y z < ε := by
  obtain ⟨c, r, hr, hrε, hSc⟩ : ∃ (c : E3) (r : ℝ), 0 < r ∧ r < ε / 4 ∧
      S ⊆ Metric.ball c r := by
    rcases S.eq_empty_or_nonempty with hSe | ⟨c, hc⟩
    · exact ⟨0, ε / 8, by positivity, by linarith, by rw [hSe]; exact empty_subset _⟩
    · have hd := Metric.diam_nonneg (s := S)
      refine ⟨c, (Metric.diam S + ε / 4) / 2, by linarith, by linarith, fun x hx => ?_⟩
      rw [Metric.mem_ball]
      calc dist x c ≤ Metric.diam S := Metric.dist_le_diam_of_mem hS hx hc
        _ < (Metric.diam S + ε / 4) / 2 := by linarith
  set H : Set E3 := ⋂ i : Fin 3, euclideanCoord i ⁻¹' Icc (c i - r) (c i + r) with hHdef
  have hmem : ∀ y : E3, y ∈ H ↔ ∀ i, y i ∈ Icc (c i - r) (c i + r) := by
    intro y
    simp only [hHdef, mem_iInter, mem_preimage, euclideanCoord_apply]
  have hball : Metric.ball c r ⊆ H := by
    intro y hy
    rw [hmem]
    intro i
    have h1 := (PiLp.dist_apply_le y c i).trans_lt (Metric.mem_ball.mp hy)
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hclosed : IsClosed H := isClosed_iInter fun i =>
    isClosed_Icc.preimage (euclideanCoord i).continuous_of_finiteDimensional
  have hbdd : Bornology.IsBounded H := by
    refine (Metric.isBounded_closedBall (x := c) (r := 2 * r)).subset fun y hy => ?_
    exact Metric.mem_closedBall.mpr (dist_le_two_mul_of_forall_mem_Icc hr.le ((hmem y).mp hy))
  have hcpt : IsCompact H := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hpoly : IsHPolytope H := isHPolytope_of_coordBox hcpt (fun i => c i - r)
    (fun i => c i + r) (by ext y; exact hmem y)
  have hint : Metric.ball c r ⊆ interior H := interior_maximal hball Metric.isOpen_ball
  have hball3 : IsPLBall 3 H := by
    have h := hpoly.isPLBall ⟨c, hint (Metric.mem_ball_self hr)⟩
    rwa [finrank_euclideanSpace_fin] at h
  refine ⟨H, hball3.isPLCellOn_frontier, hSc.trans hint, fun y hy z hz => ?_⟩
  have h1 := dist_le_two_mul_of_forall_mem_Icc hr.le ((hmem y).mp hy)
  have h2 := dist_le_two_mul_of_forall_mem_Icc hr.le ((hmem z).mp hz)
  calc dist y z ≤ dist y c + dist z c := dist_triangle_right y z c
    _ < ε := by linarith

theorem exists_section34CompactCarrierControl (K : Geometry.SimplicialComplex ℝ E3)
    {h : E3 → E3} {ε : ℝ} (hε : 0 < ε) {X : Finset E3 → Set E3}
    (hX : ∀ t ∈ K.faces, h '' section34CompactCarrierSupport K t ⊆ X t)
    (hXb : ∀ t ∈ K.faces, Bornology.IsBounded (X t))
    (hXd : ∀ t ∈ K.faces, Metric.diam (X t) < ε / 4) :
    ∃ H : Finset E3 → Set E3, Section34CompactCarrierControl K h ε H ∧
      ∀ t ∈ K.faces, X t ⊆ interior (H t) := by
  have hex : ∀ t : Finset E3, ∃ Ht : Set E3, t ∈ K.faces →
      IsPLCellOn 3 Ht (frontier Ht) ∧ X t ⊆ interior Ht ∧ ∀ y ∈ Ht, ∀ z ∈ Ht, dist y z < ε := by
    intro t
    by_cases ht : t ∈ K.faces
    · obtain ⟨Ht, hHt⟩ := exists_isPLCellOn_frontier_subset_interior_of_diam_lt (hXb t ht) hε
        (hXd t ht)
      exact ⟨Ht, fun _ => hHt⟩
    · exact ⟨∅, fun h' => absurd h' ht⟩
  choose H hH using hex
  exact ⟨H, ⟨fun t ht => (hX t ht).trans (hH t ht).2.1, fun t ht => (hH t ht).2.2,
    fun t ht => (hH t ht).1⟩, fun t ht => (hH t ht).2.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphCarriers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace F]

theorem dist_image_lt_of_mem_closedStar {M : Geometry.SimplicialComplex ℝ E}
    {h : E → F} {δ η : ℝ}
    (hmesh : ∀ s ∈ M.faces, Metric.diam (convexHull ℝ (s : Set E)) < δ)
    (hclose : ∀ x ∈ M.space, ∀ y ∈ M.space, dist x y < δ → dist (h x) (h y) < η)
    {v x : E} (hx : x ∈ closedStar M v) : dist (h x) (h v) < η := by
  obtain ⟨s, ⟨hs, hvs⟩, hxs⟩ := mem_iUnion₂.mp hx
  exact hclose x (M.convexHull_subset_space hs hxs) v
    (M.convexHull_subset_space hs hvs)
    ((Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      hxs hvs).trans_lt (hmesh s hs))

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_compactGraphCarriers
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {h : E3 → E3} (hh : ContinuousOn h M.space)
    {ε : ℝ} (hε : 0 < ε)
    (hstar : ∀ v ∈ K.vertices, ∀ x ∈ closedStar M v, dist (h x) (h v) < ε / 100) :
    ∃ H : Finset E3 → Set E3, Section34CompactCarrierControl K h ε H ∧
      ∀ t ∈ K.faces, ∀ v ∈ t,
        h '' (graphDualCell M (restrict K (section34CompactGraphSkeleton K)) v).space ⊆
          interior (H t) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  let X : Finset E3 → Set E3 := fun t => h '' ⋃ v ∈ (t : Set E3), closedStar M v
  have hXM (t : Finset E3) : (⋃ v ∈ (t : Set E3), closedStar M v) ⊆ M.space :=
    iUnion₂_subset fun v _ => closedStar_subset_space M v
  have hXb (t : Finset E3) : Bornology.IsBounded (X t) :=
    ((SimplicialComplex.isCompact_geometricSpace M).image_of_continuousOn hh).isBounded.subset
      (image_mono (hXM t))
  have hvK {t : Finset E3} (ht : t ∈ K.faces) {v : E3} (hv : v ∈ t) : v ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hXd (t : Finset E3) (ht : t ∈ K.faces) : Metric.diam (X t) < ε / 4 := by
    obtain ⟨c, hc⟩ := K.nonempty_of_mem_faces ht
    have hrad : ∀ y ∈ X t, dist y (h c) < ε / 50 := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      have hcv : v ∈ closedStar M c := mem_iUnion₂.mpr
        ⟨t, ⟨hKM ht, subset_convexHull ℝ _ hc⟩, subset_convexHull ℝ _ hv⟩
      have h1 := hstar v (hvK ht hv) x hxv
      have h2 := hstar c (hvK ht hc) v hcv
      exact (dist_triangle (h x) (h v) (h c)).trans_lt (by linarith)
    have hdiam : Metric.diam (X t) ≤ ε / 25 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz =>
        (dist_triangle_right y z (h c)).trans (by linarith [hrad y hy, hrad z hz])
    exact hdiam.trans_lt (by linarith)
  have hsupport (t : Finset E3) (_ht : t ∈ K.faces) :
      h '' section34CompactCarrierSupport K t ⊆ X t := by
    apply image_mono
    rintro x hx
    obtain ⟨v, hvt, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨v, hvt, mem_iUnion₂.mpr
      ⟨s, ⟨hKM hs.1, subset_convexHull ℝ _ hs.2⟩, hxs⟩⟩
  obtain ⟨H, hH, hXH⟩ := exists_section34CompactCarrierControl K hε hsupport
    (fun t _ => hXb t) hXd
  refine ⟨H, hH, fun t ht v hv => (image_mono ?_).trans (hXH t ht)⟩
  exact (graphDualCell_space_subset_closedStar M _ v).trans
    ((closedStar_subset_of_isSubdivision (barycentricSubdivision_isSubdivision M) v).trans
      (subset_iUnion₂_of_subset v hv subset_rfl))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphNeighborhoods.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_compactGraphNeighborhoods
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {h : E3 → E3} (hh : ContinuousOn h M.space)
    (hinj : InjOn h M.space) {ε : ℝ} (hε : 0 < ε)
    (hstar : ∀ v ∈ K.vertices, ∀ x ∈ closedStar M v, dist (h x) (h v) < ε / 100) :
    let L := restrict K (section34CompactGraphSkeleton K)
    ∃ (H : Finset E3 → Set E3) (W : E3 → Set E3),
      Section34CompactCarrierControl K h ε H ∧
      (∀ t ∈ K.faces, ∀ v ∈ t, h '' (graphDualCell M L v).space ⊆ interior (H t)) ∧
      (∀ v, IsOpen (W v)) ∧
      (∀ v ∈ K.vertices, h '' (graphDualCell M L v).space ⊆ W v) ∧
      (∀ v, W v ⊆ Metric.ball (h v) (ε / 50)) ∧
      (∀ v, ∀ t ∈ K.faces, v ∈ t → W v ⊆ interior (H t)) ∧
      (∀ v, ∀ t ∈ K.faces, v ∉ t → Disjoint (W v) (h '' convexHull ℝ (t : Set E3))) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let L := restrict K (section34CompactGraphSkeleton K)
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  obtain ⟨H, hH, hHC⟩ := exists_compactGraphCarriers M K hKM hh hε hstar
  let W (v : E3) := Metric.ball (h v) (ε / 50) ∩
    ⋂ t : K.faces, if v ∈ t.1 then interior (H t.1)
      else (h '' convexHull ℝ (t.1 : Set E3))ᶜ
  have hWopen (v : E3) : IsOpen (W v) := by
    refine Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun t => ?_)
    split_ifs
    · exact isOpen_interior
    · exact ((t.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (hh.mono (M.convexHull_subset_space (hKM t.2)))).isClosed.isOpen_compl
  have hCW (v : E3) (hv : v ∈ K.vertices) : h '' (graphDualCell M L v).space ⊆ W v := by
    rintro y ⟨x, hx, rfl⟩
    have hxM : x ∈ M.space :=
      derivedNeighborhood_space_subset M L (graphDualCell_space_subset M L v hx)
    refine ⟨?_, mem_iInter.mpr fun t => ?_⟩
    · have hxstar := (closedStar_subset_of_isSubdivision
        (barycentricSubdivision_isSubdivision M) v) (graphDualCell_space_subset_closedStar M L v hx)
      exact Metric.mem_ball.mpr ((hstar v hv x hxstar).trans (by linarith))
    · split_ifs with hvt
      · exact hHC t.1 t.2 v hvt (mem_image_of_mem h hx)
      · rintro ⟨z, hz, hzx⟩
        have hzx' : z = x := hinj (M.convexHull_subset_space (hKM t.2) hz) hxM hzx
        have hempty := graphDualCell_space_inter_convexHull_eq_empty L (hKM hv)
          (hKM t.2) hvt
        exact (eq_empty_iff_forall_notMem.mp hempty) x ⟨hx, hzx' ▸ hz⟩
  refine ⟨H, W, hH, hHC, hWopen, hCW, fun _ => inter_subset_left, ?_, ?_⟩
  · intro v t ht hvt x hx
    have htmem := mem_iInter.mp hx.2 ⟨t, ht⟩
    simpa only [ite_eq_left hvt] using htmem
  · intro v t ht hvt
    refine disjoint_left.mpr fun x hx hxt => ?_
    have htmem := mem_iInter.mp hx.2 ⟨t, ht⟩
    simp only [ite_eq_right hvt, mem_compl_iff] at htmem
    exact htmem hxt

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCutAndGraph.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {env : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

theorem exists_compactCutAndGraph (h331 : Moise331OnTube) (hC : IsPLBall 3 C) (hV : IsOpen V)
    (hCV : C ⊆ V) (hh : Topology.IsEmbedding (V.domRestrict h)) (hε : 0 < ε) :
    ∃ (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
      (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Section34CompactCutFrame C K K' src srcBd ∧ Section34CompactCarrierControl K h ε H ∧
        Section34CompactGraphFrame V h ε K K' src H f₁ := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  have hcont : ContinuousOn h V := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h V := fun x hx y hy hxy =>
    congrArg Subtype.val (hh.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  obtain ⟨B, hB, hCB, hBV⟩ := hC.exists_isPLBall_subset_interior_of_isOpen hV hCV
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((IsPLBall.isPolyhedron hB).isCompact.uniformContinuousOn_of_continuous
      (hcont.mono hBV)) (ε / 100) (by positivity)
  have hBemb : IsEmbedding ((interior B).domRestrict h) :=
    hh.comp (IsEmbedding.inclusion (interior_subset.trans hBV))
  obtain ⟨M, hMfin, hM, hMB, hCM, hKC, hmesh, happ⟩ :=
    exists_compactGraphApproximation h331 hC isOpen_interior hCB hBemb hδ
  let _ : Finite M.faces := hMfin.to_subtype
  let K := restrict M C
  let L := restrict K (section34CompactGraphSkeleton K)
  have hKM : K.faces ⊆ M.faces := restrict_faces_subset M C
  let _ : Finite K.faces := (hMfin.subset hKM).to_subtype
  let _ : Finite (Section34CompactSimplexIndex K 3) :=
    finite_section34CompactSimplexIndex (hMfin.subset hKM) 3
  have hKspace : K.space = C := hKC
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    (show IsPLBall 3 K.space from hKspace.symm ▸ hC).isCombinatorialManifoldWithBoundary
  have hKint : K.space ⊆ interior M.space := hKspace.symm ▸ hCM
  have hMV : M.space ⊆ V := hMB.trans (interior_subset.trans hBV)
  have hstar : ∀ v ∈ K.vertices, ∀ x ∈ closedStar M v, dist (h x) (h v) < ε / 100 := by
    intro v _ x hx
    exact dist_image_lt_of_mem_closedStar hmesh
      (fun x hx y hy hxy => hclose x (interior_subset (hMB hx))
        y (interior_subset (hMB hy)) hxy) hx
  obtain ⟨H, W₀, hH, hHC, hW₀open, hCW₀, hW₀small, hW₀H, hW₀avoid⟩ :=
    exists_compactGraphNeighborhoods M K hKM (hcont.mono hMV) (hinj.mono hMV) hε hstar
  obtain ⟨W₁, hW₁open, hCW₁, hW₁exterior⟩ :=
    exists_compactExteriorNeighborhoods M K hM hKM hKint hV hMV hcont hinj
  obtain ⟨P, hPM, -, Φ, hΦ, W₂, hW₂open, hCW₂, hW₂P⟩ :=
    exists_compactRimNeighborhoods M K hM hKM hKint hV hMV hcont hinj
  let W (v : E3) := W₀ v ∩ W₁ v ∩ W₂ v
  have hCW (v : E3) (hv : v ∈ K.vertices) : W v ∈ nhdsSet (h '' (graphDualCell M L v).space) :=
    ((hW₀open v).inter (hW₁open v) |>.inter (hW₂open v)).mem_nhdsSet.mpr
      (fun x hx => ⟨⟨hCW₀ v hv hx, hCW₁ v hv hx⟩, hCW₂ v hv hx⟩)
  obtain ⟨f₁, hf₁, hf₁N, hf₁W⟩ := happ W hCW
  have hf₁W₀ (v : E3) (hv : v ∈ K.vertices) :
      f₁ '' (graphDualCell M L v).space ⊆ W₀ v :=
    (hf₁W v hv).trans (inter_subset_left.trans inter_subset_left)
  have hf₁W₁ (v : E3) (hv : v ∈ K.vertices) :
      f₁ '' (graphDualCell M L v).space ⊆ W₁ v :=
    (hf₁W v hv).trans (inter_subset_left.trans inter_subset_right)
  have hf₁W₂ (v : E3) (hv : v ∈ K.vertices) :
      f₁ '' (graphDualCell M L v).space ⊆ W₂ v :=
    (hf₁W v hv).trans inter_subset_right
  have havoid : ∀ v ∈ K.vertices, ∀ t ∈ K.faces, v ∉ t →
      Disjoint (f₁ '' (graphDualCell M L v).space) (h '' convexHull ℝ (t : Set E3)) :=
    fun v hv t ht hvt => (hW₀avoid v t ht hvt).mono_left (hf₁W₀ v hv)
  obtain ⟨hvertex, hsplit, hincident, hrim⟩ :=
    section34CompactGraphRecognition M K hKM
      hf₁.2.1.continuousOn hf₁N havoid
  have hcut := section34CompactCutFrame_compactDual M K hKM hM hK hKint
  have hN : compactDualNeighborhood M K =
      section34CompactCutNeighborhood (compactDualCutCell M K hKM) :=
    compactDualNeighborhood_eq_cutNeighborhood M K hKM
  refine ⟨K, K, compactDualCutCell M K hKM, compactDualCutBoundary M K hKM, H, f₁,
    hKspace ▸ hcut, hH, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, hvertex, hsplit, hincident, hrim, ?_, ?_, hW₁exterior f₁ hf₁W₁⟩
  · rw [← hN]
    refine iUnion₂_subset fun v _ => ?_
    exact ((graphDualCell_space_subset M L v).trans
      (derivedNeighborhood_space_subset M L)).trans hMV
  · rwa [← hN]
  · rwa [← hN]
  · rw [← hN]
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    have h1 := Metric.mem_ball.mp (hW₀small v (hf₁W₀ v hv (mem_image_of_mem f₁ hxv)))
    have h2 := hstar v hv x ((closedStar_subset_of_isSubdivision
      (barycentricSubdivision_isSubdivision M) v) (graphDualCell_space_subset_closedStar M L v hxv))
    exact (dist_triangle_right (f₁ x) (h x) (h v)).trans_lt (by linarith)
  · intro s
    have hTP : section34CompactFaceTorus
        (section34CompactVertexBallImage (compactDualCutCell M K hKM) f₁) s ⊆
          interior (h '' P s) := by
      rw [section34CompactFaceTorus_compactDual_eq M K hKM f₁ s]
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      have hvK : v ∈ K.vertices := K.down_closed s.2.1
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      exact hW₂P s v hv (hf₁W₂ v hvK (mem_image_of_mem f₁ hxv))
    obtain ⟨S₁, S₂, hS₁, hS₂, hS₁T, hTS₂, hshell, hspine⟩ :=
      exists_toroidalShell_sandwich_of_marked_product_image hh
        ((hPM s).trans (interior_subset.trans hMV)) (Φ s) (hΦ s) (hrim s) hTP
    exact ⟨S₁, S₂, hS₁, hS₂,
      isCombinatorialSolidTorus_compactFaceTorus_of_cycle M K hM hKM hf₁ s,
      hS₁T, hTS₂, hshell, hspine⟩
  · intro w t ht hwt
    let v := w.1.centroid ℝ id
    have hvK : v ∈ K.vertices := centroid_mem_vertices_compactVertexIndex w
    have hvw : v ∈ w.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      exact Finset.mem_singleton_self _
    have hvt : v ∈ t := mem_of_mem_convexHull_of_singleton_mem K hvK ht (hwt hvw)
    exact union_subset (hHC t ht v hvt) ((hf₁W₀ v hvK).trans (hW₀H v t ht hvt))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCutAndGraph.lean ======
