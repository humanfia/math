-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfaceFillingGraphExtension.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BorderedPolygonNotCharted

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set
variable {X ι : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.mem_frontier_of_component_closure, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/ComplementComponents.lean:10-16, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set | variable {X ι : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
omit [LocallyConnectedSpace X] in
/-- A limit point of a complementary component that lies in the closed core lies on
the frontier of that core. -/
theorem mem_frontier_of_component_closure {K : Set X} (_hK : IsClosed K)
    {x z : X} (hz : z ∈ closure (connectedComponentIn Kᶜ x)) (hzK : z ∈ K) :
    z ∈ frontier K := by
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hzK, closure_mono (connectedComponentIn_subset Kᶜ x) hz⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set Topology
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.isOpenMap_of_surface_injective, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/OpenEmbedding.lean:13-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Topology | variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
/-- A continuous injection between topological surfaces is open. -/
theorem isOpenMap_of_surface_injective (f : M → N) (hf : Continuous f)
    (hi : Function.Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (f x)
  let V := U ∩ f ⁻¹' c.source
  have hV : IsOpen V := hU.inter (c.open_source.preimage hf)
  have hxV : x ∈ V := ⟨hx, mem_chart_source _ _⟩
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := ChartedSpace.comp (EuclideanSpace ℝ (Fin 2)) M V
  let g : V → EuclideanSpace ℝ (Fin 2) := fun y => c (f y.val)
  have hgc : Continuous g :=
    c.continuousOn.comp_continuous (hf.comp continuous_subtype_val) (fun y => y.property.2)
  have hgi : Function.Injective g := by
    intro y z hyz
    exact Subtype.ext (hi (c.injOn y.property.2 z.property.2 hyz))
  have hgo : IsOpen (range g) :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BorderedPolygonNotCharted.isOpen_range_plane_charted g hgc hgi
  have hgt : range g ⊆ c.target := by
    rintro _ ⟨y, rfl⟩
    exact c.map_source y.property.2
  refine ⟨c.symm '' range g, ?_, c.isOpen_image_symm_of_subset_target hgo hgt, ?_⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y.val, y.property.1, (c.left_inv y.property.2).symm⟩
  · exact ⟨g ⟨x, hxV⟩, mem_range_self _, c.left_inv hxV.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.isOpenEmbedding_of_surface_injective, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/OpenEmbedding.lean:42-45, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Topology | variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
theorem isOpenEmbedding_of_surface_injective (f : M → N) (hf : Continuous f)
    (hi : Function.Injective f) : IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi
    (isOpenMap_of_surface_injective f hf hi)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set Metric Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.embedded_disk_mem_interior_iff, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskBoundary.lean:11-64, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, DiskBoundary.lean,
--     commit 99246c2, shared by the 2026-10-15 00:14 post.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology
/-- A disk embedding into a surface carries exactly the interior disk points
to the interior of its image. -/
theorem embedded_disk_mem_interior_iff
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (d : C((closedBall (0 : ℂ) 1), X)) (hd : Function.Injective d)
    (z : (closedBall (0 : ℂ) 1)) :
    d z ∈ interior (range d) ↔ ‖(z : ℂ)‖ < 1 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.chartedSpace
  constructor
  · intro hz
    let U : Set X := interior (range d)
    let : Nonempty U := ⟨⟨d z, hz⟩⟩
    have hU : IsOpen U := isOpen_interior
    let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin 2)) X U
    let emb := d.continuous.isClosedEmbedding hd
    let e := emb.isEmbedding.toHomeomorph
    let f : C(U, ℂ) :=
      ⟨fun x => (e.symm ⟨x.val, interior_subset x.property⟩).val,
        continuous_subtype_val.comp (e.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))⟩
    have hi : Function.Injective f := by
      intro a b h
      exact Subtype.ext (congrArg (fun t : range d => t.val) (e.symm.injective (Subtype.ext h)))
    have ho := (isOpenEmbedding_of_surface_injective f f.continuous hi).isOpen_range
    have hs : range f ⊆ closedBall (0 : ℂ) 1 := by
      rintro _ ⟨a, rfl⟩
      exact (e.symm ⟨a.val, interior_subset a.property⟩).property
    have hm : (z : ℂ) ∈ range f := by
      refine ⟨⟨d z, hz⟩, ?_⟩
      change (e.symm ⟨d z, _⟩).val = z.val
      simp [e]
    have hb := interior_maximal hs ho hm
    simpa only [interior_closedBall' (0 : ℂ) 1, mem_ball_zero_iff] using hb
  · intro hz
    let B := ball (0 : ℂ) 1
    have hB : IsOpen B := isOpen_ball
    let := hB.isOpenEmbedding_subtypeVal.singletonChartedSpace
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin 2)) ℂ B
    let inc : C(B, (closedBall (0 : ℂ) 1)) :=
      ⟨fun x => ⟨x.val, ball_subset_closedBall x.property⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hi : Function.Injective (d.comp inc) := by
      intro a b h
      exact Subtype.ext (congrArg (fun t : closedBall (0 : ℂ) 1 => t.val) (hd h))
    have ho := (isOpenEmbedding_of_surface_injective (d.comp inc) (d.comp inc).continuous hi).isOpen_range
    apply interior_maximal (show range (d.comp inc) ⊆ range d from ?_) ho
    · exact ⟨⟨z.val, mem_ball_zero_iff.mpr hz⟩, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨inc a, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.embedded_disk_boundary_eq_frontier, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskBoundary.lean:66-82, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, DiskBoundary.lean,
--     commit 99246c2, shared by the 2026-10-15 00:14 post.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology
/-- The boundary of an embedded closed disk is its ambient frontier. -/
theorem embedded_disk_boundary_eq_frontier
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (d : C((closedBall (0 : ℂ) 1), X)) (hd : Function.Injective d) :
    d '' {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1} = frontier (range d) := by
  rw [(isCompact_range d.continuous).isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rw [embedded_disk_mem_interior_iff d hd z]
    exact not_lt_of_ge (le_of_eq hz.symm)
  · rintro ⟨⟨z, rfl⟩, hz⟩
    refine ⟨z, ?_, rfl⟩
    rw [embedded_disk_mem_interior_iff d hd z, not_lt] at hz
    exact le_antisymm (mem_closedBall_zero_iff.mp z.property) hz

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.Plane, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/Trimming.lean:9-9, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric
abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.Disk, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/Trimming.lean:10-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric
abbrev Disk := closedBall (0 : Plane) 1

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set Metric Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.isConnected_open_annulus, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/AnnularCollars.lean:7-42, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology
/-- Every nonempty open annulus inside the standard disk is connected. -/
theorem isConnected_open_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsConnected {z : Disk | a < ‖(z : Plane)‖ ∧ ‖(z : Plane)‖ < b} := by
  have hs : IsConnected (sphere (0 : Plane) 1) := isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) 0 (by norm_num)
  let := isConnected_iff_connectedSpace.mp hs
  let := isConnected_iff_connectedSpace.mp (isConnected_Ioo hab)
  let F : sphere (0 : Plane) 1 × Ioo a b → Disk := fun p =>
    ⟨p.2.val • p.1.val, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ha.trans_lt p.2.property.1),
        mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
      exact p.2.property.2.le.trans hb⟩
  have hF : Continuous F := by fun_prop
  have hnorm (p : sphere (0 : Plane) 1 × Ioo a b) : ‖(F p : Plane)‖ = p.2.val := by
    dsimp [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans_lt p.2.property.1),
      mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
  have heq : range F = {z : Disk | a < ‖(z : Plane)‖ ∧ ‖(z : Plane)‖ < b} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      change a < ‖(F p : Plane)‖ ∧ ‖(F p : Plane)‖ < b
      rw [hnorm]
      exact p.2.property
    · intro hz
      have hpos : 0 < ‖(z : Plane)‖ := ha.trans_lt hz.1
      let s : sphere (0 : Plane) 1 := ⟨‖(z : Plane)‖⁻¹ • z.val, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
      let t : Ioo a b := ⟨‖(z : Plane)‖, hz⟩
      refine ⟨(s, t), Subtype.ext ?_⟩
      dsimp [F, s, t]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [← heq]
  exact isConnected_range hF

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set Metric Topology
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.innerClosed, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskGeometry.lean:10-12, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] {n : ℕ}
/-- The smaller closed disk inside an original face. -/
def innerClosed (d : Fin n → C(Disk, X)) (r : Fin n → ℝ) (i : Fin n) : Set X :=
  d i '' {z : Disk | ‖(z : Plane)‖ ≤ r i}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.innerOpen, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskGeometry.lean:14-16, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] {n : ℕ}
/-- The smaller open disk inside an original face. -/
def innerOpen (d : Fin n → C(Disk, X)) (r : Fin n → ℝ) (i : Fin n) : Set X :=
  d i '' {z : Disk | ‖(z : Plane)‖ < r i}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.isCompact_innerClosed, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskGeometry.lean:18-21, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] {n : ℕ}
theorem isCompact_innerClosed (d : Fin n → C(Disk, X)) (r : Fin n → ℝ) (i : Fin n) :
    IsCompact (innerClosed d r i) :=
  ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact).image
    (d i).continuous

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
section

open Set Metric Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.isOpen_innerOpen, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskTopology.lean:11-35, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}
omit [T2Space X] in
/-- An embedded open subdisk is open in the surface. -/
theorem isOpen_innerOpen (d : Fin n → C(Disk, X))
    (hinj : ∀ i, Function.Injective (d i))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (i : Fin n) :
    IsOpen (innerOpen d r i) := by
  let A := ball (0 : Plane) (r i)
  let : Nonempty A := ⟨⟨0, mem_ball_self (hr i).1⟩⟩
  let := (isOpen_ball : IsOpen A).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let g : A → Disk := fun z =>
    ⟨z.val, mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp z.property).le.trans (hr i).2)⟩
  have hgc : Continuous g := continuous_subtype_val.subtype_mk _
  have hgi : Function.Injective g := by
    intro z w h
    exact Subtype.ext (congrArg (fun z : Disk => z.val) h)
  have ho := (isOpenMap_of_surface_injective (d i ∘ g)
    ((d i).continuous.comp hgc) ((hinj i).comp hgi)).isOpen_range
  have heq : range (d i ∘ g) = innerOpen d r i := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, mem_ball_zero_iff.mp z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.val, mem_ball_zero_iff.mpr hz⟩, rfl⟩
  rwa [heq] at ho

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.closure_disk_norm_lt, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskTopology.lean:37-51, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}
/-- Closure of an open subdisk in the standard closed disk. -/
theorem closure_disk_norm_lt {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    closure {z : Disk | ‖(z : Plane)‖ < r} = {z : Disk | ‖(z : Plane)‖ ≤ r} := by
  have himage : (Subtype.val : Disk → Plane) '' {z : Disk | ‖(z : Plane)‖ < r} =
      ball (0 : Plane) r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.mpr hw
    · intro hz
      have hz' := mem_ball_zero_iff.mp hz
      exact ⟨⟨z, mem_closedBall_zero_iff.mpr (hz'.le.trans hr1)⟩, hz', rfl⟩
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himage, closure_ball _ hr.ne']
  ext z
  exact mem_closedBall_zero_iff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.closure_innerOpen, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskTopology.lean:54-60, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}
omit [ChartedSpace Plane X] in
theorem closure_innerOpen (d : Fin n → C(Disk, X)) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (i : Fin n) :
    closure (innerOpen d r i) = innerClosed d r i := by
  change closure (d i '' {z : Disk | ‖(z : Plane)‖ < r i}) = _
  rw [(d i).continuous.isClosedMap.closure_image_eq_of_continuous (d i).continuous,
    closure_disk_norm_lt (hr i).1 (hr i).2]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.norm_lt_of_mem_interior_innerClosed, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskTopology.lean:62-98, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}
/-- Invariance of domain for the inverse disk coordinates detects ambient interior points. -/
theorem norm_lt_of_mem_interior_innerClosed (d : Fin n → C(Disk, X))
    (hinj : ∀ i, Function.Injective (d i)) (r : Fin n → ℝ) (i : Fin n)
    (z : Disk) (hz : d i z ∈ interior (innerClosed d r i)) :
    ‖(z : Plane)‖ < r i := by
  let W := interior (innerClosed d r i)
  have hW : IsOpen W := isOpen_interior
  let : Nonempty W := ⟨⟨d i z, hz⟩⟩
  let := hW.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := ChartedSpace.comp Plane X W
  let H := ((d i).continuous.isClosedEmbedding (hinj i)).isEmbedding.toHomeomorph
  have hsub : W ⊆ range (d i) := interior_subset.trans (image_subset_range _ _)
  let q : W → range (d i) := fun x => ⟨x.val, hsub x.property⟩
  let g : W → Plane := fun x => (H.symm (q x)).val
  have hqc : Continuous q := continuous_subtype_val.subtype_mk _
  have hgc : Continuous g := continuous_subtype_val.comp (H.symm.continuous.comp hqc)
  have hgi : Function.Injective g := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : range (d i) => z.val)
      (H.symm.injective (Subtype.ext h)))
  have ho : IsOpen (range g) :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BorderedPolygonNotCharted.isOpen_range_plane_charted g hgc hgi
  have hvalue (x : W) : d i (H.symm (q x)) = x.val :=
    congrArg Subtype.val (H.apply_symm_apply (q x))
  have hgsub : range g ⊆ closedBall (0 : Plane) (r i) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw, hwe⟩ := interior_subset x.property
    have heq : H.symm (q x) = w := hinj i ((hvalue x).trans hwe.symm)
    change ‖(H.symm (q x) : Plane) - 0‖ ≤ r i
    simpa only [sub_zero, heq] using (show ‖(w : Plane)‖ ≤ r i from hw)
  have hzrange : z.val ∈ range g := by
    refine ⟨⟨d i z, hz⟩, ?_⟩
    exact congrArg Subtype.val (hinj i (hvalue ⟨d i z, hz⟩))
  have hzint : z.val ∈ interior (closedBall (0 : Plane) (r i)) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds hzrange) hgsub)
  rw [interior_closedBall' (0 : Plane) (r i), mem_ball_zero_iff] at hzint
  exact hzint

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.interior_innerClosed, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskTopology.lean:100-110, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}
theorem interior_innerClosed (d : Fin n → C(Disk, X))
    (hinj : ∀ i, Function.Injective (d i))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (i : Fin n) :
    interior (innerClosed d r i) = innerOpen d r i := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, _, rfl⟩ := interior_subset hx
    exact ⟨z, norm_lt_of_mem_interior_innerClosed d hinj r i z hx, rfl⟩
  · apply (isOpen_innerOpen d hinj r hr i).subset_interior_iff.mpr
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, show ‖(z : Plane)‖ ≤ r i from le_of_lt hz, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.frontier_innerClosed, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/DiskTopology.lean:112-124, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension | open Set Metric Topology | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] {n : ℕ}
theorem frontier_innerClosed (d : Fin n → C(Disk, X))
    (hinj : ∀ i, Function.Injective (d i))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (i : Fin n) :
    frontier (innerClosed d r i) = d i '' {z : Disk | ‖(z : Plane)‖ = r i} := by
  rw [(isCompact_innerClosed d r i).isClosed.frontier_eq,
    interior_innerClosed d hinj r hr i]
  change (d i '' {z : Disk | ‖(z : Plane)‖ ≤ r i}) \
    (d i '' {z : Disk | ‖(z : Plane)‖ < r i}) = _
  rw [← image_sdiff (hinj i)]
  congr 1
  ext z
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact (le_antisymm_iff : ‖(z : Plane)‖ = r i ↔ _).symm

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
