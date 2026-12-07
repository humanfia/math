-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CutCoreHalfSpaceModel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedFiniteCappingSmooth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedCappingOrientation.lean, DifferentialGeometry/Topology/Manifold/OrientationFrameDictionary.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedBoundaryOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapTransitionSkeleton
import Submission.DG.Topology.Manifold.SmoothModelTransportSource
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSmoothEmbedding
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreIntrinsicBoundary
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedFiniteCapping
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapBallSmooth
import Submission.DG.Topology.Manifold.ScaledClosedBall
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SphericalTransitionBridge
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CappingReparametrization
import Submission.DG.Topology.Manifold.ClosedBallLinearIsometry
import Submission.DG.Tensor.LinearAlgebra.Orientation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.WorldBridges
import Submission.DG.Topology.Manifold.SmoothOrientationPullback
import Submission.DG.Topology.Manifold.ClosedBallOrientation
import Submission.DG.Topology.Manifold.BallChartAffine
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarDifferential
import Submission.DG.Topology.Manifold.Interval.TangentLift

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CutCoreHalfSpaceModel.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

section TubeSystemSlots

variable {M : Type u} [TopologicalSpace M]

@[instance_reducible]
def TubeSystem.coreChartedSpace (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core] :
    ChartedSpace (EuclideanHalfSpace 3) T.core :=
  euclideanHalfSpaceProdChartedSpace T.core

theorem TubeSystem.isManifold_core_of_euclideanHalfSpaceProd (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    [IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ T.core] :
    letI := T.coreChartedSpace
    IsManifold (𝓡∂ 3) ∞ T.core :=
  euclideanHalfSpaceProd_isManifold T.core

theorem TubeSystem.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    [ChartedSpace ThreeSpace M]
    (h : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (Subtype.val : T.core → M)) :
    letI := T.coreChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : T.core → M) :=
  DifferentialGeometry.Manifold.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd h

theorem TubeSystem.boundary_eq_iUnion_coreBoundarySphere_of_euclideanHalfSpaceProd (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    (h : ((𝓡 2).prod (𝓡∂ 1)).boundary T.core =
      ⋃ b : T.Boundary, Set.range (T.coreBoundarySphere b)) :
    letI := T.coreChartedSpace
    (𝓡∂ 3).boundary T.core = ⋃ b : T.Boundary, Set.range (T.coreBoundarySphere b) :=
  (euclideanHalfSpaceProd_boundary T.core).trans h

theorem TubeSystem.iUnion_range_coreBoundarySphere_eq_empty (T : TubeSystem M) [IsEmpty T.Index] :
    (⋃ b : T.Boundary, Set.range (T.coreBoundarySphere b)) = ∅ := by
  apply Set.iUnion_eq_empty.mpr
  intro b
  exact isEmptyElim b.1

end TubeSystemSlots

section CappingSlot

variable {M : Type u} [TopologicalSpace M] {N : Type u} [TopologicalSpace N]

theorem Capping.isSmoothEmbedding_coreInclusion_of_euclideanHalfSpaceProd {T : TubeSystem M}
    (K : Capping T N) [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    [ChartedSpace ThreeSpace N]
    (h : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ K.coreInclusion) :
    letI := euclideanHalfSpaceProdChartedSpace T.core
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ K.coreInclusion :=
  DifferentialGeometry.Manifold.isSmoothEmbedding_coreInclusion_of_euclideanHalfSpaceProd
    K.coreInclusion h

end CappingSlot

section CutCoreWorld

open DifferentialGeometry.Topology.ThreeManifold.Surgery

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
variable {ι : Type u} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ ThreeSpace = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))

theorem cutCore_isManifold_of_euclideanHalfSpaceProd
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj
    IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
  cutCore_isManifold ThreeModel hdim hδ f hf hdisj hs

theorem cutCore_isManifold_euclideanHalfSpace
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj
    letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
      cutCore_isManifold ThreeModel hdim hδ f hf hdisj hs
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    IsManifold (𝓡∂ 3) ∞ (cutCore f) :=
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel hdim hδ f hf hdisj hs
  euclideanHalfSpaceProd_isManifold (cutCore f)

theorem cutCore_isSmoothEmbedding_subtypeVal_euclideanHalfSpace
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj
    letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
      cutCore_isManifold ThreeModel hdim hδ f hf hdisj hs
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (Subtype.val : cutCore f → M) :=
  @DifferentialGeometry.Manifold.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd M _ _
    (cutCore f)
    (cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj)
    (cutCore_ambientInclusion_isSmoothEmbedding ThreeModel hdim hδ f hf hdisj hs)

theorem cutCore_boundary_eq_iUnion_cuttingSphereAttachment_euclideanHalfSpace
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    (𝓡∂ 3).boundary (cutCore f) =
      ⋃ b : ι × Bool, Set.range (fun y : Sphere 2 =>
        cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) :=
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel hdim hδ f hf hdisj
  letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
  (euclideanHalfSpaceProd_boundary (cutCore f)).trans
    ((cutCore_boundary_eq_cuttingSpheres ThreeModel hdim hδ f hf hdisj hs).trans (by
      ext x
      constructor
      · rintro ⟨⟨b, y⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨b, Set.mem_range_self y⟩
      · intro hx
        obtain ⟨b, y, hy⟩ := Set.mem_iUnion.mp hx
        exact ⟨⟨b, y⟩, hy⟩))

end CutCoreWorld

section StandardNeck

private def sphereTwoPoint : Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

theorem standardNeckTubeSystem_iUnion_range_coreBoundarySphere_nonempty :
    (⋃ b : standardNeckTubeSystem.Boundary,
      Set.range (standardNeckTubeSystem.coreBoundarySphere b)).Nonempty :=
  ⟨standardNeckTubeSystem.coreBoundarySphere (PUnit.unit, false) sphereTwoPoint,
    Set.mem_iUnion.mpr ⟨(PUnit.unit, false), Set.mem_range_self sphereTwoPoint⟩⟩

end StandardNeck

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CutCoreHalfSpaceModel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedFiniteCappingSmooth.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

@[instance_reducible]
def bufferedCutCoreChartedSpace : ChartedSpace (EuclideanHalfSpace 3) (T).core := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
  exact chartedSpaceOfHomeomorph (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj)

include hs in
theorem bufferedCutCore_isManifold :
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    IsManifold (𝓡∂ 3) ∞ (T).core := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel (by simp) hδ f hf hdisj hs
  let : ChartedSpace (EuclideanHalfSpace 3) (cutCore f) := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let : IsManifold (𝓡∂ 3) ∞ (cutCore f) := euclideanHalfSpaceProd_isManifold (cutCore f)
  exact isManifoldOfHomeomorph (𝓡∂ 3) (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj)

def bufferedCutCoreDiffeomorph :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    (T).core ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ cutCore f := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel (by simp) hδ f hf hdisj hs
  letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
  letI : IsManifold (𝓡∂ 3) ∞ (cutCore f) := euclideanHalfSpaceProd_isManifold (cutCore f)
  letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  exact
    { toEquiv := (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) (𝓡∂ 3) ∞ }

include hs in
theorem bufferedCutCore_isSmoothEmbedding :
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (Subtype.val : (T).core → M) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel (by simp) hδ f hf hdisj hs
  let := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  exact isSmoothEmbedding_diffeomorph_precomp (Subtype.val : cutCore f → M)
    (DifferentialGeometry.Manifold.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd
      (cutCore_ambientInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs))
    (bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs)

include hs in
theorem bufferedCutCore_boundary :
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    (𝓡∂ 3).boundary (T).core = ⋃ b : (T).Boundary, range ((T).coreBoundarySphere b) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let D := bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs
  have hb : (𝓡∂ 3).boundary (cutCore f) =
      range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) :=
    (euclideanHalfSpaceProd_boundary (cutCore f)).trans
      (cutCore_boundary_eq_cuttingSpheres ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs)
  rw [← D.preimage_boundary (by simp), hb]
  ext x
  simp only [mem_preimage, mem_range, mem_iUnion]
  constructor
  · rintro ⟨⟨b, y⟩, hy⟩
    refine ⟨b, y, D.injective ?_⟩
    exact (bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y).trans hy
  · rintro ⟨b, y, rfl⟩
    exact ⟨⟨b, y⟩, (bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y).symm⟩

include hs in
theorem Capping.ofBufferedFiniteCaps_coreInclusion_isSmoothEmbedding :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  exact isSmoothEmbedding_diffeomorph_precomp
    (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
    (DifferentialGeometry.Manifold.isSmoothEmbedding_coreInclusion_of_euclideanHalfSpaceProd _
      (finiteCoreInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs))
    (bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs)

include hs in
theorem Capping.ofBufferedFiniteCaps_cap_isSmoothEmbedding (b : ι × Bool) :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI := threeBallChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      ((Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).cap b) := by
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let := threeBallChartedSpace
  let : IsManifold (𝓡∂ 3) ∞ ThreeBall := threeBall_isManifold
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let := closedCellChartedSpaceSucc 2
  let D := threeBallDiffeomorph.symm.trans (closedBallUnitDiffeomorph hL).symm
  have h := isSmoothEmbedding_diffeomorph_precomp
    (fun x : {x : ThreeSpace // ‖x‖ ≤ L} =>
      finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩)
    (finiteCapInclusion_ball_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs b) D
  convert h using 1
  funext x
  rw [Capping.ofBufferedFiniteCaps_cap]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Manifold
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

attribute [local instance] threeBallChartedSpace threeBall_isManifold
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

def threeBallScaleDiffeomorph {L : ℝ} (hL : 0 < L) :
    letI := closedBallChartedSpace hL
    ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ {x : ThreeSpace // ‖x‖ ≤ L} := by
  letI := closedBallChartedSpace hL
  exact threeBallDiffeomorph.symm.trans (closedBallUnitDiffeomorph hL).symm

@[simp] theorem threeBallScaleDiffeomorph_apply {L : ℝ} (hL : 0 < L) (x : ThreeBall) :
    letI := closedBallChartedSpace hL
    (threeBallScaleDiffeomorph hL x).val = L • (x : ThreeSpace) := rfl

@[simp] theorem threeBallScaleDiffeomorph_symm_apply {L : ℝ} (hL : 0 < L)
    (x : {x : ThreeSpace // ‖x‖ ≤ L}) :
    letI := closedBallChartedSpace hL
    ((threeBallScaleDiffeomorph hL).symm x : ThreeSpace) = L⁻¹ • x.val := rfl

theorem mfderiv_threeBallScaleDiffeomorph_coe {L : ℝ} (hL : 0 < L) (x : ThreeBall) :
    letI := closedBallChartedSpace hL
    mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : {x : ThreeSpace // ‖x‖ ≤ L} → ThreeSpace)
        (threeBallScaleDiffeomorph hL x) ∘L
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (threeBallScaleDiffeomorph hL) x =
        L • mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : ThreeBall → ThreeSpace) x := by
  let := closedBallChartedSpace hL
  rw [← mfderiv_comp x
    ((isSmoothEmbedding_closedBall_inclusion hL).contMDiff.mdifferentiableAt (by simp))
    ((threeBallScaleDiffeomorph hL).contMDiff.mdifferentiableAt (by simp))]
  change mfderiv (𝓡∂ 3) ThreeModel (fun y : ThreeBall => L • (y : ThreeSpace)) x = _
  let A : ThreeSpace →L[ℝ] ThreeSpace := L • ContinuousLinearMap.id ℝ ThreeSpace
  change mfderiv (𝓡∂ 3) ThreeModel (A ∘ (Subtype.val : ThreeBall → ThreeSpace)) x = _
  rw [mfderiv_comp x A.mdifferentiableAt
    (isSmoothEmbedding_threeBall_inclusion.contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedFiniteCappingSmooth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedCappingOrientation.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩
attribute [local instance] threeBallChartedSpace threeBall_isManifold

theorem exists_cap_reparametrization_map_orientation
    (o : Orientation ℝ ThreeSpace (Fin 3)) (b : Bool) :
    ∃ (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
      (B : ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2),
      (A = LinearIsometryEquiv.refl ℝ ThreeSpace ∨ A = LinearIsometryEquiv.neg ℝ) ∧
      (∀ x : ThreeBall, (B x : ThreeSpace) = A x) ∧
      (∀ y : Sphere 2, (a y : ThreeSpace) = A y) ∧
      (∀ y : Sphere 2, B (sphereToThreeBall y) = sphereToThreeBall (a y)) ∧
      Orientation.map (Fin 3) A.toLinearEquiv
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
          (if b then (1 : ℝˣ) else -1) • o := by
  classical
  let o₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  let o₁ : Orientation ℝ ThreeSpace (Fin 3) := (if b then (1 : ℝˣ) else -1) • o
  rcases Orientation.eq_or_eq_neg o₀ o₁ (by simp) with heq | heq
  · refine ⟨LinearIsometryEquiv.refl ℝ ThreeSpace, Diffeomorph.refl (𝓡∂ 3) ThreeBall ∞,
      Diffeomorph.refl (𝓡 2) (Sphere 2) ∞, Or.inl rfl,
      (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ?_⟩
    exact heq
  · let B := closedBallLinearIsometryDiffeomorph (𝓡∂ 3) 1
      isSmoothEmbedding_threeBall_inclusion.isImmersion (LinearIsometryEquiv.neg ℝ : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
    refine ⟨LinearIsometryEquiv.neg ℝ, B, sphereAntipodalDiffeomorph (n := 2),
      Or.inr rfl, (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩
    · intro y
      exact closedBallLinearIsometryDiffeomorph_neg_sphere (𝓡∂ 3)
        isSmoothEmbedding_threeBall_inclusion.isImmersion y
    · change Orientation.map (Fin 3) (LinearEquiv.neg ℝ) o₀ = o₁
      rw [Orientation.map_negLinearEquiv_of_odd o₀ (by simp) (by norm_num), heq, neg_neg]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N]

private theorem orientation_map_bool_smul
    (A : ThreeSpace ≃ₗ[ℝ] ThreeSpace) (b : Bool) (o : Orientation ℝ ThreeSpace (Fin 3)) :
    Orientation.map (Fin 3) A ((if b then (1 : ℝˣ) else -1) • o) =
      (if b then (1 : ℝˣ) else -1) • Orientation.map (Fin 3) A o := by
  cases b <;> simp [Module.Ray.neg_units_smul]

theorem cap_positive_of_preserving_orientation
    {L : ℝ} (hL : 0 < L) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    ∀ (j : {x : ThreeSpace // ‖x‖ ≤ L} → N)
      (hj : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ j)
      (oE : Orientation ℝ ThreeSpace (Fin (Module.finrank ℝ ThreeSpace)))
      (oN : SmoothOrientation ThreeModel N)
      (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
      (B : ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall) (b : Bool),
      (∀ x : ThreeBall, (B x : ThreeSpace) = A x) →
      Orientation.map (Fin 3) A.toLinearEquiv
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
          (if b then (1 : ℝˣ) else -1) •
            Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three) oE →
      (∀ y : {x : ThreeSpace // ‖x‖ ≤ L},
        tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) ThreeModel j
          (fun p => bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) ThreeModel j p
            (hj.isImmersion.isImmersionAt p) rfl) y).toLinearEquiv
          ((closedBallSmoothOrientation hL oE).val y) = oN.val (j y)) →
      ∀ x : ThreeBall,
        ∃ hi : Bijective (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : ThreeBall → ThreeSpace) x),
        ∃ hk : Bijective (mfderiv (𝓡∂ 3) ThreeModel (j ∘ threeBallScaleDiffeomorph hL ∘ B) x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
              (Subtype.val : ThreeBall → ThreeSpace) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
                (j ∘ threeBallScaleDiffeomorph hL ∘ B) x).toLinearMap hk))
            ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
              (if b then (1 : ℝˣ) else -1) •
                (TangentOrientationSection.ofSmoothOrientation oN).orientation
                  (j (threeBallScaleDiffeomorph hL (B x))) := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  intro j hj oE oN A B b hB hA hpres x
  let D := B.trans (threeBallScaleDiffeomorph hL)
  let hb := fun y => bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) ThreeModel j y
    (hj.isImmersion.isImmersionAt y) rfl
  have hi := bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) ThreeModel
    (Subtype.val : ThreeBall → ThreeSpace) x
    (isSmoothEmbedding_threeBall_inclusion.isImmersion.isImmersionAt x) rfl
  have hD := (D.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hk : Bijective (mfderiv (𝓡∂ 3) ThreeModel (j ∘ D) x) := by
    rw [mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))]
    exact (hb (D x)).comp hD
  refine ⟨hi, hk, ?_⟩
  let I₀ : ThreeSpace ≃ₗ[ℝ] ThreeSpace :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : ThreeBall → ThreeSpace) x).toLinearMap hi
  let I₁ : ThreeSpace ≃ₗ[ℝ] ThreeSpace := (differentialEquivOfBijective (𝓡∂ 3) ThreeModel
    (Subtype.val : {x : ThreeSpace // ‖x‖ ≤ L} → ThreeSpace)
    (closedBall_inclusion_mfderiv_bijective hL) (D x)).toLinearEquiv
  let J : ThreeSpace ≃ₗ[ℝ] ThreeSpace := (differentialEquivOfBijective (𝓡∂ 3) ThreeModel j hb (D x)).toLinearEquiv
  let D' : ThreeSpace ≃ₗ[ℝ] ThreeSpace := (D.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let K : ThreeSpace ≃ₗ[ℝ] ThreeSpace := LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel (j ∘ D) x).toLinearMap hk
  let C := LinearEquiv.smulOfNeZero ℝ ThreeSpace L hL.ne'
  have hK : K = D'.trans J := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun T => T v)
      (mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp)))
  have hcoord (v : ThreeSpace) : I₁ (D' v) = C (A (I₀ v)) := by
    have hchain := mfderiv_comp x
      ((isSmoothEmbedding_closedBall_inclusion hL).contMDiff.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    let F : ThreeSpace →L[ℝ] ThreeSpace := L • A.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (Subtype.val : {x : ThreeSpace // ‖x‖ ≤ L} → ThreeSpace) ∘ D =
        F ∘ (Subtype.val : ThreeBall → ThreeSpace) := by
      funext y
      change L • (B y : ThreeSpace) = L • A y
      rw [hB]
    rw [heq, mfderiv_comp x F.mdifferentiableAt
      (isSmoothEmbedding_threeBall_inclusion.contMDiff.mdifferentiableAt (by simp)),
      ContinuousLinearMap.mfderiv_eq] at hchain
    exact (congrArg (fun T => T v) hchain).symm
  have hlinear : I₀.symm.trans K = (A.toLinearEquiv.trans C).trans (I₁.symm.trans J) := by
    rw [hK]
    apply LinearEquiv.ext
    intro v
    apply congrArg J
    apply I₁.injective
    change I₁ (D' (I₀.symm v)) = I₁ (I₁.symm (C (A v)))
    rw [hcoord, I₀.apply_symm_apply, I₁.apply_symm_apply]
  have hraw := DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
    finrank_threeSpace_eq_three I₁ J ((closedBallSmoothOrientation hL oE).val (D x))
    (closedBallSmoothOrientation_pushforward hL oE (D x)) (hpres (D x))
  have hfinal : Orientation.map (Fin 3) (I₀.symm.trans K)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      (if b then (1 : ℝˣ) else -1) •
        Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three) (oN.val (j (D x))) := by
    rw [hlinear]
    erw [DifferentialGeometry.orientation_map_trans (A.toLinearEquiv.trans C) (I₁.symm.trans J),
      DifferentialGeometry.orientation_map_trans A.toLinearEquiv C]
    erw [DifferentialGeometry.Topology.OrientationAssembly.orientation_map_smulOfNeZero_tangent
      (M := ThreeSpace) (0 : ThreeSpace) L hL, hA, orientation_map_bool_smul, hraw]
  rw [TangentOrientationSection.ofSmoothOrientation_apply]
  exact hfinal

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "ER" => EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

theorem Capping.ofBufferedFiniteCaps_core_positive_of_preserving_orientation
    (o : SmoothOrientation ThreeModel M) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
    letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
      cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
    letI : ChartedSpace ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    ∀ (oQ : SmoothOrientation ThreeModel Q),
      (∀ p : cutCore f,
        tangentOrientationEquiv (differentialEquivOfBijective ((𝓡 2).prod (𝓡∂ 1)) ThreeModel
          (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
          (finiteCoreInclusion_mfderiv_bijective ThreeModel finrank_threeSpace_eq_three
            hL hδ f hf hdisj hs) p).toLinearEquiv
          ((cutCoreSmoothOrientation ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs o).val p) =
            oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p)) →
      letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
      ∀ x : (T).core,
        ∃ hi : Bijective (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : (T).core → M) x),
        ∃ hj : Bijective (mfderiv (𝓡∂ 3) ThreeModel
            (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective
              (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : (T).core → M) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
                (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x).toLinearMap hj))
            ((TangentOrientationSection.ofSmoothOrientation o).orientation x.val) =
              (TangentOrientationSection.ofSmoothOrientation oQ).orientation
                ((Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let : ChartedSpace ThreeSpace Q :=
    finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  intro oQ hpres
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  let D : (T).core ≃ₘ⟮𝓡∂ 3, ((𝓡 2).prod (𝓡∂ 1))⟯ cutCore f := by
    let := euclideanHalfSpaceProdChartedSpace (cutCore f)
    let : IsManifold (𝓡∂ 3) ∞ (cutCore f) := euclideanHalfSpaceProd_isManifold (cutCore f)
    exact (bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs).trans
      (euclideanHalfSpaceProdDiffeomorph (cutCore f))
  let i : cutCore f → M := Subtype.val
  let j := finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
  let a : (T).core → M := Subtype.val
  let b := (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion
  have ha : i ∘ D = a := rfl
  have hb : j ∘ D = b := rfl
  have his : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ i :=
    (cutCore_ambientInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
      hδ f hf hdisj hs).contMDiff
  have hjs : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ j :=
    (finiteCoreInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj hs).contMDiff
  let hbi := cutCore_ambientInclusion_mfderiv_bijective ThreeModel finrank_threeSpace_eq_three
    hδ f hf hdisj hs
  let hbj := finiteCoreInclusion_mfderiv_bijective ThreeModel finrank_threeSpace_eq_three
    hL hδ f hf hdisj hs
  intro x
  let d : ThreeSpace ≃L[ℝ] ER := D.mfderivToContinuousLinearEquiv (by simp) x
  let ai := differentialEquivOfBijective ((𝓡 2).prod (𝓡∂ 1)) ThreeModel i hbi (D x)
  let bj := differentialEquivOfBijective ((𝓡 2).prod (𝓡∂ 1)) ThreeModel j hbj (D x)
  let A := d.trans ai
  let B := d.trans bj
  have hda : (A : ThreeSpace →L[ℝ] ThreeSpace) = mfderiv (𝓡∂ 3) ThreeModel a x := by
    have hchain := mfderiv_comp x (his.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    rw [ha] at hchain
    exact hchain.symm
  have hdb : (B : ThreeSpace →L[ℝ] ThreeSpace) = mfderiv (𝓡∂ 3) ThreeModel b x := by
    have hchain := mfderiv_comp x (hjs.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    rw [hb] at hchain
    exact hchain.symm
  have hba : Bijective (mfderiv (𝓡∂ 3) ThreeModel a x) := by
    rw [← hda]
    exact A.bijective
  have hbb : Bijective (mfderiv (𝓡∂ 3) ThreeModel b x) := by
    rw [← hdb]
    exact B.bijective
  refine ⟨hba, hbb, ?_⟩
  have hea : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel a x).toLinearMap hba =
      A.toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact (congrArg (fun L : ThreeSpace →L[ℝ] ThreeSpace => L v) hda).symm
  have heb : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel b x).toLinearMap hbb =
      B.toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact (congrArg (fun L : ThreeSpace →L[ℝ] ThreeSpace => L v) hdb).symm
  let oc := (cutCoreSmoothOrientation ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs o).val (D x)
  let ocNew := tangentOrientationEquiv d.symm.toLinearEquiv oc
  have hoi : tangentOrientationEquiv ai.toLinearEquiv oc = o.val x.val :=
    cutCoreSmoothOrientation_pushforward ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs o (D x)
  have hoj : tangentOrientationEquiv bj.toLinearEquiv oc = oQ.val (b x) := hpres (D x)
  have hcancel : tangentOrientationEquiv d.toLinearEquiv
      (tangentOrientationEquiv d.symm.toLinearEquiv oc) = oc :=
    tangentOrientationEquiv_symm d.symm.toLinearEquiv oc
  have hA : tangentOrientationEquiv A.toLinearEquiv ocNew = o.val x.val := by
    change tangentOrientationEquiv (d.toLinearEquiv.trans ai.toLinearEquiv)
      (tangentOrientationEquiv d.symm.toLinearEquiv oc) = _
    rw [tangentOrientationEquiv_trans, hcancel]
    exact hoi
  have hB : tangentOrientationEquiv B.toLinearEquiv ocNew = oQ.val (b x) := by
    change tangentOrientationEquiv (d.toLinearEquiv.trans bj.toLinearEquiv)
      (tangentOrientationEquiv d.symm.toLinearEquiv oc) = _
    rw [tangentOrientationEquiv_trans, hcancel]
    exact hoj
  change Orientation.map (Fin 3)
    ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel a x).toLinearMap hba).symm.trans
      (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel b x).toLinearMap hbb))
    ((TangentOrientationSection.ofSmoothOrientation o).orientation x.val) =
      (TangentOrientationSection.ofSmoothOrientation oQ).orientation (b x)
  rw [hea, heb, TangentOrientationSection.ofSmoothOrientation_apply,
    TangentOrientationSection.ofSmoothOrientation_apply]
  exact DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
    finrank_threeSpace_eq_three A.toLinearEquiv B.toLinearEquiv ocNew hA hB

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedCappingOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OrientationFrameDictionary.lean ======
section


section

set_option autoImplicit false
noncomputable section
open Function Module

namespace DifferentialGeometry.Topology.Manifold

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem basisDet_comp_orientation (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W)
    (v : Fin 3 → V) :
    (o.someBasis h).det (L ∘ v) = ((o.someBasis h).det (L ∘ b)) * b.det v := by
  have hφ : ((o.someBasis h).det.compLinearMap (L : V →ₗ[ℝ] W)) =
      (((o.someBasis h).det.compLinearMap (L : V →ₗ[ℝ] W)) ⇑b) • b.det :=
    AlternatingMap.eq_smul_basis_det b _
  have hv : ((o.someBasis h).det.compLinearMap (L : V →ₗ[ℝ] W)) v =
      (((o.someBasis h).det.compLinearMap (L : V →ₗ[ℝ] W)) ⇑b) * b.det v := by
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using congrArg (fun φ => φ v) hφ
  exact hv

theorem basisDet_pos_iff_orientation_map_eq (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W) :
    0 < (o.someBasis h).det (L ∘ b) ↔ Orientation.map (Fin 3) L b.orientation = o := by
  have hfun : ⇑(b.map L) = L ∘ b := funext fun i => Basis.map_apply b L i
  rw [← hfun, ← Basis.orientation_eq_iff_det_pos (o.someBasis h) (b.map L),
    Orientation.someBasis_orientation, Basis.orientation_map]
  exact ⟨Eq.symm, Eq.symm⟩

theorem basisDet_neg_iff_orientation_map_eq_neg (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W) :
    (o.someBasis h).det (L ∘ b) < 0 ↔ Orientation.map (Fin 3) L b.orientation = -o := by
  have hne : (o.someBasis h).det (L ∘ b) ≠ 0 := by
    have hfun : ⇑(b.map L) = L ∘ b := funext fun i => Basis.map_apply b L i
    rw [← hfun]
    exact ((o.someBasis h).isUnit_det (b.map L)).ne_zero
  have hlt : (o.someBasis h).det (L ∘ b) < 0 ↔ ¬ 0 < (o.someBasis h).det (L ∘ b) :=
    ⟨fun hc h0 => absurd (hc.trans h0) (lt_irrefl _),
      fun h0 => lt_of_le_of_ne (le_of_not_gt h0) hne⟩
  rw [hlt, basisDet_pos_iff_orientation_map_eq L b o h]
  exact Orientation.ne_iff_eq_neg _ _ h

theorem basisDet_pos_iff_of_orientation_map_eq (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W)
    (hm : Orientation.map (Fin 3) L b.orientation = o) (v : Fin 3 → V) :
    0 < (o.someBasis h).det (L ∘ v) ↔ 0 < b.det v := by
  rw [basisDet_comp_orientation L b o h v]
  exact mul_pos_iff_of_pos_left ((basisDet_pos_iff_orientation_map_eq L b o h).mpr hm)

theorem basisDet_pos_iff_of_orientation_map_eq_neg (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W)
    (hm : Orientation.map (Fin 3) L b.orientation = -o) (v : Fin 3 → V) :
    0 < (o.someBasis h).det (L ∘ v) ↔ b.det v < 0 := by
  rw [basisDet_comp_orientation L b o h v]
  have hc : (o.someBasis h).det (L ∘ b) < 0 :=
    (basisDet_neg_iff_orientation_map_eq_neg L b o h).mpr hm
  constructor
  · intro hv
    rcases lt_trichotomy (b.det v) 0 with hneg | hzero | hpos
    · exact hneg
    · rw [hzero, mul_zero] at hv
      exact absurd hv (lt_irrefl 0)
    · exact absurd (mul_neg_of_neg_of_pos hc hpos) (not_lt.mpr hv.le)
  · intro hv
    exact mul_pos_of_neg_of_neg hc hv

theorem exists_basisOrientationFrameSign_pos_and_neg :
    ∃ (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
      (L₀ L₁ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (h : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      0 < (b.orientation.someBasis h).det (L₀ ∘ b) ∧
        ¬ 0 < (b.orientation.someBasis h).det (L₁ ∘ b) ∧
        LinearMap.det (L₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
  classical
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let σ : Fin 3 → Units ℝ := Function.update (1 : Fin 3 → Units ℝ) 0 (-1)
  let L₁ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    b.equiv (b.unitsSMul σ) (Equiv.refl (Fin 3))
  have hb : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hmapL₁ : b.map L₁ = b.unitsSMul σ := by
    ext1 i
    change b.equiv (b.unitsSMul σ) (Equiv.refl (Fin 3)) (b i) = (b.unitsSMul σ) i
    rw [Basis.equiv_apply, Equiv.refl_apply]
  have hm0 : Orientation.map (Fin 3) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      b.orientation = b.orientation := by
    rw [Orientation.map_refl]
    rfl
  have hm1 : Orientation.map (Fin 3) L₁ b.orientation = -b.orientation := by
    rw [← Basis.orientation_map b L₁, hmapL₁, Basis.orientation_neg_single]
  have hdet₁ : LinearMap.det (L₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      < 0 :=
    (Orientation.map_eq_neg_iff_det_neg b.orientation L₁ hb).mp hm1
  refine ⟨b, LinearEquiv.refl ℝ _, L₁, hb, ?_, ?_, hdet₁⟩
  · exact (basisDet_pos_iff_of_orientation_map_eq _ b b.orientation hb hm0 b).mpr
      (by rw [Basis.det_self]; norm_num)
  · exact fun hpos => absurd
      ((basisDet_pos_iff_of_orientation_map_eq_neg _ b b.orientation hb hm1 b).mp hpos)
      (by rw [Basis.det_self]; norm_num)

end DifferentialGeometry.Topology.Manifold

end

end

section

noncomputable section

open Module

namespace DifferentialGeometry.Topology.Manifold

private theorem orientation_map_units_smul
    {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F)
    (σ : ℝˣ) (o : Orientation ℝ E ι) :
    Orientation.map ι L (σ • o) = σ • Orientation.map ι L o := by
  rcases lt_or_gt_of_ne σ.ne_zero with hσ | hσ
  · rw [Module.Ray.units_smul_of_neg σ hσ, Orientation.map_neg,
      Module.Ray.units_smul_of_neg σ hσ]
  · rw [Module.Ray.units_smul_of_pos σ hσ, Module.Ray.units_smul_of_pos σ hσ]

theorem orientation_map_eq_of_matched_pullbacks
    {C E F ι : Type*} [AddCommGroup C] [Module ℝ C]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (R : C ≃ₗ[ℝ] E) (K : C ≃ₗ[ℝ] F)
    (oE : Orientation ℝ E ι) (oF : Orientation ℝ F ι)
    (hmatch : Orientation.map ι R.symm oE = Orientation.map ι K.symm oF) :
    Orientation.map ι (R.symm.trans K) oE = oF := by
  rw [DifferentialGeometry.orientation_map_trans, hmatch, ← Orientation.map_symm]
  exact (Orientation.map ι K).apply_symm_apply oF

theorem orientation_map_units_smul_of_matched_pullbacks
    {V C E F ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (A : V ≃ₗ[ℝ] E) (R : C ≃ₗ[ℝ] E) (K : C ≃ₗ[ℝ] F)
    (oV : Orientation ℝ V ι) (oE : Orientation ℝ E ι) (oF : Orientation ℝ F ι)
    (σ : ℝˣ)
    (hmatch : Orientation.map ι R.symm oE = Orientation.map ι K.symm oF)
    (hA : Orientation.map ι A oV = σ • oE) :
    Orientation.map ι (A.trans (R.symm.trans K)) oV = σ • oF := by
  rw [DifferentialGeometry.orientation_map_trans, hA, orientation_map_units_smul,
    orientation_map_eq_of_matched_pullbacks R K oE oF hmatch]

theorem basisDet_pos_iff_of_orientation_map_eq_units_smul
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W)
    (σ : ℝˣ) (hm : Orientation.map (Fin 3) L b.orientation = σ • o)
    (v : Fin 3 → V) :
    0 < (o.someBasis h).det (L ∘ v) ↔ 0 < (σ : ℝ) * b.det v := by
  rcases lt_or_gt_of_ne σ.ne_zero with hσ | hσ
  · rw [Module.Ray.units_smul_of_neg σ hσ] at hm
    rw [basisDet_pos_iff_of_orientation_map_eq_neg L b o h hm v]
    constructor
    · exact mul_pos_of_neg_of_neg hσ
    · intro hv
      exact ((mul_pos_iff.mp hv).resolve_left (fun hh => not_lt_of_gt hσ hh.1)).2
  · rw [Module.Ray.units_smul_of_pos σ hσ] at hm
    rw [basisDet_pos_iff_of_orientation_map_eq L b o h hm v]
    exact (mul_pos_iff_of_pos_left hσ).symm

theorem basisDet_boundary_pos_iff_signed
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W)
    (σ : ℝˣ) (hm : Orientation.map (Fin 3) L b.orientation = σ • o)
    (n v w : V) :
    0 < (o.someBasis h).det ![-L n, L v, L w] ↔
      (σ : ℝ) * b.det ![n, v, w] < 0 := by
  have hframe : L ∘ ![-n, v, w] = ![-L n, L v, L w] := by
    funext i
    fin_cases i <;> simp
  rw [← hframe, basisDet_pos_iff_of_orientation_map_eq_units_smul L b o h σ hm]
  have hneg : b.det ![-n, v, w] = -b.det ![n, v, w] := by
    simpa only [neg_one_smul, neg_one_mul] using
      b.det.map_vecCons_smul ![v, w] (-1 : ℝ) n
  rw [hneg, mul_neg, neg_pos]

theorem basisDet_boundary_pos_iff_signed_of_matched_pullbacks
    {V C E F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (A : V ≃ₗ[ℝ] E) (R : C ≃ₗ[ℝ] E) (K : C ≃ₗ[ℝ] F)
    (b : Basis (Fin 3) ℝ V) (oE : Orientation ℝ E (Fin 3))
    (oF : Orientation ℝ F (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ F)
    (σ : ℝˣ)
    (hmatch : Orientation.map (Fin 3) R.symm oE = Orientation.map (Fin 3) K.symm oF)
    (hA : Orientation.map (Fin 3) A b.orientation = σ • oE) (n v w : V) :
    0 < (oF.someBasis h).det
      ![-K (R.symm (A n)), K (R.symm (A v)), K (R.symm (A w))] ↔
        (σ : ℝ) * b.det ![n, v, w] < 0 := by
  exact basisDet_boundary_pos_iff_signed (A.trans (R.symm.trans K)) b oF h σ
    (orientation_map_units_smul_of_matched_pullbacks A R K b.orientation oE oF σ hmatch hA)
    n v w

end DifferentialGeometry.Topology.Manifold

end

end

section

noncomputable section

open Module

namespace DifferentialGeometry.Topology.Manifold

theorem basisDet_smul_two_tangents
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin 3) ℝ V) (n v w : V) (r s : ℝ) :
    b.det ![n, r • v, s • w] = (r * s) * b.det ![n, v, w] := by
  have hframe : (fun i : Fin 3 => (![1, r, s] : Fin 3 → ℝ) i •
      (![n, v, w] : Fin 3 → V) i) = ![n, r • v, s • w] := by
    funext i
    fin_cases i <;> simp
  rw [← hframe, AlternatingMap.map_smul_univ]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, one_mul, smul_eq_mul]
  rfl

theorem basisDet_boundary_pos_iff_signed_smul_tangents
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (T : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V)
    (o : Orientation ℝ W (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ W)
    (σ : ℝˣ) (hT : Orientation.map (Fin 3) T b.orientation = σ • o)
    (n v w : V) {r s : ℝ} (hrs : 0 < r * s) :
    0 < (o.someBasis h).det ![-T n, T (r • v), T (s • w)] ↔
      (σ : ℝ) * b.det ![n, v, w] < 0 := by
  rw [basisDet_boundary_pos_iff_signed T b o h σ hT,
    basisDet_smul_two_tangents,
    show (σ : ℝ) * ((r * s) * b.det ![n, v, w]) =
      (r * s) * ((σ : ℝ) * b.det ![n, v, w]) by ring]
  constructor
  · intro hprod
    by_contra hnot
    exact not_lt_of_ge (mul_nonneg hrs.le (le_of_not_gt hnot)) hprod
  · exact mul_neg_of_pos_of_neg hrs

theorem basisDet_boundary_pos_iff_signed_of_radial_frame
    {V C E F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (A : V ≃ₗ[ℝ] E) (R : C ≃ₗ[ℝ] E) (K : C ≃ₗ[ℝ] F)
    (b : Basis (Fin 3) ℝ V) (oE : Orientation ℝ E (Fin 3))
    (oF : Orientation ℝ F (Fin 3)) (h : Fintype.card (Fin 3) = Module.finrank ℝ F)
    (σ : ℝˣ) {L : ℝ} (hL : L ≠ 0)
    (hratio : Orientation.map (Fin 3) (R.symm.trans K) oE = oF)
    (hA : Orientation.map (Fin 3) A b.orientation = σ • oE)
    (n v w : V) (nC vC wC : C)
    (hn : R nC = A n) (hv : R vC = L • A v) (hw : R wC = L • A w) :
    0 < (oF.someBasis h).det ![-K nC, K vC, K wC] ↔
      (σ : ℝ) * b.det ![n, v, w] < 0 := by
  have hmatch : Orientation.map (Fin 3) R.symm oE =
      Orientation.map (Fin 3) K.symm oF := by
    apply (Orientation.map (Fin 3) K).injective
    rw [← DifferentialGeometry.orientation_map_trans, hratio, ← Orientation.map_symm]
    exact ((Orientation.map (Fin 3) K).apply_symm_apply oF).symm
  let T := A.trans (R.symm.trans K)
  have hT : Orientation.map (Fin 3) T b.orientation = σ • oF :=
    orientation_map_units_smul_of_matched_pullbacks A R K b.orientation oE oF σ hmatch hA
  have hn' : K nC = T n := by
    change K nC = K (R.symm (A n))
    rw [← hn, R.symm_apply_apply]
  have hv' : K vC = T (L • v) := by
    change K vC = K (R.symm (A (L • v)))
    rw [map_smul, ← hv, R.symm_apply_apply]
  have hw' : K wC = T (L • w) := by
    change K wC = K (R.symm (A (L • w)))
    rw [map_smul, ← hw, R.symm_apply_apply]
  rw [hn', hv', hw']
  exact basisDet_boundary_pos_iff_signed_smul_tangents T b oF h σ hT n v w
    (by simpa only [pow_two] using sq_pos_of_ne_zero hL)

end DifferentialGeometry.Topology.Manifold

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OrientationFrameDictionary.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedBoundaryOrientation.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type} [Finite ι] {δ : ι → ℝ}
  (hδ : ∀ i, 0 < δ i)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph IC (𝓡 3) ∞ (f i))

theorem cuttingCollar_orientation_ratio {L : ℝ} (hL : 0 < L)
    (b : ι × Bool) (o : SmoothOrientation (𝓡 3) M)
    (oE : Orientation ℝ E3 (Fin (Module.finrank ℝ E3))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    ∀ (q : S2 × Ico (0 : ℝ) (cuttingCollarWidth (δ b.1))),
      (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE).val q =
        (cuttingCollarSmoothOrientation (𝓡 3) (by simp) hδ f hf hdisj hs b o).val q →
      ∃ K : (E2 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] E3,
        (K : (E2 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] E3) =
          mfderiv IR (𝓡 3) (f b.1 ∘ cuttingCollarCylinderMap (hδ b.1) b.2) q ∧
        Orientation.map (Fin 3)
          ((differentialEquivOfBijective IR (𝓡 3)
            (radialCollarOrientationMap L (cuttingCollarWidth (δ b.1)))
            (radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos (hδ b.1))) q).symm.toLinearEquiv.trans K.toLinearEquiv)
          (Orientation.reindex ℝ E3 (finCongr (by simp)) oE) =
            (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TangentOrientationSection.ofSmoothOrientation o).orientation
              (f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2 q)) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace (𝓡 3) (by simp) hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold (𝓡 3) (by simp) hδ f hf hdisj hs
  intro q hm
  let R := differentialEquivOfBijective IR (𝓡 3)
    (radialCollarOrientationMap L (cuttingCollarWidth (δ b.1)))
    (radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos (hδ b.1))) q
  let C := differentialEquivOfBijective IR IR
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
    (cuttingCollarMap_mfderiv_bijective (𝓡 3) (by simp) hδ f hf hdisj hs b) q
  let J := differentialEquivOfBijective IR (𝓡 3) (Subtype.val : cutCore f → M)
    (cutCore_ambientInclusion_mfderiv_bijective (𝓡 3) (by simp) hδ f hf hdisj hs)
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)
  let K := C.trans J
  refine ⟨K, ?_, ?_⟩
  · exact (mfderiv_comp q
      ((cutCore_ambientInclusion_isSmoothEmbedding (𝓡 3) (by simp) hδ f hf hdisj hs).contMDiff.mdifferentiableAt (by simp))
      ((cuttingCollarMap_isLocalDiffeomorph (𝓡 3) (by simp) hδ f hf hdisj hs b).contMDiff.mdifferentiableAt (by simp))).symm
  · let oc := (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE).val q
    have hR : tangentOrientationEquiv R.toLinearEquiv oc = oE :=
      tangentOrientationEquiv_symm R.symm.toLinearEquiv oE
    have hK : tangentOrientationEquiv K.toLinearEquiv oc =
        o.val (f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2 q)) := by
      change tangentOrientationEquiv (C.toLinearEquiv.trans J.toLinearEquiv) oc = _
      rw [tangentOrientationEquiv_trans]
      have hC : tangentOrientationEquiv C.toLinearEquiv oc =
          (cutCoreSmoothOrientation (𝓡 3) (by simp) hδ f hf hdisj hs o).val
            (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
        dsimp only [oc]
        rw [hm, cuttingCollarSmoothOrientation_apply]
        exact tangentOrientationEquiv_symm C.symm.toLinearEquiv _
      rw [hC]
      exact cutCoreSmoothOrientation_pushforward (𝓡 3) (by simp) hδ f hf hdisj hs o _
    rw [DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TangentOrientationSection.ofSmoothOrientation_apply]
    exact DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
      (by simp) R.toLinearEquiv K.toLinearEquiv oc hR hK

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ}
  (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph IC (𝓡 3) ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
include hs in
theorem mfderiv_buffered_boundarySphere_comp
    (b : ι × Bool) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (z : S2) (v : E2) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    mfderiv (𝓡 2) (𝓡 3) ((T).boundarySphere b ∘ a) z v =
      mfderiv IR (𝓡 3) (f b.1 ∘ cuttingCollarCylinderMap (hδ b.1) b.2)
        (a z, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
        (mfderiv (𝓡 2) (𝓡 2) a z v, (0 : E1)) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let c := f b.1 ∘ cuttingCollarCylinderMap (hδ b.1) b.2
  let j : S2 → S2 × Ico (0 : ℝ) (cuttingCollarWidth (δ b.1)) :=
    fun y => (a y, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
  have heq : (T).boundarySphere b ∘ a = c ∘ j := by
    funext y
    change f b.1 _ = f b.1 _
    congr 1
    apply Subtype.ext
    change (a y, (TubeSystem.boundaryLevel b.2).val) =
      (a y, cuttingSign b.2 + cuttingSign b.2 * 0)
    congr 1
    cases b.2 <;> norm_num [TubeSystem.boundaryLevel, cuttingSign]
  have hc : ContMDiff IR (𝓡 3) ∞ c :=
    (hs b.1).contMDiff.comp (cuttingCollarCylinderMap_contMDiff (hδ b.1) b.2)
  have hj : ContMDiff (𝓡 2) IR ∞ j := a.contMDiff.prodMk contMDiff_const
  erw [heq]
  erw [mfderiv_comp_apply z (hc.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  congr 1
  change mfderiv (𝓡 2) IR (fun y => (a y, (⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩ : Ico (0 : ℝ) (cuttingCollarWidth (δ b.1))))) z v = _
  erw [mfderiv_prodMk (a.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
  rfl


omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [Fintype ι] in
include hs in
theorem mfderiv_buffered_outward_eq_neg_collar
    (b : ι × Bool) (y : S2) (ν : E1) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let q : S2 × Ico (0 : ℝ) (cuttingCollarWidth (δ b.1)) :=
      (y, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
    mvfderiv (I := (𝓡∂ 1)) (Subtype.val : Ico (0 : ℝ) (cuttingCollarWidth (δ b.1)) → ℝ) q.2 ν = 1 →
    mfderiv IR (𝓡 3) (originalTubularMap (hδ b.1) (hδ1 b.1) (f b.1))
      (y, TubeSystem.boundaryLevel b.2)
      (0, (if b.2 then (-1 : ℝ) else 1) • EuclideanSpace.single 0 (1 : ℝ)) =
      -mfderiv IR (𝓡 3) (f b.1 ∘ cuttingCollarCylinderMap (hδ b.1) b.2) q (0, ν) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  intro q hν
  let p := cuttingCollarCylinderMap (hδ b.1) b.2 q
  have hp : p.val = (y, (TubeSystem.boundaryLevel b.2).val) := by
    change (y, cuttingSign b.2 + cuttingSign b.2 * 0) = _
    congr 1
    cases b.2 <;> norm_num [TubeSystem.boundaryLevel, cuttingSign]
  erw [mfderiv_originalTubularMap (𝓡 3) (hδ b.1) (hδ1 b.1) (f b.1)
    (hs b.1).contMDiff (y, TubeSystem.boundaryLevel b.2) p hp]
  have hc := (cuttingCollarCylinderMap_contMDiff (hδ b.1) b.2).mdifferentiableAt (x := q) (by simp)
  erw [mfderiv_comp_apply q ((hs b.1).contMDiff.mdifferentiableAt (by simp)) hc,
    mfderiv_cuttingCollarCylinderMap (hδ b.1) b.2 q 0 ν, hν, mul_one]
  have ht : (TubeSystem.boundaryLevel b.2).val < 2 := by
    cases b.2 <;> norm_num [TubeSystem.boundaryLevel]
  have hsingle := DifferentialGeometry.Manifold.Interval.mfderiv_subtypeVal_Icc_single_of_lt
    (TubeSystem.boundaryLevel b.2) ht 1
  erw [map_smul, hsingle]
  change mfderiv IC (𝓡 3) (f b.1) p
    (0, (if b.2 then (-1 : ℝ) else 1) * 1) =
      -mfderiv IC (𝓡 3) (f b.1) p (0, cuttingSign b.2)
  rw [mul_one]
  have heq : ((0 : E2), (if b.2 then (-1 : ℝ) else 1)) =
      -((0 : E2), cuttingSign b.2) := by
    cases b.2 <;> simp [cuttingSign]
  rw [heq]
  exact map_neg (mfderiv IC (𝓡 3) (f b.1) p) (0, cuttingSign b.2)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ}
  (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph IC (𝓡 3) ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj

include hs in
theorem buffered_boundary_orientation_signed {L : ℝ} (hL : 0 < L)
    (b : ι × Bool) (o : SmoothOrientation (𝓡 3) M)
    (oE : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)))
    (A : E3 ≃ₗᵢ[ℝ] E3) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (ha : ∀ z, (a z : E3) = A z)
    (hA : Orientation.map (Fin 3) A.toLinearEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
      (if b.2 then (1 : ℝˣ) else -1) • Orientation.reindex ℝ E3 (finCongr (by simp)) oE) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    (∀ q : S2 × Ico (0 : ℝ) (cuttingCollarWidth (δ b.1)),
      (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE).val q =
        (cuttingCollarSmoothOrientation (𝓡 3) (by simp) hδ f hf hdisj hs b o).val q) →
    ∀ (z : S2) (v w : E2),
      let β := (T).boundarySphere b ∘ a
      let oo := (TangentOrientationSection.ofSmoothOrientation o).orientation (β z)
      0 < (oo.someBasis (by change Fintype.card (Fin 3) = Module.finrank ℝ E3; simp)).det
        ![mfderiv IR (𝓡 3) (originalTubularMap (hδ b.1) (hδ1 b.1) (f b.1))
            (a z, TubeSystem.boundaryLevel b.2)
            (0, (if b.2 then (-1 : ℝ) else 1) • EuclideanSpace.single 0 (1 : ℝ)),
          mfderiv (𝓡 2) (𝓡 3) β z v, mfderiv (𝓡 2) (𝓡 3) β z w] ↔
        (if b.2 then (1 : ℝ) else -1) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![z.val, mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z v,
            mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z w] < 0 := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  intro hm z v w β oo
  let q : S2 × Ico (0 : ℝ) (cuttingCollarWidth (δ b.1)) :=
    (a z, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
  obtain ⟨K, hK, hratio⟩ := cuttingCollar_orientation_ratio hδ f hf hdisj hs hL b o oE q (hm q)
  let R := differentialEquivOfBijective IR (𝓡 3)
    (radialCollarOrientationMap L (cuttingCollarWidth (δ b.1)))
    (radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos (hδ b.1))) q
  have hsurj := (bijective_mfderiv_of_isImmersionAt (𝓡∂ 1) 𝓘(ℝ)
    (Subtype.val : Ico (0 : ℝ) (cuttingCollarWidth (δ b.1)) → ℝ) q.2
    ((isSmoothEmbedding_halfClosedInterval_inclusion (cuttingCollarWidth_pos (hδ b.1))).isImmersion.isImmersionAt q.2)
    (by simp)).surjective
  obtain ⟨ν, hν⟩ := hsurj 1
  have hn : R (0, ν) = A z.val := by
    exact (radialCollar_mfderiv_normal (L := L) (cuttingCollarWidth_pos (hδ b.1)) (a z) ν hν).trans (ha z)
  have hv : R (mfderiv (𝓡 2) (𝓡 2) a z v, (0 : E1)) =
      L • A (mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z v) :=
    radialCollar_mfderiv_tangent (L := L) (cuttingCollarWidth_pos (hδ b.1)) A a ha z v
  have hw : R (mfderiv (𝓡 2) (𝓡 2) a z w, (0 : E1)) =
      L • A (mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z w) :=
    radialCollar_mfderiv_tangent (L := L) (cuttingCollarWidth_pos (hδ b.1)) A a ha z w
  have hh := basisDet_boundary_pos_iff_signed_of_radial_frame A.toLinearEquiv R.toLinearEquiv K.toLinearEquiv
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (Orientation.reindex ℝ E3 (finCongr (by simp)) oE)
    ((TangentOrientationSection.ofSmoothOrientation o).orientation
      (f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2 q))) (by simp)
    (if b.2 then (1 : ℝˣ) else -1) hL.ne' hratio hA z.val
    (mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z v)
    (mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z w)
    (0, ν) (mfderiv (𝓡 2) (𝓡 2) a z v, (0 : E1))
    (mfderiv (𝓡 2) (𝓡 2) a z w, (0 : E1)) hn hv hw
  have hout := mfderiv_buffered_outward_eq_neg_collar hδ hδ1 f hs b (a z) ν hν
  have htv := mfderiv_buffered_boundarySphere_comp hδ hδ1 f hf hdisj hs b a z v
  have htw := mfderiv_buffered_boundarySphere_comp hδ hδ1 f hf hdisj hs b a z w
  have hp : β z = f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2 q) := by
    change f b.1 _ = f b.1 _
    congr 1
    apply Subtype.ext
    change (a z, (TubeSystem.boundaryLevel b.2).val) =
      (a z, cuttingSign b.2 + cuttingSign b.2 * 0)
    congr 1
    cases b.2 <;> norm_num [TubeSystem.boundaryLevel, cuttingSign]
  change 0 < (((TangentOrientationSection.ofSmoothOrientation o).orientation (β z)).someBasis _).det _ ↔ _
  rw [hp]
  erw [hout, htv, htw]
  have hKa (x : E2 × E1) : K.toLinearEquiv x = mfderiv IR (𝓡 3)
      (f b.1 ∘ cuttingCollarCylinderMap (hδ b.1) b.2) q x :=
    congrArg (fun D : E2 × E1 →L[ℝ] E3 => D x) hK
  simp only [hKa] at hh
  convert hh using 1
  · rfl
  · cases b.2 <;> simp

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedBoundaryOrientation.lean ======
