-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FullRetainedUnchangedLocus.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedRetainedCoreSmooth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedMetricCutCapEvent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreDomainSmooth
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedBoundaryOrientation
import Submission.DG.Topology.Manifold.SmoothModelTransportSource
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CappingReparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedSmoothCutCapTransition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FullRetainedUnchangedLocus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
  (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
  (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
  (hs : ∀ i, IsLocalDiffeomorph IC I ∞ (f i))
  (hδ1 : ∀ i, precision i < 1) (R : Set (ConnectedComponents (cutCore f))) (U : Opens M)
  (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def FullRetainedUnchangedLocusGeometry : Prop :=
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace IH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold IR ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace E3 Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let Φ := finiteRetainedCoreInclusion hL hδ f hf hdisj R
  let Ψ := retainedCoreDomainMap f R U hRet
  let ν := fun i => originalTubularMap (hδ i) (hδ1 i) (f i)
  ∃ K : Set (retainedCore f R), K = univ ∧ IsCompact K ∧
    IsSmoothEmbedding IR IR ∞ (id : retainedCore f R → retainedCore f R) ∧
    IsSmoothEmbedding IR I ∞ Ψ ∧ IsSmoothEmbedding IR (𝓡 3) ∞ Φ ∧
    MapsTo (fun p : retainedCore f R => p.val.val) K U ∧
    ((univ : Set (retainedCore f R)) \ (fun p => p.val.val) ⁻¹'
      (⋃ i, ν i '' {q : S2 × Icc (-2 : ℝ) 2 | q.2.val ∈ Ioo (-2 : ℝ) 2})) ⊆ K ∧
    (∀ q : finiteCapRetained hL hδ f hf hdisj R,
      ∃ p : retainedCore f R, p ∈ K ∧ Φ p ∈ connectedComponent q) ∧
    (IsEmpty (finiteCapRetained hL hδ f hf hdisj R) → K = ∅)

theorem fullRetainedUnchangedLocusGeometry [CompactSpace M] :
    FullRetainedUnchangedLocusGeometry I hdim hL hδ f hf hdisj hs hδ1 R U hRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace IH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold IR ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace E3 Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let : CompactSpace (retainedCore f R) := isCompact_iff_compactSpace.mp
    (isCompact_retained_discardedCore hδ f hf hdisj R).1
  refine ⟨univ, rfl, isCompact_univ, IsSmoothEmbedding.id, ?_, ?_, ?_, subset_univ _, ?_, ?_⟩
  · exact retainedCoreDomainMap_isSmoothEmbedding I hdim hδ f hf hdisj hs R U hRet
  · exact finiteRetainedCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs R
  · intro p _
    exact hRet p.property
  · intro q
    obtain ⟨p, hp⟩ := finiteCapRetained_component_meets_original_core hL hδ f hf hdisj R q
    exact ⟨p, mem_univ _, hp⟩
  · intro hEmpty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p _
    exact hEmpty.false (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FullRetainedUnchangedLocus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedRetainedCoreSmooth.lean ======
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
  (R : Set (ConnectedComponents (cutCore f)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "S" => (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) ⁻¹' retainedCore f R
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def bufferedRetainedCoreHomeomorph : S ≃ₜ retainedCore f R :=
  (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).subtype (fun _ => Iff.rfl)

@[instance_reducible]
def bufferedRetainedCoreChartedSpace : ChartedSpace (EuclideanHalfSpace 3) S := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  letI := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  exact chartedSpaceOfHomeomorph (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R)

include hs in
theorem bufferedRetainedCore_isManifold :
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    IsManifold (𝓡∂ 3) ∞ S := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  let := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  let : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  exact isManifoldOfHomeomorph (𝓡∂ 3) (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R)

def bufferedRetainedCoreDiffeomorph :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    S ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡∂ 1)⟯ retainedCore f R := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  letI := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  letI : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  let D : S ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ retainedCore f R :=
    { toEquiv := (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞ }
  exact D.trans (euclideanHalfSpaceProdDiffeomorph (retainedCore f R))

include hs in
theorem bufferedRetainedCore_isSmoothEmbedding :
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (fun x : S => (x.val.val : M)) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  let := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  let : IsManifold (𝓡∂ 3) ∞ S := bufferedRetainedCore_isManifold hδ hδ1 f hf hdisj R hs
  let : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  let D : S ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ retainedCore f R :=
    { toEquiv := (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞ }
  exact isSmoothEmbedding_diffeomorph_precomp (fun p : retainedCore f R => (p.val.val : M))
    (DifferentialGeometry.Manifold.isSmoothEmbedding_coreInclusion_of_euclideanHalfSpaceProd _
      (retainedCore_ambientInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
        hδ f hf hdisj R hs)) D

omit [IsManifold ThreeModel ∞ M] in
theorem isCompact_bufferedRetainedCore [CompactSpace M] : IsCompact S := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
  exact (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).isCompact_preimage.mpr
    (isCompact_retained_discardedCore hδ f hf hdisj R).1

include hs in
theorem bufferedRetainedCore_metric_eq
    (U : TopologicalSpace.Opens M)
    (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U) :
    letI : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    ∀ (g : SmoothRiemannianMetric ThreeModel U)
      (gRet : SmoothRiemannianMetric ThreeModel (finiteCapRetained hL hδ f hf hdisj R)),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        g.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
      letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
      ∀ (x : S) (v w : TangentSpace (𝓡∂ 3) x),
        g.inner (retainedCoreDomainMap f R U hRet (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R x))
          (mfderiv (𝓡∂ 3) ThreeModel
            (retainedCoreDomainMap f R U hRet ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x v)
          (mfderiv (𝓡∂ 3) ThreeModel
            (retainedCoreDomainMap f R U hRet ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R x))
          (mfderiv (𝓡∂ 3) ThreeModel
            (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x v)
          (mfderiv (𝓡∂ 3) ThreeModel
            (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x w) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro g gRet hTensor
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  intro x v w
  let D := bufferedRetainedCoreDiffeomorph hδ hδ1 f hf hdisj R hs
  have hD : MDifferentiableAt (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x := D.contMDiff.mdifferentiableAt (by simp)
  have hΨ := (retainedCoreDomainMap_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
    hδ f hf hdisj hs R U hRet).contMDiff.mdifferentiableAt (by simp) (x := D x)
  have hΦ := (finiteRetainedCoreInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
    hL hδ f hf hdisj hs R).contMDiff.mdifferentiableAt (by simp) (x := D x)
  change g.inner _ (mfderiv (𝓡∂ 3) ThreeModel (retainedCoreDomainMap f R U hRet ∘ D) x v)
      (mfderiv (𝓡∂ 3) ThreeModel (retainedCoreDomainMap f R U hRet ∘ D) x w) =
    gRet.inner _ (mfderiv (𝓡∂ 3) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ D) x v)
      (mfderiv (𝓡∂ 3) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ D) x w)
  rw [mfderiv_comp x hΨ hD, mfderiv_comp x hΦ hD]
  exact hTensor (D x) _ _

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedRetainedCoreSmooth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedMetricCutCapEvent.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [CompactSpace M] [Nonempty M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))
  (R : Set (ConnectedComponents (cutCore f)))
  (o : SmoothOrientation ThreeModel M)
  (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))

local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj

private local instance : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded hL hδ f hf hdisj R


variable {t₀ t₁ : ℝ}
  (G : (OrientedThreeStage.ofSmoothOrientation M o).IncomingSlab t₀ t₁)
  (gLimit : G.TerminalLimitMetric)

local notation "U" => (TopologicalSpace.Opens.mk
  (Set.ofPred fun x : M => x ∈ OrientedThreeStage.IncomingSlab.terminalRegularRegion G)
  (OrientedThreeStage.IncomingSlab.terminalRegularRegion_isOpen G) : TopologicalSpace.Opens M)
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
  {x : M | x ∈ G.terminalRegularRegion})

include hs in
omit [Nonempty M] in
private theorem exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps_trace :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
    letI : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
    letI : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    letI : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : (ι × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y))
      (X : SmoothCutCapTransition (OrientedThreeStage.ofSmoothOrientation M o)
        (OrientedThreeStage.ofSmoothOrientation Ret oRet)
        (OrientedThreeStage.ofSmoothOrientation Disc oDisc)
        (OrientedThreeStage.ofSmoothOrientation Q oQ)),
      X.trace = (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
        (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary →
      X.boundaryFrameReversing →
      ∀ (gRet : SmoothRiemannianMetric ThreeModel Ret),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        gLimit.metric.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
      ∃ E : MetricCutCapEvent (OrientedThreeStage.ofSmoothOrientation M o)
          (OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁,
        E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = OrientedThreeStage.ofSmoothOrientation Q oQ ∧
        HEq E.transition X ∧ E.incoming = G ∧ HEq E.terminal gLimit ∧ E.outputMetric = gRet ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing := by
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
  let : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) := retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro oQ oRet oDisc B a hboundary X htrace hsign gRet hTensor
  let tr := (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
    (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary
  change X.trace = tr at htrace
  rcases X with @⟨trace, hne, htube, ccharts, csmooth, cind, cbound, cincl, bcharts, bsmooth, bind,
    bbound, capsmooth, attach, hat, corepos, cappos, pres, hpreseq, prespos⟩
  dsimp only at htrace
  subst trace
  let X : SmoothCutCapTransition (OrientedThreeStage.ofSmoothOrientation M o)
      (OrientedThreeStage.ofSmoothOrientation Ret oRet)
      (OrientedThreeStage.ofSmoothOrientation Disc oDisc)
      (OrientedThreeStage.ofSmoothOrientation Q oQ) :=
    @SmoothCutCapTransition.mk (OrientedThreeStage.ofSmoothOrientation M o)
      (OrientedThreeStage.ofSmoothOrientation Ret oRet)
      (OrientedThreeStage.ofSmoothOrientation Disc oDisc)
      (OrientedThreeStage.ofSmoothOrientation Q oQ)
      tr hne htube ccharts csmooth cind cbound cincl bcharts bsmooth bind
      bbound capsmooth attach hat corepos cappos pres hpreseq prespos
  let S : Set (T).core := (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) ⁻¹' retainedCore f R
  let e := bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R
  have hS : tr.retainedCore = S :=
    CutCapTopology.ofBufferedFiniteCaps_retainedCore hL hδ hδ1 f hf hdisj R hnontrivial
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  let : IsManifold (𝓡∂ 3) ∞ S := bufferedRetainedCore_isManifold hδ hδ1 f hf hdisj R hs
  let Ψ : C(S, U) :=
    ⟨retainedCoreDomainMap f R U hRet ∘ e,
      (retainedCoreDomainMap_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs R U hRet).contMDiff.continuous.comp e.continuous⟩
  let Φ : C(S, Ret) :=
    ⟨finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ e,
      (finiteRetainedCoreInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).contMDiff.continuous.comp e.continuous⟩
  let E : MetricCutCapEvent (OrientedThreeStage.ofSmoothOrientation M o)
      (OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁ :=
    { discarded := OrientedThreeStage.ofSmoothOrientation Disc oDisc
      capped := OrientedThreeStage.ofSmoothOrientation Q oQ
      transition := X
      incoming := G
      terminal := gLimit
      outputMetric := gRet
      old := S
      old_compact := isCompact_bufferedRetainedCore hδ hδ1 f hf hdisj R
      old_retained := by
        intro x hx
        change x ∈ tr.retainedCore
        rwa [hS]
      oldCharts := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
      oldSmooth := bufferedRetainedCore_isManifold hδ hδ1 f hf hdisj R hs
      old_induced := bufferedRetainedCore_isSmoothEmbedding hδ hδ1 f hf hdisj R hs
      oldTerminal := Ψ
      oldTerminal_eq := fun _ => rfl
      oldOutput := Φ
      oldOutput_eq := by
        intro x
        exact finiteCapSelectedDiffeomorph_symm_retained ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj R
          (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e x).val) (e x).property
      old_metric_eq := bufferedRetainedCore_metric_eq hL hδ hδ1 f hf hdisj R hs U hRet gLimit.metric gRet hTensor
      old_contains_outside := fun x hx _ => hS ▸ hx
      every_child_meets_old := by
        intro c
        obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨p, hp⟩ := finiteCapRetained_component_meets_original_core hL hδ f hf hdisj R q
        refine ⟨e.symm p, ?_⟩
        change ConnectedComponents.mk (finiteRetainedCoreInclusion hL hδ f hf hdisj R (e (e.symm p))) = ConnectedComponents.mk q
        rw [e.apply_symm_apply]
        exact ConnectedComponents.coe_eq_coe'.mpr hp }
  exact ⟨E, rfl, rfl, HEq.rfl, rfl, HEq.rfl, rfl, hS.symm, hsign⟩

private theorem smoothCutCapTransition_trace_heq
    {Psrc Qtgt Disc₀ Disc₁ Cap₀ Cap₁ : OrientedThreeStage.{u}}
    {X : SmoothCutCapTransition Psrc Qtgt Disc₀ Cap₀} {Y : SmoothCutCapTransition Psrc Qtgt Disc₁ Cap₁}
    (hD : Disc₀ = Disc₁) (hN : Cap₀ = Cap₁) (h : HEq X Y) : HEq X.trace Y.trace := by
  cases hD
  cases hN
  exact heq_of_eq (congrArg SmoothCutCapTransition.trace (eq_of_heq h))

include hs in
theorem exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
    letI : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
    letI : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    letI : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    ∀ (gRet : SmoothRiemannianMetric ThreeModel Ret),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        gLimit.metric.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
      ∃ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
        (oDisc : SmoothOrientation ThreeModel Disc)
        (A : (ι × Bool) → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
        (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (a : (ι × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
        (∀ b, A b = LinearIsometryEquiv.refl ℝ ThreeSpace ∨ A b = LinearIsometryEquiv.neg ℝ) ∧
        (∀ b x, (B b x : ThreeSpace) = A b x) ∧
        ∃ E : MetricCutCapEvent (OrientedThreeStage.ofSmoothOrientation M o)
          (OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁,
          E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
          E.capped = OrientedThreeStage.ofSmoothOrientation Q oQ ∧
          HEq E.transition.trace
            ((CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary) ∧
          E.incoming = G ∧ HEq E.terminal gLimit ∧ E.outputMetric = gRet ∧
          E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing := by
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
  let : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) := retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro gRet hTensor
  obtain ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB, X, htrace, hsign⟩ :=
    exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps hL hδ hδ1 f hf hdisj hs R o hnontrivial
  obtain ⟨E, hD, hN, hX, hG, hLimit, hOutput, hOld, hEboundary⟩ :=
    exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps_trace hL hδ hδ1 f hf hdisj hs R o hnontrivial
      G gLimit hRet oQ oRet oDisc B a hboundary X htrace hsign gRet hTensor
  have ht : HEq E.transition.trace X.trace := smoothCutCapTransition_trace_heq hD hN hX
  exact ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB,
    E, hD, hN, ht.trans (heq_of_eq htrace), hG, hLimit, hOutput, hOld, hEboundary⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private def retainedOutputSet {M Q D N : Type*}
    [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace N]
    (T : CutCapTopology M Q D N) : Set Q :=
  {q | ∃ x : T.tubes.core, T.presentation (T.capping.coreInclusion x) = Sum.inl q}

private theorem range_oldOutput_eq_retainedOutputSet
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (hOld : E.old = E.transition.trace.retainedCore) :
    range E.oldOutput = retainedOutputSet E.transition.trace := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, E.oldOutput_eq x⟩
  · rintro ⟨x, hx⟩
    have hxold : x ∈ E.old := by
      rw [hOld]
      exact ⟨q, hx⟩
    refine ⟨⟨x, hxold⟩, ?_⟩
    exact Sum.inl_injective ((E.oldOutput_eq ⟨x, hxold⟩).symm.trans hx)

private theorem retainedOutputSet_eq_of_trace_heq
    {P Q D D' N N' : OrientedThreeStage.{u}}
    (hD : D = D') (hN : N = N')
    {T : CutCapTopology P.Carrier Q.Carrier D.Carrier N.Carrier}
    {T' : CutCapTopology P.Carrier Q.Carrier D'.Carrier N'.Carrier}
    (h : HEq T T') : retainedOutputSet T = retainedOutputSet T' := by
  cases hD
  cases hN
  cases eq_of_heq h
  rfl

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [CompactSpace M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))
  (R : Set (ConnectedComponents (cutCore f)))
  (o : SmoothOrientation ThreeModel M)
  (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))

local notation "Q" => FiniteCapQuotient hL hδ f
  (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
private local instance : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded hL hδ f hf hdisj R

omit [IsManifold ThreeModel ∞ M] [CompactSpace M] in
private theorem retainedOutputSet_of_buffered_finite_caps :
    retainedOutputSet (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial) =
      range (finiteRetainedCoreInclusion hL hδ f hf hdisj R) := by
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let e := bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj
  ext q
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three
        hL hδ f hf hdisj R).symm
          (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e x)) = Sum.inl q := hx
    have heq := congrArg (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj R) hx'
    rw [Diffeomorph.apply_symm_apply, finiteCapSelectedDiffeomorph_inl] at heq
    have hxR : e x ∈ retainedCore f R := by
      change finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e x) ∈ Ret
      rw [heq]
      exact q.property
    refine ⟨⟨e x, hxR⟩, ?_⟩
    exact Subtype.ext heq
  · rintro ⟨x, rfl⟩
    refine ⟨e.symm x.val, ?_⟩
    change (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj R).symm
        (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e (e.symm x.val))) = _
    rw [e.apply_symm_apply]
    exact finiteCapSelectedDiffeomorph_symm_retained ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj R
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj x.val) x.property

attribute [local instance] threeBallChartedSpace threeBall_isManifold

theorem MetricCutCapEvent.range_oldOutput_eq_of_buffered_trace :
    let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    let : T2Space Q := finiteCapQuotient_t2Space hL hδ f hf hdisj
    let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : (ι × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y))
      {t₀ t₁ : ℝ}
      (E : MetricCutCapEvent (OrientedThreeStage.ofSmoothOrientation M o)
        (OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁),
      E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
          (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary) →
      E.old = E.transition.trace.retainedCore →
      range E.oldOutput = range (finiteRetainedCoreInclusion hL hδ f hf hdisj R) := by
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space hL hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  dsimp only
  intro oQ oRet oDisc B a hboundary t₀ t₁ E hD hN htrace hOld
  rw [range_oldOutput_eq_retainedOutputSet E hOld]
  have hh := retainedOutputSet_eq_of_trace_heq hD hN htrace
  refine hh.trans ?_
  exact retainedOutputSet_of_buffered_finite_caps hL hδ hδ1 f hf hdisj R hnontrivial

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedMetricCutCapEvent.lean ======
