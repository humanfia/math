-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ProductBoundaryMap.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/NativeCuttingSpheres.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.NativeRetainedBoundary
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreIntrinsicBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ProductBoundaryMap.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev ER := E2 × E1
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private local instance : HasSmoothBoundary ER IH IR := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH IR) := show Nonempty E2 from inferInstance
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace IH M]
    [IsManifold IR ∞ M] : ChartedSpace E2 (BoundaryManifold IR M) := BoundaryManifold.chartedSpace (I := IR)
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace IH M]
    [IsManifold IR ∞ M] : IsManifold (𝓡 2) ∞ (BoundaryManifold IR M) := BoundaryManifold.isManifold (I := IR)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace IH M] [IsManifold IR ∞ M]
variable [TopologicalSpace N] [ChartedSpace IH N] [IsManifold IR ∞ N]

def productBoundaryMap (f : M → N) (hf : IsLocalDiffeomorph IR IR ∞ f) :
    BoundaryManifold IR M → BoundaryManifold IR N :=
  fun b => ⟨f b.val, ((hf b.val).isBoundaryPoint_iff (by simp)).mp b.property⟩

omit [IsManifold IR ∞ M] [IsManifold IR ∞ N] in
theorem productBoundaryMap_apply (f : M → N) (hf : IsLocalDiffeomorph IR IR ∞ f) (b : BoundaryManifold IR M) :
    (productBoundaryMap f hf b).val = f b.val := rfl

theorem productBoundaryMap_contMDiff (f : M → N) (hf : IsLocalDiffeomorph IR IR ∞ f) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (productBoundaryMap f hf) :=
  contMDiff_intoIntrinsicBoundary (productBoundaryMap f hf)
    (hf.contMDiff.comp (boundaryInclusion_contMDiff (I := IR) (M := M)))

private def sourceInclusionDerivative (b : BoundaryManifold IR M) : E2 →L[ℝ] ER :=
  mfderiv (𝓡 2) IR (boundaryInclusion IR M) b
private def targetInclusionDerivative (b : BoundaryManifold IR N) : E2 →L[ℝ] ER :=
  mfderiv (𝓡 2) IR (boundaryInclusion IR N) b
private def ambientDerivative (f : M → N) (b : BoundaryManifold IR M) : ER →L[ℝ] ER :=
  mfderiv IR IR f b.val
private def restrictedDerivative (f : M → N) (hf : IsLocalDiffeomorph IR IR ∞ f)
    (b : BoundaryManifold IR M) : E2 →L[ℝ] E2 :=
  mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b

theorem productBoundaryMap_mfderiv_chain (f : M → N) (hf : IsLocalDiffeomorph IR IR ∞ f)
    (b : BoundaryManifold IR M) :
    let DN : E2 →L[ℝ] ER := mfderiv (𝓡 2) IR (boundaryInclusion IR N) (productBoundaryMap f hf b)
    let DB : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b
    let DF : ER →L[ℝ] ER := mfderiv IR IR f b.val
    let DM : E2 →L[ℝ] ER := mfderiv (𝓡 2) IR (boundaryInclusion IR M) b
    DN.comp DB = DF.comp DM := by
  have hN := mfderiv_comp b ((boundaryInclusion_contMDiff (I := IR) (M := N)).mdifferentiableAt (by simp))
    ((productBoundaryMap_contMDiff f hf).mdifferentiableAt (by simp))
  have hM := mfderiv_comp b (hf.contMDiff.mdifferentiableAt (by simp))
    ((boundaryInclusion_contMDiff (I := IR) (M := M)).mdifferentiableAt (by simp))
  exact hN.symm.trans hM

theorem productBoundaryMap_mfderiv_bijective (f : M → N) (hf : IsLocalDiffeomorph IR IR ∞ f)
    (b : BoundaryManifold IR M) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b) := by
  have hchain : (targetInclusionDerivative (productBoundaryMap f hf b)).comp (restrictedDerivative f hf b) =
      (ambientDerivative f b).comp (sourceInclusionDerivative b) := productBoundaryMap_mfderiv_chain f hf b
  have hsrc : Injective (sourceInclusionDerivative b) := dincl_injective (I := IR) b
  have hamb : Injective (ambientDerivative f b) := ((hf b.val).mfderivToContinuousLinearEquiv (by simp)).injective
  have hbij : Injective (restrictedDerivative f hf b) := by
    intro v w hvw
    apply hsrc
    apply hamb
    have hv := congrArg (fun D : E2 →L[ℝ] ER => D v) hchain
    have hw := congrArg (fun D : E2 →L[ℝ] ER => D w) hchain
    exact hv.symm.trans ((congrArg (targetInclusionDerivative (productBoundaryMap f hf b)) hvw).trans hw)
  exact (restrictedDerivative f hf b).toLinearMap.linearEquivOfInjective hbij rfl |>.bijective
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ProductBoundaryMap.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/NativeCuttingSpheres.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ER := E2 × EuclideanSpace ℝ (Fin 1)
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev Collar (B : ℝ) := S2 × Ico (0 : ℝ) B
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : HasSmoothBoundary ER IH IR := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH IR) := show Nonempty E2 from inferInstance
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace IH X] [IsManifold IR ∞ X] :
    ChartedSpace E2 (BoundaryManifold IR X) := BoundaryManifold.chartedSpace (I := IR)
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace IH X] [IsManifold IR ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold IR X) := BoundaryManifold.isManifold (I := IR)
private def sphereNativeCollar {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ BoundaryManifold IR (Collar B) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  exact (retainedFaceDiffeomorph hB).trans (retainedBoundaryFaceDiffeomorph hB).symm
private theorem sphereNativeCollar_apply {B : ℝ} (hB : 0 < B) (y : S2) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    (sphereNativeCollar hB y).val = (y, ⟨0, le_rfl, hB⟩) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  exact retainedBoundaryFaceDiffeomorph_symm_apply hB (retainedFaceDiffeomorph hB y)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph IC I ∞ (f i))

def nativeCuttingSphereMap (b : ι × Bool) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    S2 → BoundaryManifold IR (cutCore f) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  exact productBoundaryMap (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b) ∘ sphereNativeCollar hB

theorem nativeCuttingSphereMap_apply (b : ι × Bool) (y : S2) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y).val =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b,y⟩ := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  change cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b (sphereNativeCollar hB y).val = _
  rw [sphereNativeCollar_apply]
  exact cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b y

theorem nativeCuttingSphereMap_contMDiff (b : ι × Bool) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ContMDiff (𝓡 2) (𝓡 2) ∞ (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  exact (productBoundaryMap_contMDiff _ (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b)).comp
    (sphereNativeCollar hB).contMDiff

theorem nativeCuttingSphereMap_mfderiv_bijective (b : ι × Bool) (y : S2) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Bijective (mfderiv (𝓡 2) (𝓡 2) (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) y) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let hκ := cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b
  exact bijective_mfderiv_comp (𝓡 2) (𝓡 2) (𝓡 2) (sphereNativeCollar hB) (productBoundaryMap κ hκ)
    (sphereNativeCollar hB).contMDiff (productBoundaryMap_contMDiff κ hκ)
    (fun x => ((sphereNativeCollar hB).mfderivToContinuousLinearEquiv (by simp) x).bijective)
    (productBoundaryMap_mfderiv_bijective κ hκ) y

theorem nativeCuttingSphereMap_injective (b : ι × Bool) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Injective (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro y z h
  have he := congrArg (fun p : BoundaryManifold IR (cutCore f) => p.val) h
  rw [nativeCuttingSphereMap_apply, nativeCuttingSphereMap_apply] at he
  have hp := (isClosedEmbedding_cuttingSphereAttachment hδ f hf hdisj).injective he
  exact congrArg (fun q : CuttingSpheres ι => q.2) hp

theorem nativeCuttingSphereMap_isLocalDiffeomorph (b : ι × Bool) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact isLocalDiffeomorph_of_injective_mfderiv _ (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b)
    (fun y => (nativeCuttingSphereMap_mfderiv_bijective I hdim hδ f hf hdisj hs b y).injective) rfl

theorem nativeCuttingSphereMap_isOpenEmbedding (b : ι × Bool) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    _root_.Topology.IsOpenEmbedding (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact _root_.Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous,
      nativeCuttingSphereMap_injective I hdim hδ f hf hdisj hs b,
      (nativeCuttingSphereMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).isOpenMap⟩

theorem nativeCuttingSphereMap_range_isClosed (b : ι × Bool) :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    IsClosed (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b)) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact (isCompact_range (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous).isClosed

theorem nativeCuttingSphereMap_ranges_disjoint :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Pairwise (fun b c => Disjoint (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b))
      (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs c))) := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro b c hbc
  rw [Set.disjoint_left]
  rintro p ⟨y, hy⟩ ⟨z, hz⟩
  have he := congrArg (fun q : BoundaryManifold IR (cutCore f) => q.val) (hy.trans hz.symm)
  rw [nativeCuttingSphereMap_apply, nativeCuttingSphereMap_apply] at he
  have hp := (isClosedEmbedding_cuttingSphereAttachment hδ f hf hdisj).injective he
  exact hbc (congrArg (fun q : CuttingSpheres ι => q.1) hp)

theorem nativeCuttingSphereMap_cover :
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ p : BoundaryManifold IR (cutCore f),
      ∃ (b : ι × Bool) (y : S2), nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y = p := by
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro p
  have hp := (Set.ext_iff.mp (cutCore_boundary_eq_cuttingSpheres I hdim hδ f hf hdisj hs) p.val).mp p.property
  obtain ⟨⟨b, y⟩, hby⟩ := hp
  refine ⟨b, y, Subtype.ext ?_⟩
  exact (nativeCuttingSphereMap_apply I hdim hδ f hf hdisj hs b y).trans hby
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/NativeCuttingSpheres.lean ======
