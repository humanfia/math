-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/RetainedCoreInteriorDifferential.lean, DifferentialGeometry/Topology/Manifold/HalfClosedIntervalInclusion.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/RetainedCoreCollarDifferential.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullMetricRetainedCollar.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullMetricRetainedCore.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreDomainSmooth
import Submission.DG.Topology.Manifold.OpenSubtypeDifferential
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Submission.DG.Topology.Manifold.HalfClosedIntervalSmoothMaps
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.SelectedCoreSmoothManifolds
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreMaps
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricBoundaryCollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/RetainedCoreInteriorDifferential.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev RetInteriorDE3 := EuclideanSpace ℝ (Fin 3)
private abbrev RetInteriorDE2 := EuclideanSpace ℝ (Fin 2)
private abbrev RetInteriorDIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev RetInteriorDIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev RetInteriorDIH := ModelProd RetInteriorDE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph RetInteriorDIC I ∞ (f i))
local notation "RetInteriorDQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteRetainedCoreInclusion_mfderiv_interior
    (R : Set (ConnectedComponents (cutCore f))) (U : Opens M)
    (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
    (p : retainedCore f R) (hp : p.val.val ∈ interior (cutCore f)) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace RetInteriorDIH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace RetInteriorDE3 RetInteriorDQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv RetInteriorDIR (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p =
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj)
        (⟨p.val.val, hp⟩ : coreInteriorDomain f)).comp
        (mfderiv RetInteriorDIR I (retainedCoreDomainMap f R U hRet) p) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace RetInteriorDIH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : ChartedSpace RetInteriorDE3 RetInteriorDQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let V : Opens (retainedCore f R) :=
    ⟨{q | q.val.val ∈ interior (cutCore f)}, isOpen_interior.preimage (continuous_subtype_val.comp continuous_subtype_val)⟩
  let q : V := ⟨p, hp⟩
  let F : V → coreInteriorDomain f := fun r => ⟨r.val.val.val, r.property⟩
  let Ψ := retainedCoreDomainMap f R U hRet
  let Φ := finiteRetainedCoreInclusion hL hδ f hf hdisj R
  let Ξ := (Subtype.val : finiteCapRetained hL hδ f hf hdisj R → RetInteriorDQ) ∘ Φ
  let old := finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
  let ambient : retainedCore f R → M := fun r => r.val.val
  have hAmb : ContMDiff RetInteriorDIR I ∞ ambient :=
    (retainedCore_ambientInclusion_isSmoothEmbedding I hdim hδ f hf hdisj R hs).contMDiff
  have hF : ContMDiff RetInteriorDIR I ∞ F :=
    (ContMDiff.subtypeVal_comp_iff (coreInteriorDomain f) F).mp
      (hAmb.comp (contMDiff_subtype_val (I := RetInteriorDIR) (U := V)))
  have hΦ : ContMDiff RetInteriorDIR (𝓡 3) ∞ Φ :=
    (finiteRetainedCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs R).contMDiff
  have hΞ : ContMDiff RetInteriorDIR (𝓡 3) ∞ Ξ :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := finiteCapRetained hL hδ f hf hdisj R)).comp hΦ
  have hOld : ContMDiff I (𝓡 3) ∞ old := contMDiff_finiteCoreInteriorMap I hdim hL hδ f hf hdisj hs
  have hFder : mfderiv RetInteriorDIR I F q = mfderiv RetInteriorDIR I Ψ p :=
    (mfderiv_comp_open_val RetInteriorDIR I (coreInteriorDomain f) F hF q).symm.trans
      ((DifferentialGeometry.mfderiv_restrict_open
          (I := RetInteriorDIR) (J := I) ambient V q).trans
        (retainedCoreDomainMap_mfderiv I hdim hδ f hf hdisj hs R U hRet p).symm)
  have hcomp : mfderiv RetInteriorDIR (𝓡 3) (Ξ ∘ (Subtype.val : V → retainedCore f R)) q =
      (mfderiv I (𝓡 3) old (F q)).comp (mfderiv RetInteriorDIR I F q) :=
    mfderiv_comp q (hOld.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  exact (mfderiv_comp_open_val RetInteriorDIR (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R) Φ hΦ p).symm.trans
    (((DifferentialGeometry.mfderiv_restrict_open
        (I := RetInteriorDIR) (J := 𝓡 3) Ξ V q).symm.trans hcomp).trans
      (congrArg ((mfderiv I (𝓡 3) old (F q)).comp) hFder))
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/RetainedCoreInteriorDifferential.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/HalfClosedIntervalInclusion.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold

theorem contMDiff_halfClosedInterval_inclusion {a b c : ℝ}
    (hab : a < b) (hac : a < c) (hbc : b ≤ c) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico a b) := halfClosedIntervalChartedSpace hab
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico a c) := halfClosedIntervalChartedSpace hac
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun p : Ico a b => (⟨p.val, p.property.1, p.property.2.trans_le hbc⟩ : Ico a c)) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico a b) := halfClosedIntervalChartedSpace hab
  exact contMDiff_halfClosedInterval_of_val (𝓡∂ 1) hac _
    (isSmoothEmbedding_halfClosedInterval_inclusion hab).contMDiff

theorem mfderiv_halfClosedInterval_inclusion_bijective {a b c : ℝ}
    (hab : a < b) (hac : a < c) (hbc : b ≤ c) (p : Ico a b) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico a b) := halfClosedIntervalChartedSpace hab
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico a c) := halfClosedIntervalChartedSpace hac
    Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (fun q : Ico a b => (⟨q.val, q.property.1, q.property.2.trans_le hbc⟩ : Ico a c)) p) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico a b) := halfClosedIntervalChartedSpace hab
  let : IsManifold (𝓡∂ 1) ∞ (Ico a b) := halfClosedInterval_isManifold hab
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico a c) := halfClosedIntervalChartedSpace hac
  let : IsManifold (𝓡∂ 1) ∞ (Ico a c) := halfClosedInterval_isManifold hac
  let j : Ico a b → Ico a c := fun q => ⟨q.val, q.property.1, q.property.2.trans_le hbc⟩
  have hj : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j := contMDiff_halfClosedInterval_inclusion hab hac hbc
  have he : extChartAt (𝓡∂ 1) (j p) ∘ j = extChartAt (𝓡∂ 1) p := by
    funext q
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (extChartAt (𝓡∂ 1) (j p) (j q)) 0 = (extChartAt (𝓡∂ 1) p q) 0
    rw [halfClosedInterval_extChartAt_apply hac, halfClosedInterval_extChartAt_apply hab]
  have hc := mfderiv_comp p
    ((contMDiffAt_extChartAt (I := 𝓡∂ 1) (x := j p) (n := ∞)).mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp))
  rw [he] at hc
  have hi : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j p) := by
    intro v w hv
    apply (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 1) (mem_extChartAt_source p)).injective
    rw [hc]
    exact congrArg (mfderiv (𝓡∂ 1) (𝓡 1) (extChartAt (𝓡∂ 1) (j p)) (j p)) hv
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡∂ 1) (𝓡∂ 1) j p
  exact D.toLinearMap.linearEquivOfInjective hi rfl |>.bijective
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/HalfClosedIntervalInclusion.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/RetainedCoreCollarDifferential.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev RetCollarE3 := EuclideanSpace ℝ (Fin 3)
private abbrev RetCollarE2 := EuclideanSpace ℝ (Fin 2)
private abbrev RetCollarS2 := Metric.sphere (0 : RetCollarE3) 1
private abbrev RetCollarIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev RetCollarIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev RetCollarIH := ModelProd RetCollarE2 (EuclideanHalfSpace 1)
private local instance : Fact (Module.finrank ℝ RetCollarE3 = 2 + 1) := ⟨by simp⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L B : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph RetCollarIC I ∞ (f i))
variable (R : Set (ConnectedComponents (cutCore f)))
variable (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R})
variable (hB : 0 < B) (hfit : B ≤ cuttingCollarWidth (precision b.val.1))

include hs in
theorem finiteRetainedCollarCoreMap_contMDiff :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
    let : ChartedSpace RetCollarIH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    ContMDiff RetCollarIR RetCollarIR ∞ (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.val.1))
  let : ChartedSpace RetCollarIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold RetCollarIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let j : Ico (0 : ℝ) B → Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1)) :=
    fun q => ⟨q.val, q.property.1, q.property.2.trans_le hfit⟩
  have hj : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j :=
    contMDiff_halfClosedInterval_inclusion hB (cuttingCollarWidth_pos (hδ b.val.1)) hfit
  have h : ContMDiff RetCollarIR RetCollarIR ∞
      (fun q : RetCollarS2 × Ico (0 : ℝ) B =>
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b.val (q.1, j q.2)) :=
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b.val).contMDiff.comp
      (contMDiff_id.prodMap hj)
  exact (ContMDiff.subtypeVal_comp_iff (retainedCoreOpen I hdim hδ f hf hdisj R)
    (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit)).mp h

include hs in
theorem finiteRetainedCollarCoreMap_mfderiv_bijective
    (q : RetCollarS2 × Ico (0 : ℝ) B) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
    let : ChartedSpace RetCollarIH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    Bijective (mfderiv RetCollarIR RetCollarIR (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit) q) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) B) := halfClosedInterval_isManifold hB
  let hW := cuttingCollarWidth_pos (hδ b.val.1)
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1))) := halfClosedIntervalChartedSpace hW
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1))) := halfClosedInterval_isManifold hW
  let : ChartedSpace RetCollarIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold RetCollarIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace RetCollarIH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let j : Ico (0 : ℝ) B → Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1)) :=
    fun p => ⟨p.val, p.property.1, p.property.2.trans_le hfit⟩
  let J := Prod.map (id : RetCollarS2 → RetCollarS2) j
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b.val
  let F := finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit
  have hj : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j := contMDiff_halfClosedInterval_inclusion hB hW hfit
  have hJ : ContMDiff RetCollarIR RetCollarIR ∞ J := contMDiff_id.prodMap hj
  have hκ : IsLocalDiffeomorph RetCollarIR RetCollarIR ∞ κ := cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b.val
  have hF : ContMDiff RetCollarIR RetCollarIR ∞ F := finiteRetainedCollarCoreMap_contMDiff I hdim hL hδ f hf hdisj hs R b hB hfit
  have hJbij : Bijective (mfderiv RetCollarIR RetCollarIR J q) := by
    change Bijective (mfderiv RetCollarIR RetCollarIR (Prod.map (id : RetCollarS2 → RetCollarS2) j) q)
    rw [mfderiv_prodMap mdifferentiableAt_id (hj.mdifferentiableAt (by simp)), mfderiv_id]
    exact Function.bijective_id.prodMap (mfderiv_halfClosedInterval_inclusion_bijective hB hW hfit q.2)
  have hc := mfderiv_comp q (hκ.contMDiff.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp))
  have hv := mfderiv_comp q
    ((contMDiff_subtype_val (I := RetCollarIR) (U := retainedCoreOpen I hdim hδ f hf hdisj R) (n := ∞)).mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp))
  have hval : mfderiv RetCollarIR RetCollarIR (Subtype.val : retainedCore f R → cutCore f) (F q) =
      ContinuousLinearMap.id ℝ (RetCollarE2 × EuclideanSpace ℝ (Fin 1)) :=
    DifferentialGeometry.mfderiv_subtype_val (I := RetCollarIR) (retainedCoreOpen I hdim hδ f hf hdisj R) (F q)
  have hv' : mfderiv RetCollarIR RetCollarIR (κ ∘ J) q = mfderiv RetCollarIR RetCollarIR F q :=
    hv.trans (congrArg (fun A : (RetCollarE2 × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (RetCollarE2 × EuclideanSpace ℝ (Fin 1)) => A.comp (mfderiv RetCollarIR RetCollarIR F q)) hval)
  have he : mfderiv RetCollarIR RetCollarIR F q =
      (mfderiv RetCollarIR RetCollarIR κ (J q)).comp (mfderiv RetCollarIR RetCollarIR J q) := by
    exact hv'.symm.trans hc
  change Bijective (mfderiv RetCollarIR RetCollarIR F q)
  rw [he]
  exact ((hκ.mfderivToContinuousLinearEquiv (by simp) (J q)).bijective).comp hJbij
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/RetainedCoreCollarDifferential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullMetricRetainedCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev RetTensorGE3 := EuclideanSpace ℝ (Fin 3)
private abbrev RetTensorGIC := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace RetTensorGE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private local instance : NeZero (Module.finrank ℝ RetTensorGE3) := ⟨by simp⟩
private local instance {B : ℝ} {hB : 0 < B} : T2Space (InsertionQuotient hB) :=
  radialCapAttachment_t2Space transitionEnd_pos hB
private abbrev RetTensorIH := ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)
private abbrev RetTensorIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev RetTensorS2 := Metric.sphere (0 : RetTensorGE3) 1
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph RetTensorGIC I ∞ (f i))
local notation "RetTensorGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "RetTensorGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "RetTensorGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "RetTensorGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem finiteFullPreparedMetric_retainedCore_collar (b : RetTensorGB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace RetTensorIH (retainedCore f R) := retainedCoreChartedSpace I Fact.out hδ f hf hdisj R
    let : ChartedSpace RetTensorGE3 RetTensorGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ RetTensorGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let κ := finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le
    let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
    let Ψ := retainedCoreDomainMap f R U hRet
    ∀ (q : RetTensorS2 × Ico (0 : ℝ) (c * precision b.val.1)⁻¹)
      (v z : TangentSpace RetTensorIR (κ q)),
      gRet.inner (Φ (κ q)) (mfderiv RetTensorIR (𝓡 3) Φ (κ q) v) (mfderiv RetTensorIR (𝓡 3) Φ (κ q) z) =
        g.inner (Ψ (κ q)) (mfderiv RetTensorIR I Ψ (κ q) v) (mfderiv RetTensorIR I Ψ (κ q) z) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace RetTensorIH (retainedCore f R) := retainedCoreChartedSpace I Fact.out hδ f hf hdisj R
  let : ChartedSpace RetTensorGE3 RetTensorGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ RetTensorGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let hB := (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (c * precision b.val.1)⁻¹) := halfClosedIntervalChartedSpace hB
  let κ := finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le
  let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
  let Ψ := retainedCoreDomainMap f R U hRet
  have hκ : ContMDiff RetTensorIR RetTensorIR ∞ κ := finiteRetainedCollarCoreMap_contMDiff I Fact.out transitionEnd_pos hδ f hf hdisj hs R b hB (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le
  have hΦ : ContMDiff RetTensorIR (𝓡 3) ∞ Φ := (finiteRetainedCoreInclusion_isSmoothEmbedding I Fact.out transitionEnd_pos hδ f hf hdisj hs R).contMDiff
  have hΨ : ContMDiff RetTensorIR I ∞ Ψ := (retainedCoreDomainMap_isSmoothEmbedding I Fact.out hδ f hf hdisj hs R U hRet).contMDiff
  dsimp only
  intro q v z
  have hb : Surjective (mfderiv RetTensorIR RetTensorIR κ q) :=
    (finiteRetainedCollarCoreMap_mfderiv_bijective I Fact.out transitionEnd_pos hδ f hf hdisj hs R b hB
      (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le q).2
  obtain ⟨v₀, rfl⟩ := hb v
  obtain ⟨z₀, rfl⟩ := hb z
  have hΦd (u : TangentSpace RetTensorIR q) :
      mfderiv RetTensorIR (𝓡 3) (Φ ∘ κ) q u =
        mfderiv RetTensorIR (𝓡 3) Φ (κ q) (mfderiv RetTensorIR RetTensorIR κ q u) :=
    congrArg (fun A : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] RetTensorGE3 => A u)
      (mfderiv_comp q (hΦ.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp)))
  have hΨd (u : TangentSpace RetTensorIR q) :
      mfderiv RetTensorIR I (Ψ ∘ κ) q u =
        mfderiv RetTensorIR I Ψ (κ q) (mfderiv RetTensorIR RetTensorIR κ q u) :=
    congrArg (fun A : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] E => A u)
      (mfderiv_comp q (hΨ.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp)))
  have h := finiteFullPreparedMetric_closed_collar I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b q v₀ z₀
  rw [hΦd, hΦd, hΨd, hΨd] at h
  exact h
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullMetricRetainedCollar.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullMetricRetainedCore.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev FullCoreTensorGE3 := EuclideanSpace ℝ (Fin 3)
private abbrev FullCoreTensorGIC := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace FullCoreTensorGE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private local instance : NeZero (Module.finrank ℝ FullCoreTensorGE3) := ⟨by simp⟩
private local instance {B : ℝ} {hB : 0 < B} : T2Space (InsertionQuotient hB) :=
  radialCapAttachment_t2Space transitionEnd_pos hB
private abbrev FullCoreTensorIH := ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)
private abbrev FullCoreTensorIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev FullCoreTensorS2 := Metric.sphere (0 : FullCoreTensorGE3) 1
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FullCoreTensorGIC I ∞ (f i))
local notation "FullCoreTensorGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "FullCoreTensorGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "FullCoreTensorGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "FullCoreTensorGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem finiteFullPreparedMetric_retainedCore_interior (p : retainedCore f R)
    (hp : p.val.val ∈ interior (cutCore f)) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace FullCoreTensorIH (retainedCore f R) := retainedCoreChartedSpace I Fact.out hδ f hf hdisj R
    let : ChartedSpace FullCoreTensorGE3 FullCoreTensorGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullCoreTensorGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
    let Ψ := retainedCoreDomainMap f R U hRet
    ∀ (v z : TangentSpace FullCoreTensorIR p),
      gRet.inner (Φ p) (mfderiv FullCoreTensorIR (𝓡 3) Φ p v) (mfderiv FullCoreTensorIR (𝓡 3) Φ p z) =
        g.inner (Ψ p) (mfderiv FullCoreTensorIR I Ψ p v) (mfderiv FullCoreTensorIR I Ψ p z) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace FullCoreTensorIH (retainedCore f R) := retainedCoreChartedSpace I Fact.out hδ f hf hdisj R
  let : ChartedSpace FullCoreTensorGE3 FullCoreTensorGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullCoreTensorGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
  let Ψ := retainedCoreDomainMap f R U hRet
  dsimp only
  intro v z
  have hd : mfderiv FullCoreTensorIR (𝓡 3) Φ p =
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj)
        (⟨p.val.val, hp⟩ : coreInteriorDomain f)).comp (mfderiv FullCoreTensorIR I Ψ p) :=
    finiteRetainedCoreInclusion_mfderiv_interior I Fact.out transitionEnd_pos hδ f hf hdisj hs R U hRet p hp
  change gRet.inner (Φ p) (mfderiv FullCoreTensorIR (𝓡 3) Φ p v) (mfderiv FullCoreTensorIR (𝓡 3) Φ p z) =
    g.inner (Ψ p) (mfderiv FullCoreTensorIR I Ψ p v) (mfderiv FullCoreTensorIR I Ψ p z)
  rw [hd]
  exact finiteFullPreparedMetric_original_inner I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    ⟨p.val.val, hp⟩ p.property (mfderiv FullCoreTensorIR I Ψ p v) (mfderiv FullCoreTensorIR I Ψ p z)

theorem finiteFullPreparedMetric_retainedCore_inner :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace FullCoreTensorIH (retainedCore f R) := retainedCoreChartedSpace I Fact.out hδ f hf hdisj R
    let : ChartedSpace FullCoreTensorGE3 FullCoreTensorGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullCoreTensorGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
    let Ψ := retainedCoreDomainMap f R U hRet
    ∀ (p : retainedCore f R) (v z : TangentSpace FullCoreTensorIR p),
      gRet.inner (Φ p) (mfderiv FullCoreTensorIR (𝓡 3) Φ p v) (mfderiv FullCoreTensorIR (𝓡 3) Φ p z) =
        g.inner (Ψ p) (mfderiv FullCoreTensorIR I Ψ p v) (mfderiv FullCoreTensorIR I Ψ p z) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace FullCoreTensorIH (retainedCore f R) := retainedCoreChartedSpace I Fact.out hδ f hf hdisj R
  let : ChartedSpace FullCoreTensorGE3 FullCoreTensorGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullCoreTensorGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
  let Ψ := retainedCoreDomainMap f R U hRet
  dsimp only
  intro p v z
  by_cases hp : p.val.val ∈ interior (cutCore f)
  · exact finiteFullPreparedMetric_retainedCore_interior I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w p hp v z
  · have hfront : p.val ∈ range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
      rw [range_cuttingSphereAttachment hδ f hf hdisj]
      exact ⟨subset_closure p.val.property, hp⟩
    obtain ⟨⟨b, y⟩, he⟩ := hfront
    have hb : cuttingSphereComponent hδ f hf hdisj b ∈ R :=
      (cuttingSphere_mem_retainedCore_iff hδ f hf hdisj R b y).mp (he.symm ▸ p.property)
    let b' : FullCoreTensorGB := ⟨b, hb⟩
    let hB := (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1
    let q : FullCoreTensorS2 × Ico (0 : ℝ) (c * precision b.1)⁻¹ := (y, ⟨0, le_rfl, hB⟩)
    let κ := finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b' (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).2.le
    have hq : κ q = p := Subtype.ext
      ((finiteRetainedCollarCoreMap_zero transitionEnd_pos hδ f hf hdisj R b'
        (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).2.le hB y).trans he)
    have h : ∀ (v' z' : TangentSpace FullCoreTensorIR (κ q)),
        gRet.inner (Φ (κ q)) (mfderiv FullCoreTensorIR (𝓡 3) Φ (κ q) v') (mfderiv FullCoreTensorIR (𝓡 3) Φ (κ q) z') =
          g.inner (Ψ (κ q)) (mfderiv FullCoreTensorIR I Ψ (κ q) v') (mfderiv FullCoreTensorIR I Ψ (κ q) z') :=
      finiteFullPreparedMetric_retainedCore_collar I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b' q
    rw [hq] at h
    exact h v z
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullMetricRetainedCore.lean ======
