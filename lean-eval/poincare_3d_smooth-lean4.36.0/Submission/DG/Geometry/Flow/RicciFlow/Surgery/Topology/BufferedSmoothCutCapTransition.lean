-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ClopenOrientation.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapSelectedOrientation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedSmoothCutCapTransition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapDecomposition
import Submission.DG.Topology.Manifold.SmoothOrientationOpen
import Submission.DG.Topology.Manifold.SmoothOrientationComposition
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapBallOrientation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SphericalCappingCompletion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedBoundaryOrientation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedCutCapPresentation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CappingReparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ClopenOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M]
variable (U : Opens M) (hU : IsClosed (U : Set M))

theorem clopenSumDiffeomorph_mfderiv
    (p : U ⊕ (⟨(U : Set M)ᶜ, hU.isOpen_compl⟩ : Opens M)) :
    mfderiv I I (clopenSumDiffeomorph I U hU) p = ContinuousLinearMap.id ℝ E := by
  let V : Opens M := ⟨(U : Set M)ᶜ, hU.isOpen_compl⟩
  let D := clopenSumDiffeomorph I U hU
  cases p with
  | inl q =>
    have hι : ContMDiff I I ∞ (Sum.inl : U → U ⊕ V) := ContMDiff.inl
    have hc := mfderiv_comp (f := (Sum.inl : U → U ⊕ V)) (g := D) q
      (D.contMDiff.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
    rw [mfderiv_sumInl (p := Sum.inl q)] at hc
    have hc' : (mfderiv I I (D ∘ (Sum.inl : U → U ⊕ V)) q : E →L[ℝ] E) =
        mfderiv I I D (Sum.inl q) := hc
    have hv : (mfderiv I I (D ∘ (Sum.inl : U → U ⊕ V)) q : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := DifferentialGeometry.mfderiv_subtype_val (I := I) U q
    exact hc'.symm.trans hv
  | inr q =>
    have hι : ContMDiff I I ∞ (Sum.inr : V → U ⊕ V) := ContMDiff.inr
    have hc := mfderiv_comp (f := (Sum.inr : V → U ⊕ V)) (g := D) q
      (D.contMDiff.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
    rw [mfderiv_sumInr] at hc
    have hc' : (mfderiv I I (D ∘ (Sum.inr : V → U ⊕ V)) q : E →L[ℝ] E) =
        mfderiv I I D (Sum.inr q) := hc
    have hv : (mfderiv I I (D ∘ (Sum.inr : V → U ⊕ V)) q : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := DifferentialGeometry.mfderiv_subtype_val (I := I) V q
    exact hc'.symm.trans hv

theorem clopenSumDiffeomorph_symm_mfderiv (p : M) :
    mfderiv I I (clopenSumDiffeomorph I U hU).symm p = ContinuousLinearMap.id ℝ E := by
  let D := clopenSumDiffeomorph I U hU
  have hc := mfderiv_comp (f := D.symm) (g := D) p
    (D.contMDiff.mdifferentiableAt (by simp)) (D.symm.contMDiff.mdifferentiableAt (by simp))
  rw [clopenSumDiffeomorph_mfderiv] at hc
  have hc' : (mfderiv I I (D ∘ D.symm) p : E →L[ℝ] E) = mfderiv I I D.symm p := hc
  have hm : D ∘ D.symm = id := funext D.apply_symm_apply
  let d : (M → M) → (E →L[ℝ] E) := fun g => mfderiv I I g p
  have hd : (mfderiv I I (D ∘ D.symm) p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    (congrArg d hm).trans (mfderiv_id (I := I) (x := p))
  exact hc'.symm.trans hd

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

def clopenSumSmoothOrientation (o : SmoothOrientation I M) :
    SmoothOrientation I (U ⊕ (⟨(U : Set M)ᶜ, hU.isOpen_compl⟩ : Opens M)) :=
  pullbackSmoothOrientation I I (clopenSumDiffeomorph I U hU)
    (clopenSumDiffeomorph I U hU).contMDiff
    (fun p => ((clopenSumDiffeomorph I U hU).mfderivToContinuousLinearEquiv (by simp) p).bijective) o

theorem clopenSumSmoothOrientation_apply (o : SmoothOrientation I M)
    (p : U ⊕ (⟨(U : Set M)ᶜ, hU.isOpen_compl⟩ : Opens M)) :
    (clopenSumSmoothOrientation I U hU o).val p = o.val (clopenSumDiffeomorph I U hU p) := by
  let D := clopenSumDiffeomorph I U hU
  let e := differentialEquivOfBijective I I D
    (fun x => (D.mfderivToContinuousLinearEquiv (by simp) x).bijective) p
  have he : e = ContinuousLinearEquiv.refl ℝ E := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun A : E →L[ℝ] E => A v) (clopenSumDiffeomorph_mfderiv I U hU p)
  change tangentOrientationEquiv e.symm.toLinearEquiv (o.val (D p)) = o.val (D p)
  rw [he]
  exact tangentOrientationEquiv_refl (o.val (D p))

theorem clopenSumSmoothOrientation_pushforward (o : SmoothOrientation I M)
    (p : U ⊕ (⟨(U : Set M)ᶜ, hU.isOpen_compl⟩ : Opens M)) :
    tangentOrientationEquiv (differentialEquivOfBijective I I (clopenSumDiffeomorph I U hU)
      (fun x => ((clopenSumDiffeomorph I U hU).mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
        ((clopenSumSmoothOrientation I U hU o).val p) = o.val (clopenSumDiffeomorph I U hU p) :=
  pullbackSmoothOrientation_pushforward I I (clopenSumDiffeomorph I U hU)
    (clopenSumDiffeomorph I U hU).contMDiff
    (fun x => ((clopenSumDiffeomorph I U hU).mfderivToContinuousLinearEquiv (by simp) x).bijective) o p

theorem clopenSumSmoothOrientation_symm_preserves (o : SmoothOrientation I M) (p : M) :
    tangentOrientationEquiv (differentialEquivOfBijective I I (clopenSumDiffeomorph I U hU).symm
      (fun x => ((clopenSumDiffeomorph I U hU).symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
        (o.val p) = (clopenSumSmoothOrientation I U hU o).val ((clopenSumDiffeomorph I U hU).symm p) := by
  let D := clopenSumDiffeomorph I U hU
  let e := differentialEquivOfBijective I I D.symm
    (fun x => (D.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) p
  have he : e = ContinuousLinearEquiv.refl ℝ E := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun A : E →L[ℝ] E => A v) (clopenSumDiffeomorph_symm_mfderiv I U hU p)
  change tangentOrientationEquiv e.toLinearEquiv (o.val p) = _
  rw [he]
  have hr : tangentOrientationEquiv (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv (o.val p) = o.val p :=
    tangentOrientationEquiv_refl (o.val p)
  exact hr.trans ((congrArg o.val (D.apply_symm_apply p).symm).trans
    (clopenSumSmoothOrientation_apply I U hU o (D.symm p)).symm)
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ClopenOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapSelectedOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ball (L : ℝ) := {x : E3 // ‖x‖ ≤ L}
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ER := E2 × EuclideanSpace ℝ (Fin 1)
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph IC I ∞ (f i))
local notation "OrientedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

theorem exists_finiteCapSelectedSmoothOrientations
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ E3 (Fin (Module.finrank ℝ E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
        (∀ b, oE b = (Module.finBasis ℝ E3).orientation ∨ oE b = -(Module.finBasis ℝ E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective IR (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
            (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x).toLinearEquiv
              ((closedBallSmoothOrientation hL (oE b)).val x) =
                oQ.val (finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩) ) ∧
        (∀ p : finiteCapRetained hL hδ f hf hdisj R, oRet.val p = oQ.val p.val) ∧
        (∀ p : finiteCapDiscarded hL hδ f hf hdisj R, oDisc.val p = oQ.val p.val) ∧
        (∀ p : finiteCapRetained hL hδ f hf hdisj R, oSum.val (Sum.inl p) = oRet.val p) ∧
        (∀ p : finiteCapDiscarded hL hδ f hf hdisj R, oSum.val (Sum.inr p) = oDisc.val p) ∧
        (∀ p : finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R,
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) (𝓡 3) F
            (fun x => (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
              (oSum.val p) = oQ.val (F p)) ∧
        ∀ p : OrientedQ,
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) (𝓡 3) F.symm
            (fun x => (F.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
              (oQ.val p) = oSum.val (F.symm p) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold IR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  obtain ⟨oE, oQ, hsign, hcollar, hOld, hCap, hCore, hBall⟩ :=
    exists_finiteCapSmoothOrientation_preserving_core_and_caps I hdim hL hδ f hf hdisj hs o
  let Ret := finiteCapRetained hL hδ f hf hdisj R
  let Disc := finiteCapDiscarded hL hδ f hf hdisj R
  let hRet := (isClopen_finiteCapRetained_discarded hL hδ f hf hdisj R).1.isClosed
  let oRet := restrictSmoothOrientation (𝓡 3) Ret oQ
  let oDisc := restrictSmoothOrientation (𝓡 3) Disc oQ
  let oSum := clopenSumSmoothOrientation (𝓡 3) Ret hRet oQ
  exact ⟨oE, oQ, oRet, oDisc, oSum, hsign, hcollar, hOld, hCap, hCore, hBall,
    fun _ => rfl, fun _ => rfl,
    fun p => clopenSumSmoothOrientation_apply (𝓡 3) Ret hRet oQ (Sum.inl p),
    fun p => clopenSumSmoothOrientation_apply (𝓡 3) Ret hRet oQ (Sum.inr p),
    fun p => clopenSumSmoothOrientation_pushforward (𝓡 3) Ret hRet oQ p,
    fun p => clopenSumSmoothOrientation_symm_preserves (𝓡 3) Ret hRet oQ p⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapSelectedOrientation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedSmoothCutCapTransition.lean ======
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

include hs in
theorem exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
    letI : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
    letI : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    letI : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    ∃ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (A : (ι × Bool) → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : (ι × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b, A b = LinearIsometryEquiv.refl ℝ ThreeSpace ∨ A b = LinearIsometryEquiv.neg ℝ) ∧
      (∀ b x, (B b x : ThreeSpace) = A b x) ∧
      ∃ X : SmoothCutCapTransition (OrientedThreeStage.ofSmoothOrientation M o)
        (OrientedThreeStage.ofSmoothOrientation Ret oRet)
        (OrientedThreeStage.ofSmoothOrientation Disc oDisc)
        (OrientedThreeStage.ofSmoothOrientation Q oQ),
        X.trace = (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
          (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary ∧
          X.boundaryFrameReversing := by
  classical
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
  let : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) := cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  obtain ⟨oE, oQ, oRet, oDisc, oSum, _, hmatched, _, _, hcore, hcap, hret, hdisc, hsuml, hsumr, _, hpres⟩ :=
    exists_finiteCapSelectedSmoothOrientations ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R o
  choose A B a hchoice hB ha hboundary hA using fun b : ι × Bool =>
    exists_cap_reparametrization_map_orientation
      (Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three) (oE b)) b.2
  let E := (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
    (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary
  let P := OrientedThreeStage.ofSmoothOrientation M o
  let Qs := OrientedThreeStage.ofSmoothOrientation Ret oRet
  let Ds := OrientedThreeStage.ofSmoothOrientation Disc oDisc
  let Ns := OrientedThreeStage.ofSmoothOrientation Q oQ
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  let X : SmoothCutCapTransition P Qs Ds Ns :=
    { trace := E
      source_nonempty := (show Nonempty M from inferInstance)
      tube_smooth := by
        let : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
        intro i
        exact originalTubularMap_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
          (hδ i) (hδ1 i) (f i) (hf i) (hs i)
      coreCharts := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
      coreSmooth := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
      core_induced := bufferedCutCore_isSmoothEmbedding hδ hδ1 f hf hdisj hs
      core_boundary := bufferedCutCore_boundary hδ hδ1 f hf hdisj hs
      core_inclusion_smooth := Capping.ofBufferedFiniteCaps_coreInclusion_isSmoothEmbedding hL hδ hδ1 f hf hdisj hs
      ballCharts := threeBallChartedSpace
      ballSmooth := threeBall_isManifold
      ball_induced := isSmoothEmbedding_threeBall_inclusion
      ball_boundary := threeBall_boundary_eq_sphere
      cap_smooth := fun b => isSmoothEmbedding_diffeomorph_precomp _
        (Capping.ofBufferedFiniteCaps_cap_isSmoothEmbedding hL hδ hδ1 f hf hdisj hs b) (B b)
      attaching := a
      attaching_eq := fun _ => rfl
      core_positive := fun x _ =>
        Capping.ofBufferedFiniteCaps_core_positive_of_preserving_orientation
          hL hδ hδ1 f hf hdisj hs o oQ hcore x
      cap_positive := fun b x _ =>
        cap_positive_of_preserving_orientation hL
          (fun y => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
          (finiteCapInclusion_ball_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs b)
          (oE b) oQ (A b) (B b) b.2 (hB b) (hA b) (hcap b) x
      presentation := (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj R).symm
      presentation_eq := rfl
      presentation_positive := by
        intro x
        change Q at x
        let F := (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj R).symm
        let J : ThreeSpace ≃ₗ[ℝ] ThreeSpace :=
          (differentialEquivOfBijective ThreeModel ThreeModel F
            (fun y => (F.mfderivToContinuousLinearEquiv (by simp) y).bijective) x).toLinearEquiv
        have hh := DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
          finrank_threeSpace_eq_three (LinearEquiv.refl ℝ ThreeSpace) J (oQ.val x)
          (tangentOrientationEquiv_refl (oQ.val x)) (hpres x)
        have htarget : Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three)
            (oSum.val (F x)) = match F x with
              | Sum.inl q => Qs.orientation.orientation q
              | Sum.inr d => Ds.orientation.orientation d := by
          cases hfx : F x with
          | inl q =>
            change Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three)
                (oSum.val (Sum.inl q)) = (TangentOrientationSection.ofSmoothOrientation oRet).orientation q
            rw [hsuml]
            exact (TangentOrientationSection.ofSmoothOrientation_apply oRet q).symm
          | inr d =>
            change Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three)
                (oSum.val (Sum.inr d)) = (TangentOrientationSection.ofSmoothOrientation oDisc).orientation d
            rw [hsumr]
            exact (TangentOrientationSection.ofSmoothOrientation_apply oDisc d).symm
        refine ⟨(F.mfderivToContinuousLinearEquiv (by simp) x).bijective, ?_⟩
        change Orientation.map (Fin 3) J ((TangentOrientationSection.ofSmoothOrientation oQ).orientation x) = _
        rw [TangentOrientationSection.ofSmoothOrientation_apply]
        apply hh.trans
        convert htarget using 2
        cases F x <;> rfl }
  refine ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB, X, rfl, ?_⟩
  apply (X.boundaryFrameReversing_iff_tubeFrame).mpr
  intro b z v w
  exact buffered_boundary_orientation_signed hδ hδ1 f hf hdisj hs hL b o (oE b)
    (A b) (a b) (ha b) (hA b) (hmatched b) z v w

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BufferedSmoothCutCapTransition.lean ======
