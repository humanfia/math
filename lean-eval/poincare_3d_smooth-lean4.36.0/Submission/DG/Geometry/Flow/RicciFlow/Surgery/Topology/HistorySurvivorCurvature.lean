-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFootprint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorCurvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import Submission.DG.Geometry.Metric.Pullback.LocalComposition
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Topology.Manifold.ContMDiff.OpenSubtype
import Submission.DG.Topology.Manifold.SmoothEmbeddingFromOpen
import Submission.DG.Topology.Manifold.SmoothEmbeddingOpenTarget
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarTime
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFootprint.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold Bundle TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

theorem backwardSurvivorTerminalFaceMap_isOpenEmbedding :
    _root_.Topology.IsOpenEmbedding (H.backwardSurvivorTerminalFaceMap first i hle) :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective
    (H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hle).isLocalHomeomorph
    (H.backwardSurvivorTerminalFaceMap_injective first i hle)

theorem image_preimage_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) :
    H.backwardSurvivorTerminalFaceMap first i hle ''
      (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) = K := by
  apply image_preimage_eq_of_subset
  intro x hx
  exact (H.mem_range_backwardSurvivorTerminalFaceMap_iff first i hle x).mpr (htrace x hx)

theorem isCompact_preimage_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen) (hK : IsCompact K)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) :
    IsCompact (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) := by
  rw [(H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).isEmbedding.isCompact_iff]
  rw [H.image_preimage_backwardSurvivorTerminalFaceMap first i hle K htrace]
  exact hK

theorem isConnected_preimage_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen) (hK : IsConnected K)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) :
    IsConnected (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) := by
  have he := H.image_preimage_backwardSurvivorTerminalFaceMap first i hle K htrace
  refine ⟨?_, ?_⟩
  · have hne : (H.backwardSurvivorTerminalFaceMap first i hle ''
        (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K)).Nonempty := he.symm ▸ hK.nonempty
    exact hne.of_image
  · apply (_root_.Topology.IsInducing.isPreconnected_image
      (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).isInducing).mp
    simpa only [he] using hK.isPreconnected

theorem preimage_interior_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' interior K =
      interior (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) :=
  IsOpenMap.preimage_interior_eq_interior_preimage
    (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).isOpenMap
    (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).continuous K

def backwardSurvivorFootprintInterior
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    Opens (H.backwardSurvivorTerminalFace first i hle) :=
  ⟨H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' interior K,
    isOpen_interior.preimage
      (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).continuous⟩

def backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    H.backwardSurvivorFootprintInterior first i hle K →
      (H.event i).incoming.terminalRegularOpen :=
  H.backwardSurvivorTerminalFaceMap first i hle ∘ Subtype.val

theorem backwardSurvivorFootprintMap_isLocalDiffeomorph
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    IsLocalDiffeomorph ThreeModel ThreeModel ∞
      (H.backwardSurvivorFootprintMap first i hle K) := by
  intro x
  exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := ThreeModel)
    (H.backwardSurvivorFootprintInterior first i hle K) x).comp ThreeModel _
      (H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hle x.val)

theorem backwardSurvivorFootprintMap_injective
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    Function.Injective (H.backwardSurvivorFootprintMap first i hle K) :=
  (H.backwardSurvivorTerminalFaceMap_injective first i hle).comp Subtype.val_injective

theorem range_backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) :
    range (H.backwardSurvivorFootprintMap first i hle K) = interior K := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    obtain ⟨y, hy⟩ := (H.mem_range_backwardSurvivorTerminalFaceMap_iff first i hle x).mpr
      (htrace x (interior_subset hx))
    exact ⟨⟨y, by change H.backwardSurvivorTerminalFaceMap first i hle y ∈ interior K
                  rwa [hy]⟩, hy⟩

theorem backwardSurvivorTerminalFaceMetric_restrict_footprint_terminal
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    (H.backwardSurvivorTerminalFaceMetric first i hle (H.time i.succ)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K) =
      localPullMetric (H.event i).terminal.metric (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) := by
  rw [H.backwardSurvivorTerminalFaceMetric_terminal]
  rw [← DifferentialGeometry.localPullMetric_subtype_val]
  exact DifferentialGeometry.localPullMetric_comp _ _ _ _ _ _

private local instance : SigmaCompactSpace (H.backwardSurvivorDomain first i.castSucc hle) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorDomain first i.castSucc hle).isOpen)

private local instance : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorTerminalFace first i hle).isOpen)

private local instance (K : Set (H.event i).incoming.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorFootprintInterior first i hle K) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K).isOpen)

theorem exists_backwardSurvivorFootprint_isSolutionOn
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    ∃ G : ℝ → SmoothRiemannianMetric ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
        (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
        (fun q : ℝ × H.backwardSurvivorFootprintInterior first i hle K =>
          (⟨q.2, (G q.1).inner q.2⟩ : TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
            (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
        (Icc (H.time first) (H.time i.succ) ×ˢ univ) ∧
      IsSolutionOn ({ base := { metric := G } } :
        SolutionOn (I := ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)
          (RealTimeInterval.closed (H.time first) (H.time i.succ)
            (H.time_strictMono.monotone (hle.trans i.castSucc_lt_succ.le)))) := by
  obtain ⟨F, hslabs, hlast, hsm, hsol⟩ :=
    H.exists_backwardSurvivorTerminal_isSolutionOn first i hle
  let V := H.backwardSurvivorFootprintInterior first i hle K
  refine ⟨fun t => (F t).restrictOpen V, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hf hl t ht
    dsimp only
    rw [hslabs j hf hl t ht]
  · intro t ht
    dsimp only
    rw [hlast t ht]
  · dsimp only
    rw [hlast _ ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩]
    exact H.backwardSurvivorTerminalFaceMetric_restrict_footprint_terminal first i hle K
  · apply metricCLMSection_jointContMDiffOn_of_chartGram_on
      (fun t => (F t).restrictOpen V) _
    intro p j k
    apply chartGramMatrix_joint_contMDiffOn_of_pullback F _ hsm
      (fun t => (F t).restrictOpen V) Subtype.val contMDiff_subtype_val
    intro t ht x v w
    simp only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]
  · let _ : IsManifold ThreeModel 1 V := IsManifold.of_le (n := ∞) (by decide)
    exact DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen _ hsol V

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

def backwardSurvivorFootprintPoint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K) :
    H.backwardSurvivorFootprintInterior first i hle K :=
  ⟨⟨⟨p.val, htrace p (interior_subset hp)⟩, p.property⟩, hp⟩

@[simp] theorem backwardSurvivorFootprintMap_point
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K) :
    H.backwardSurvivorFootprintMap first i hle K
      (H.backwardSurvivorFootprintPoint first i hle K htrace p hp) = p := rfl

theorem terminal_closedBall_subset_range_backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (R : ℝ≥0)
    (hball : {x | riemannianEDistOf (H.event i).terminal.metric p x ≤ R} ⊆ interior K) :
    {x | riemannianEDistOf (H.event i).terminal.metric p x ≤ R} ⊆
      range (H.backwardSurvivorFootprintMap first i hle K) := by
  rw [H.range_backwardSurvivorFootprintMap first i hle K htrace]
  exact hball

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

variable {X : Type*}

def backwardSurvivorFootprintLift
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K) :
    X → H.backwardSurvivorFootprintInterior first i hle K := fun x =>
  H.backwardSurvivorFootprintPoint first i hle K htrace (F x) (hF (mem_range_self x))

@[simp] theorem backwardSurvivorFootprintMap_lift
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K) (x : X) :
    H.backwardSurvivorFootprintMap first i hle K
      (H.backwardSurvivorFootprintLift first i hle K htrace F hF x) = F x := rfl

@[simp] theorem backwardSurvivorFootprintMap_comp_lift
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K) :
    H.backwardSurvivorFootprintMap first i hle K ∘
      H.backwardSurvivorFootprintLift first i hle K htrace F hF = F := rfl

theorem backwardSurvivorFootprintLift_unique
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K)
    (L : X → H.backwardSurvivorFootprintInterior first i hle K)
    (hL : H.backwardSurvivorFootprintMap first i hle K ∘ L = F) :
    L = H.backwardSurvivorFootprintLift first i hle K htrace F hF := by
  funext x
  apply H.backwardSurvivorFootprintMap_injective first i hle K
  exact congrFun hL x

variable {E XH : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace X] [ChartedSpace XH X]

theorem backwardSurvivorFootprintLift_contMDiff
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K)
    {n : ℕ∞ω} (hsmooth : ContMDiff I ThreeModel n F) :
    ContMDiff I ThreeModel n (H.backwardSurvivorFootprintLift first i hle K htrace F hF) := by
  apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
    (H.backwardSurvivorFootprintInterior first i hle K) _).mp
  apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
    (H.backwardSurvivorTerminalFace first i hle) _).mp
  apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
    (H.backwardSurvivorDomain first i.castSucc hle) _).mp
  change ContMDiff I ThreeModel n (Subtype.val ∘ F)
  exact contMDiff_subtype_val.comp hsmooth

theorem backwardSurvivorFootprintLift_isSmoothEmbedding
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K)
    (hemb : IsSmoothEmbedding I ThreeModel ∞ F) :
    IsSmoothEmbedding I ThreeModel ∞
      (H.backwardSurvivorFootprintLift first i hle K htrace F hF) := by
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I ThreeModel
    (H.backwardSurvivorFootprintInterior first i hle K)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I ThreeModel
    (H.backwardSurvivorTerminalFace first i hle)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I ThreeModel
    (H.backwardSurvivorDomain first i.castSucc hle)
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen I ThreeModel
    (H.event i).incoming.terminalRegularOpen F hemb

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {i : Fin H.eventCount} {hle : first ≤ i.castSucc}

variable {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]

private theorem localPullMetric_footprint_restrict_eq
    (g : SmoothRiemannianMetric ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (K₁ K₂ : Set (H.event i).incoming.terminalRegularOpen)
    (Φ₁ : X → H.backwardSurvivorFootprintInterior first i hle K₁)
    (Φ₂ : X → H.backwardSurvivorFootprintInterior first i hle K₂)
    (hΦ₁ : IsLocalDiffeomorph I ThreeModel ∞ Φ₁)
    (hΦ₂ : IsLocalDiffeomorph I ThreeModel ∞ Φ₂)
    (hcomp : H.backwardSurvivorFootprintMap first i hle K₁ ∘ Φ₁ =
      H.backwardSurvivorFootprintMap first i hle K₂ ∘ Φ₂) :
    localPullMetric (g.restrictOpen (H.backwardSurvivorFootprintInterior first i hle K₁))
      Φ₁ hΦ₁ =
    localPullMetric (g.restrictOpen (H.backwardSurvivorFootprintInterior first i hle K₂))
      Φ₂ hΦ₂ := by
  have heq : (Subtype.val ∘ Φ₁ : X → H.backwardSurvivorTerminalFace first i hle) =
      Subtype.val ∘ Φ₂ := by
    funext x
    apply H.backwardSurvivorTerminalFaceMap_injective first i hle
    exact congrFun hcomp x
  rw [← localPullMetric_subtype_val g (H.backwardSurvivorFootprintInterior first i hle K₁),
    ← localPullMetric_subtype_val g (H.backwardSurvivorFootprintInterior first i hle K₂)]
  rw [localPullMetric_comp g Subtype.val Φ₁ _ hΦ₁
      (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hΦ₁),
    localPullMetric_comp g Subtype.val Φ₂ _ hΦ₂
      (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hΦ₂)]
  congr 1

theorem localPullMetric_backwardSurvivorFootprint_eq
    (K₁ K₂ : Set (H.event i).incoming.terminalRegularOpen)
    (G₁ : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K₁))
    (G₂ : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K₂))
    (hslabs₁ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ i.castSucc), ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      G₁ t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₁))
    (hslabs₂ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ i.castSucc), ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      G₂ t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₂))
    (hlast₁ : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G₁ t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₁))
    (hlast₂ : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G₂ t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₂))
    (Φ₁ : X → H.backwardSurvivorFootprintInterior first i hle K₁)
    (Φ₂ : X → H.backwardSurvivorFootprintInterior first i hle K₂)
    (hΦ₁ : IsLocalDiffeomorph I ThreeModel ∞ Φ₁)
    (hΦ₂ : IsLocalDiffeomorph I ThreeModel ∞ Φ₂)
    (hcomp : H.backwardSurvivorFootprintMap first i hle K₁ ∘ Φ₁ =
      H.backwardSurvivorFootprintMap first i hle K₂ ∘ Φ₂)
    {t : ℝ} (ht : t ∈ Icc (H.time first) (H.time i.succ)) :
    localPullMetric (G₁ t) Φ₁ hΦ₁ = localPullMetric (G₂ t) Φ₂ hΦ₂ := by
  by_cases hlast : H.time i.castSucc ≤ t
  · rw [hlast₁ t ⟨hlast, ht.2⟩, hlast₂ t ⟨hlast, ht.2⟩]
    exact localPullMetric_footprint_restrict_eq _ K₁ K₂ Φ₁ Φ₂ hΦ₁ hΦ₂ hcomp
  have hti : t < H.time i.castSucc := lt_of_not_ge hlast
  let tH : Icc (0 : ℝ) H.horizon :=
    ⟨t, (H.time_nonneg first).trans ht.1, ht.2.trans (H.time_le_horizon_at i.succ)⟩
  let k := H.activeStage tH
  have hk : k < i.castSucc := by
    apply H.time_strictMono.lt_iff_lt.mp
    exact (H.activeStage_time_le tH).trans_lt hti
  have hkfirst : first ≤ k := H.le_activeStage tH first ht.1
  let j : Fin H.eventCount := ⟨k.val, by have := i.isLt; change k.val < H.eventCount; omega⟩
  have hjnext : j.succ ≤ i.castSucc := by
    change k.val + 1 ≤ i.val
    exact hk
  have htj : t ∈ Icc (H.time j.castSucc) (H.time j.succ) :=
    ⟨H.activeStage_time_le tH,
      (H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)).le⟩
  rw [hslabs₁ j hkfirst hjnext t htj, hslabs₂ j hkfirst hjnext t htj]
  exact localPullMetric_footprint_restrict_eq _ K₁ K₂ Φ₁ Φ₂ hΦ₁ hΦ₂ hcomp

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFootprint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorCurvature.lean ======
section


noncomputable section
open Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {H : ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

private local instance : IsManifold ThreeModel 1 (H.backwardSurvivorDomain first i.castSucc hle) :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold ThreeModel 1 (H.backwardSurvivorTerminalFace first i hle) :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance (K : Set (H.event i).incoming.terminalRegularOpen) :
    IsManifold ThreeModel 1 (H.backwardSurvivorFootprintInterior first i hle K) :=
  IsManifold.of_le (n := ∞) (by decide)

include hle in
private theorem exists_closed_stage_of_mem_Icc
    {t : ℝ} (ht : t ∈ Icc (H.time first) (H.time i.succ)) :
    ∃ j : Fin H.eventCount, first ≤ j.castSucc ∧ j.castSucc ≤ i.castSucc ∧
      t ∈ Icc (H.time j.castSucc) (H.time j.succ) := by
  by_cases hlast : H.time i.castSucc ≤ t
  · exact ⟨i, hle, le_rfl, hlast, ht.2⟩
  have hti : t < H.time i.castSucc := lt_of_not_ge hlast
  let tH : Icc (0 : ℝ) H.horizon :=
    ⟨t, (H.time_nonneg first).trans ht.1, ht.2.trans (H.time_le_horizon_at i.succ)⟩
  let k := H.activeStage tH
  have hk : k < i.castSucc := by
    apply H.time_strictMono.lt_iff_lt.mp
    exact (H.activeStage_time_le tH).trans_lt hti
  have hkfirst : first ≤ k := H.le_activeStage tH first ht.1
  let j : Fin H.eventCount := ⟨k.val, by have := i.isLt; change k.val < H.eventCount; omega⟩
  have hj : j.castSucc = k := rfl
  have hn := H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)
  refine ⟨j, hkfirst, hk.le, H.activeStage_time_le tH, ?_⟩
  exact hn.le

private theorem rmNorm_footprint_slab
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc)
    (t : ℝ) (x : H.backwardSurvivorFootprintInterior first i hle K) :
    Real.sqrt (normSq0S
      (((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) x 4
      (metricRm04At (((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) x)) =
      Real.sqrt (normSq0S ((H.event j).terminal.extendedMetric t)
        (H.backwardSurvivorTerminalMap first i.castSucc hle j hf hl x.val.val) 4
        (metricRm04At ((H.event j).terminal.extendedMetric t)
          (H.backwardSurvivorTerminalMap first i.castSucc hle j hf hl x.val.val))) := by
  rw [rmNormSq_restrictOpen, rmNormSq_restrictOpen]
  change Real.sqrt (normSq0S (localPullMetric _ _ _) _ 4 (metricRm04At (localPullMetric _ _ _) _)) = _
  rw [normSq0S_metricRm04At_localPullMetric]

private theorem rmNorm_footprint_last
    (K : Set (H.event i).incoming.terminalRegularOpen) (t : ℝ)
    (x : H.backwardSurvivorFootprintInterior first i hle K) :
    Real.sqrt (normSq0S
      ((H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K)) x 4
      (metricRm04At ((H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K)) x)) =
      Real.sqrt (normSq0S ((H.event i).terminal.extendedMetric t)
        (H.backwardSurvivorFootprintMap first i hle K x) 4
        (metricRm04At ((H.event i).terminal.extendedMetric t)
          (H.backwardSurvivorFootprintMap first i hle K x))) := by
  rw [rmNormSq_restrictOpen]
  change Real.sqrt (normSq0S (localPullMetric _ _ _) _ 4 (metricRm04At (localPullMetric _ _ _) _)) = _
  rw [normSq0S_metricRm04At_localPullMetric]
  rfl

private theorem rmNorm_footprint_of_closed_stage_bounds
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (G : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorFootprintInterior first i hle K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
            (H.backwardSurvivorFootprintInterior first i hle K))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (B c : ℝ)
    (hB : ∀ x ∈ K, ∀ A : BackwardPointTrace H first i.castSucc hle x.val,
      ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ y : (H.event j).incoming.terminalRegularOpen, y.val = A.point j.castSucc hf hl →
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ), c ≤ t →
        Real.sqrt (normSq0S ((H.event j).terminal.extendedMetric t) y 4
          (metricRm04At ((H.event j).terminal.extendedMetric t) y)) ≤ B)
    {t : ℝ} (ht : t ∈ Icc (H.time first) (H.time i.succ)) (hct : c ≤ t)
    (z : H.backwardSurvivorFootprintInterior first i hle K) :
    Real.sqrt (normSq0S (G t) z 4 (metricRm04At (G t) z)) ≤ B := by
  let x := H.backwardSurvivorFootprintMap first i hle K z
  have hx : x ∈ K := interior_subset z.property
  let A : BackwardPointTrace H first i.castSucc hle x.val := Classical.choice z.val.val.property
  obtain ⟨j,hf,hl,htj⟩ := exists_closed_stage_of_mem_Icc (hle := hle) ht
  by_cases he : j = i
  · subst j
    rw [hlast t htj, rmNorm_footprint_last]
    exact hB x hx A i hle le_rfl x A.endpoint_eq.symm t htj hct
  · have hjnext : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      have hji : j.val ≤ i.val := hl
      have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      omega
    rw [hslabs j hf hjnext t htj, rmNorm_footprint_slab]
    apply hB x hx A j hf hl
      (H.backwardSurvivorTerminalMap first i.castSucc hle j hf hjnext z.val.val)
    · exact H.backwardSurvivorMap_eq_point first i.castSucc hle j.castSucc hf hl z.val.val A
    · exact htj
    · exact hct


private local instance (K : Set (H.event i).incoming.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorFootprintInterior first i hle K) := by
  let : SigmaCompactSpace (H.backwardSurvivorDomain first i.castSucc hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorDomain first i.castSucc hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorTerminalFace first i hle).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K).isOpen)

private local instance : SigmaCompactSpace (H.event i).incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel (H.event i).incoming.terminalRegularOpen.isOpen)

theorem ObservedHistory.exists_backwardSurvivorFootprint_curvature_bound
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (i : Fin H.eventCount) (hle : first ≤ i.castSucc)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    {Phi : ℝ → ℝ} (hPhi : Perelman.AdmissiblePinchingFunction Phi)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (hscalar : ∀ x ∈ K, metricScalarAt (H.event i).terminal.metric x ≤ 2 * Q)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {c : ℝ} (hc : H.time first ≤ c) (hcs : c ≤ H.time i.succ)
    (htime : 6 * C * (H.time i.succ - c) * Q ≤ 1) :
    range (H.backwardSurvivorFootprintMap first i hle K) = interior K ∧
    ∃ G : ℝ → SmoothRiemannianMetric ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      IsSolutionOn ({ base := { metric := G } } :
        SolutionOn (I := ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)
          (RealTimeInterval.closed c (H.time i.succ) hcs)) ∧
      ∀ t ∈ Icc c (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤
          (4 * Real.sqrt 3 * (Q + Phi (4*Q) + Phi 0)) ^ 2 := by
  have hQ : 0 < Q := hq.trans_le hqQ
  obtain ⟨G,hslabs,hlast,hterminal,_,hsol⟩ := H.exists_backwardSurvivorFootprint_isSolutionOn first i hle K
  refine ⟨H.range_backwardSurvivorFootprintMap first i hle K htrace,G,hslabs,hlast,hterminal,?_,?_⟩
  · exact isSolutionOn_timeRestrict hsol
      (fun t ht => ⟨hc.trans ht.1,ht.2⟩) (fun t ht => ⟨hc.trans_lt ht.1,ht.2⟩)
  · intro t ht z
    have hb : Real.sqrt (normSq0S (G t) z 4 (metricRm04At (G t) z)) ≤
        4 * Real.sqrt 3 * (Q + Phi (4*Q) + Phi 0) := by
      apply rmNorm_footprint_of_closed_stage_bounds K G hslabs hlast
        (4 * Real.sqrt 3 * (Q + Phi (4*Q) + Phi 0)) c ?_
        ⟨hc.trans ht.1,ht.2⟩ ht.1 z
      intro x hx A j hf hl y hy u hu hcu
      have htime' : 6 * C * (H.time i.succ - u) * Q ≤ 1 := by
        apply le_trans _ htime
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hcu _) (by positivity)) hQ.le
      have hA := fun j hf hl t ht => hbound j hf hl (A.point j.castSucc hf hl) t ht
      rcases lt_or_eq_of_le hu.2 with hus | rfl
      · have hh := A.riemannNorm_le_of_terminal_scalar_le x hq hqQ hA (hscalar x hx)
          hPhi hpinch j hf hl ⟨hu.1,hus⟩ (by nlinarith [C.coe_nonneg,hQ])
        rw [(H.event j).terminal.extendedMetric_before hus,rmNormSq_restrictOpen,hy]
        exact hh
      · rw [OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
        exact A.riemannNorm_terminal_le_of_terminal_scalar_le x hq hqQ hA (hscalar x hx)
          hPhi hpinch j hf hl y hy htime'
    exact (Real.sqrt_le_iff.mp hb).2

theorem ObservedHistory.metricScalarAt_backwardSurvivorFootprint
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (i : Fin H.eventCount) (hle : first ≤ i.castSucc)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (G : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ i.castSucc), ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (x : H.backwardSurvivorFootprintInterior first i hle K) :
    metricScalarAt (G t) x = (H.event j).incoming.flow.scalar t
      (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl x.val.val) := by
  by_cases he : j = i
  · subst j
    rw [hlast t ⟨ht.1, ht.2.le⟩, CheegerGromovCompactness.metricScalarAt_restrictOpen,
      ObservedHistory.backwardSurvivorTerminalFaceMetric, metricScalarAt_localPull,
      (H.event i).terminal.extendedMetric_before ht.2, CheegerGromovCompactness.metricScalarAt_restrictOpen,
      H.backwardSurvivorMap_last]
    rfl
  · have hjnext : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      have hji : j.val ≤ i.val := hl
      have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      omega
    rw [hslabs j hf hjnext t ⟨ht.1, ht.2.le⟩,
      CheegerGromovCompactness.metricScalarAt_restrictOpen, CheegerGromovCompactness.metricScalarAt_restrictOpen,
      ObservedHistory.backwardSurvivorSlabMetric, metricScalarAt_localPull,
      (H.event j).terminal.extendedMetric_before ht.2, CheegerGromovCompactness.metricScalarAt_restrictOpen]
    rfl


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorCurvature.lean ======
