-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Neck/RetainedVolume.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/VolumeMargin.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteVolumeDebit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.HalfBandSeparation
import Submission.DG.Geometry.Neck.HalfBandVolume
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreMaps
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Topology.Manifold.LocallyPathConnected
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricVolume

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Neck/RetainedVolume.lean ======
section


noncomputable section

open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Neck

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {ι : Type*} [Finite ι] {δ : ι → ℝ}
  (U : Opens M) (g : SmoothRiemannianMetric I U)
  (x₀ : ι → U) (order : ι → ℕ) (d : ∀ i, normalizedDatum g (x₀ i) (δ i) (order i))
  (f : ∀ i, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hOriginal : ∀ i, f i = neckAmbientMap U (d i))
  (R : Set (ConnectedComponents (cutCore f)))
  (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

include hf hdisj hOriginal in
theorem retained_core_add_negative_bands_volume_le
    (hδ : ∀ i, δ i ≤ 1 / 4)
    (hneg : ∀ i, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hdisj (i, false) ∉ R) :
    let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : LocallyPathConnectedSpace M :=
      DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
    riemannianVolumeMeasure I U g (range (retainedCoreDomainMap f R U hRet)) +
      ∑' i : ι, ENNReal.ofReal (2 * Real.pi / δ i) *
        ENNReal.ofReal ((metricScalarAt g (x₀ i)) ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure I U g
        (range (retainedCoreDomainMap f R U hRet) ∪
          ⋃ i : ι, (d i).map '' {q | q.val.2 ∈ Icc (-(δ i)⁻¹) (-1 : ℝ)}) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : LocallyPathConnectedSpace M :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  dsimp only
  let C := range (retainedCoreDomainMap f R U hRet)
  let B := fun i : ι => (d i).map '' {q : bufferedCylinder (δ i) |
    q.val.2 ∈ Icc (-(δ i)⁻¹) (-1 : ℝ)}
  let μ := riemannianVolumeMeasure I U g
  have hcompact (i : ι) : IsCompact (B i) :=
    isCompact_negative_closed_half_band_image (d i).precision_pos (d i).map (d i).smooth.continuous
  have hd : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨q, _, hq⟩ ⟨r, _, hr⟩
    apply disjoint_left.mp (hdisj hij) (mem_range_self q)
    refine ⟨r, ?_⟩
    rw [hOriginal i, hOriginal j]
    exact congrArg Subtype.val (hr.trans hq.symm)
  have hc (i : ι) : Disjoint C (B i) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp⟩ ⟨q, hq, heq⟩
    have hsep := negative_closed_half_band_image_disjoint_retainedCore
      (fun j => (d j).precision_pos) f hf hdisj R i (hneg i)
    apply disjoint_left.mp hsep ⟨q, hq, rfl⟩
    refine ⟨p.val, p.property, ?_⟩
    rw [hOriginal i]
    exact congrArg Subtype.val (hp.trans heq.symm)
  have hcu : Disjoint C (⋃ i, B i) := disjoint_iUnion_right.mpr hc
  have hbmeas : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion fun i => (hcompact i).measurableSet
  have hadd : μ (C ∪ ⋃ i, B i) = μ C + ∑' i, μ (B i) := by
    rw [measure_union hcu hbmeas, measure_iUnion hd (fun i => (hcompact i).measurableSet)]
  change μ C + _ ≤ μ (C ∪ ⋃ i, B i)
  rw [hadd]
  apply add_le_add_right
  apply ENNReal.tsum_le_tsum
  intro i
  exact (d i).negative_closed_band_volume_ge (hδ i)

include hf hdisj in
omit [SigmaCompactSpace M] in
theorem isCompact_retained_core_union_negative_bands [CompactSpace M] :
    let : LocallyPathConnectedSpace M :=
      DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
    IsCompact (range (retainedCoreDomainMap f R U hRet) ∪
      ⋃ i : ι, (d i).map '' {q | q.val.2 ∈ Icc (-(δ i)⁻¹) (-1 : ℝ)}) := by
  let : LocallyPathConnectedSpace M :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  let : CompactSpace (retainedCore f R) := isCompact_iff_compactSpace.mp
    (isCompact_retained_discardedCore (fun i => (d i).precision_pos) f hf hdisj R).1
  have hc : Continuous (retainedCoreDomainMap f R U hRet) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  apply (isCompact_range hc).union
  apply isCompact_iUnion
  intro i
  exact isCompact_negative_closed_half_band_image (d i).precision_pos (d i).map (d i).smooth.continuous

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/RetainedVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/VolumeMargin.lean ======
section


noncomputable section
open MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Cap := {x : E3 // ‖x‖ ≤ transitionEnd}
private instance : CompactSpace Cap :=
  (DifferentialGeometry.Topology.Manifold.closedBallUnitHomeomorph transitionEnd_pos).symm.compactSpace
private instance : MeasurableSpace E3 := borel E3
private instance : BorelSpace E3 := ⟨rfl⟩

private theorem cap_volume_ne_top :
    riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd} ≠ (∞ : ℝ≥0∞) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 3) E3 metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts metric
  exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace Cap)).measure_lt_top.ne

theorem cap_volume_margin_of_precision_le (δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 < Q)
    (hsmall : δ ≤ Real.pi /
      (8 * (riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd}).toReal + 1)) :
    ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) *
        riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd} +
      ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) ≤
      ENNReal.ofReal (2 * Real.pi / δ) * ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) := by
  let V := riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd}
  have hV : ENNReal.ofReal V.toReal = V := ENNReal.ofReal_toReal cap_volume_ne_top
  have hp : 0 < 8 * V.toReal + 1 := by positivity
  have hbound : 8 * V.toReal + 1 ≤ 2 * Real.pi / δ := by
    have hs := (le_div_iff₀ hp).mp hsmall
    exact (le_div_iff₀ hδ).mpr (by nlinarith [Real.pi_pos])
  have hqn : 0 ≤ Q ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hQ.le _
  change ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) * V + ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) ≤ _
  rw [← hV, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) hqn, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    8 * Q ^ (-3 / 2 : ℝ) * V.toReal + Q ^ (-3 / 2 : ℝ) =
      (8 * V.toReal + 1) * Q ^ (-3 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound hqn

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/VolumeMargin.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteVolumeDebit.lean ======
section


noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private def retainedIndexEquiv {ι : Type*} (P : ι × Bool → Prop)
    (hside : ∀ i, P (i, true) ∧ ¬ P (i, false)) : {b : ι × Bool // P b} ≃ ι where
  toFun b := b.val.1
  invFun i := ⟨(i, true), (hside i).1⟩
  left_inv := by
    rintro ⟨⟨i, side⟩, hi⟩
    cases side with
    | false => exact ((hside i).2 hi).elim
    | true => rfl
  right_inv _ := rfl

private abbrev CurvGE3 := EuclideanSpace ℝ (Fin 3)
private abbrev CurvCap := {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ ≤ transitionEnd}
private local instance : CompactSpace CurvCap :=
  (closedBallUnitHomeomorph transitionEnd_pos).symm.compactSpace
private local instance : ChartedSpace (EuclideanHalfSpace 3) CurvCap := closedBallChartedSpace transitionEnd_pos
private local instance : IsManifold (𝓡∂ 3) ∞ CurvCap := closedBall_isManifold transitionEnd_pos
private abbrev CurvGIC := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace CurvGE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private local instance : NeZero (Module.finrank ℝ CurvGE3) := ⟨by simp⟩
private local instance {B : ℝ} {hB : 0 < B} : T2Space (InsertionQuotient hB) :=
  radialCapAttachment_t2Space transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : SigmaCompactSpace (InsertionQuotient hB) := by
  let : SecondCountableTopology (InsertionQuotient hB) := radialCapAttachment_secondCountableTopology transitionEnd_pos hB
  let : LocallyCompactSpace (InsertionQuotient hB) := ChartedSpace.locallyCompactSpace CurvGE3 (InsertionQuotient hB)
  infer_instance
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph CurvGIC I ∞ (f i))
local notation "CurvGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "CurvGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "CurvGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "CurvGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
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

private local instance {B : ℝ} {hB : 0 < B} :
    MeasurableSpace (InsertionQuotient hB) := borel (InsertionQuotient hB)
private local instance {B : ℝ} {hB : 0 < B} : BorelSpace (InsertionQuotient hB) := ⟨rfl⟩

theorem finiteFullPreparedMetric_volume_add_negative_bands_le [CompactSpace M]
    (hδquarter : ∀ i, precision i ≤ 1 / 4)
    (hneg : ∀ i, cuttingSphereComponent hδ f hf hdisj (i, false) ∉ R) :
    let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace CurvGE3 CurvGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ CurvGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space CurvGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let : CompactSpace CurvGQ := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    let : CompactSpace CurvGRet :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    riemannianVolumeMeasure (𝓡 3) CurvGRet gRet univ +
      ∑' i : ι, ENNReal.ofReal (2 * Real.pi / precision i) *
        ENNReal.ofReal ((metricScalarAt g (x₀ i)) ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure I U g
        (range (retainedCoreDomainMap f R U hRet) ∪
          ⋃ i : ι, (d₀ i).map '' {q | q.val.2 ∈ Icc (-(precision i)⁻¹) (-1 : ℝ)}) +
      ∑' b : CurvGB, riemannianVolumeMeasure (𝓡 3)
        (InsertionQuotient (inv_pos.mpr (d b).precision_pos))
        (w b).data.outMetric (range (w b).data.capMap) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace CurvGE3 CurvGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ CurvGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space CurvGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace CurvGQ := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace CurvGRet :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  dsimp only
  have hout := finiteFullPreparedMetric_volume_le I hδ f hf hdisj hs U g R hRet c hc
    x₀ order d₀ hOriginal hrec d hmap hside w
  have hin := retained_core_add_negative_bands_volume_le U g x₀ order d₀ f hf hdisj hOriginal R hRet
    hδquarter hneg
  have h₁ := add_le_add_left hout
    (∑' i : ι, ENNReal.ofReal (2 * Real.pi / precision i) *
      ENNReal.ofReal ((metricScalarAt g (x₀ i)) ^ (-3 / 2 : ℝ)))
  have h₂ := add_le_add_left hin
    (∑' b : CurvGB, riemannianVolumeMeasure (𝓡 3)
      (InsertionQuotient (inv_pos.mpr (d b).precision_pos)) (w b).data.outMetric (range (w b).data.capMap))
  rw [add_right_comm] at h₁
  exact h₁.trans h₂


theorem exists_finiteFullPreparedMetric_volume_debit_threshold (A : ℝ) (hA : 0 < A) :
    ∃ δV : ℝ, 0 < δV ∧ δV < 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]
        {ι : Type*} [Finite ι] {precision : ι → ℝ}
        (hδ : ∀ i, 0 < precision i) (f : ∀ i, bufferedCylinder (precision i) → M)
        (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
        (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
        (hs : ∀ i, IsLocalDiffeomorph CurvGIC I ∞ (f i))
        (U : Opens M) (g : SmoothRiemannianMetric I U)
        (R : Set (ConnectedComponents (cutCore f)))
        (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → U) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
        (k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ)
        (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          normalizedDatum g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
            (c * precision b.val.1) (k' b))
        (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          (d b).retainedSide = true)
        (D : ℝ) (m : ℕ) (ε : ℝ)
        (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          CanonicalStaticInsertionWitness (d b) A hA D m ε),
      ((∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, c * precision b.val.1 ≤ δV) →
      (∀ i, precision i ≤ 1 / 4) →
      (∀ i, cuttingSphereComponent hδ f hf hdisj (i, true) ∈ R ∧
        cuttingSphereComponent hδ f hf hdisj (i, false) ∉ R) →
      ∀ (Q : ℝ), 0 < Q → (∀ i, metricScalarAt g (x₀ i) = Q) →
      (∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, Q / 2 ≤ metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))) →
      ∀ η : ℝ≥0∞,
      (∀ i, ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) *
          riemannianVolumeMeasure (𝓡 3) CurvGE3 metric {x | ‖x‖ ≤ transitionEnd} + η ≤
        ENNReal.ofReal (2 * Real.pi / precision i) * ENNReal.ofReal (Q ^ (-3 / 2 : ℝ))) →
    let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace CurvGE3 (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let : CompactSpace (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    let : CompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    riemannianVolumeMeasure (𝓡 3) (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) gRet univ + (Nat.card ι : ℝ≥0∞) * η ≤
      riemannianVolumeMeasure I U g
        (range (retainedCoreDomainMap f R U hRet) ∪
          ⋃ i : ι, (d₀ i).map '' {q | q.val.2 ∈ Icc (-(precision i)⁻¹) (-1 : ℝ)})) := by
  obtain ⟨δV, hδV, hhalf, hfactory⟩ := exists_canonicalStaticInsertionWitness_cap_volume_bound_of_scalar_lower A hA
  refine ⟨δV, hδV, hhalf, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ _ ι _ precision hδ f hf hdisj hs U g R hRet c hc
    x₀ order d₀ hOriginal k' hrec d hmap hside D m ε w
    hsmall hquarter hone Q hQ hscale hlocal η hmargin
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace CurvGE3 (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  dsimp only
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} := Fintype.ofFinite {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let e : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} ≃ ι := retainedIndexEquiv
    (fun b : ι × Bool => cuttingSphereComponent hδ f hf hdisj b ∈ R) hone
  let capConst := ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) *
    riemannianVolumeMeasure (𝓡 3) CurvGE3 metric {x | ‖x‖ ≤ transitionEnd}
  have hcaps : (∑' b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, riemannianVolumeMeasure (𝓡 3)
      (InsertionQuotient (inv_pos.mpr (d b).precision_pos))
      (w b).data.outMetric (range (w b).data.capMap)) ≤ ∑' i : ι, capConst := by
    calc
      _ ≤ ∑' b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, capConst := by
        apply ENNReal.tsum_le_tsum
        intro b
        exact hfactory (c * precision b.val.1) (d b).precision_pos (hsmall b) (k' b)
          g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (d b) D m ε (w b) Q hQ (hlocal b)
      _ = _ := e.tsum_eq (fun _ => capConst)
  have houtput := finiteFullPreparedMetric_volume_le I hδ f hf hdisj hs U g R hRet c hc
    x₀ order d₀ hOriginal hrec d hmap hside w
  have hbase := houtput.trans (add_le_add_right hcaps _)
  have hsource := retained_core_add_negative_bands_volume_le U g x₀ order d₀ f hf hdisj hOriginal R hRet
    hquarter (fun i => (hone i).2)
  simp_rw [hscale] at hsource
  have hm : (∑' i : ι, capConst) + (Nat.card ι : ℝ≥0∞) * η ≤
      ∑' i : ι, ENNReal.ofReal (2 * Real.pi / precision i) * ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) := by
    rw [Nat.card_eq_fintype_card]
    have he : (Fintype.card ι : ℝ≥0∞) * η = ∑' _ : ι, η := by
      simp [tsum_fintype, nsmul_eq_mul]
    rw [he, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hmargin
  apply (add_le_add_left hbase _).trans
  rw [add_assoc]
  exact (add_le_add_right hm _).trans hsource


theorem exists_finiteFullPreparedMetric_volume_debit (A : ℝ) (hA : 0 < A) :
    ∃ δV : ℝ, 0 < δV ∧ δV < 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]
        {ι : Type*} [Finite ι] {precision : ι → ℝ}
        (hδ : ∀ i, 0 < precision i) (f : ∀ i, bufferedCylinder (precision i) → M)
        (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
        (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
        (hs : ∀ i, IsLocalDiffeomorph CurvGIC I ∞ (f i))
        (U : Opens M) (g : SmoothRiemannianMetric I U)
        (R : Set (ConnectedComponents (cutCore f)))
        (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → U) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
        (k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ)
        (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          normalizedDatum g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
            (c * precision b.val.1) (k' b))
        (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          (d b).retainedSide = true)
        (D : ℝ) (m : ℕ) (ε : ℝ)
        (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
          CanonicalStaticInsertionWitness (d b) A hA D m ε),
      ((∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, c * precision b.val.1 ≤ δV) →
      (∀ i, precision i ≤ 1 / 4) →
      (∀ i, cuttingSphereComponent hδ f hf hdisj (i, true) ∈ R ∧
        cuttingSphereComponent hδ f hf hdisj (i, false) ∉ R) →
      ∀ (Q : ℝ), 0 < Q → (∀ i, metricScalarAt g (x₀ i) = Q) →
      (∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, Q / 2 ≤ metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))) →
      (∀ i, precision i ≤ Real.pi /
        (8 * (riemannianVolumeMeasure (𝓡 3) CurvGE3 metric {x | ‖x‖ ≤ transitionEnd}).toReal + 1)) →
    let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace CurvGE3 (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let : CompactSpace (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    let : CompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    riemannianVolumeMeasure (𝓡 3) (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) gRet univ + (Nat.card ι : ℝ≥0∞) * ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure I U g
        (range (retainedCoreDomainMap f R U hRet) ∪
          ⋃ i : ι, (d₀ i).map '' {q | q.val.2 ∈ Icc (-(precision i)⁻¹) (-1 : ℝ)})) := by
  obtain ⟨δV, hδV, hhalf, hfactory⟩ := exists_finiteFullPreparedMetric_volume_debit_threshold A hA
  refine ⟨δV, hδV, hhalf, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ _ ι _ precision hδ f hf hdisj hs U g R hRet c hc
    x₀ order d₀ hOriginal k' hrec d hmap hside D m ε w
    hsmall hquarter hone Q hQ hscale hlocal hprecision
  exact hfactory I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside D m ε w
    hsmall hquarter hone Q hQ hscale hlocal (ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)))
    (fun i => cap_volume_margin_of_precision_le (precision i) Q (hδ i) hQ (hprecision i))

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteVolumeDebit.lean ======
