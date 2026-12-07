-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/DeTurckLieInsertionCorrection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/BackgroundLieCorrectionBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Background/FirstOrder/Pairing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderCommutator.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Background/Time/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.MetricDifference
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.CoefficientBounds
import Submission.DG.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.ConnectionInsertionFirstOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.LinearTerms
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.BackgroundDifferenceFirstOrderPairingBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.BackgroundDifferenceFirstDerivativePairingBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScaleSobolevExtensions
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.SecondOrder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.FirstOrder
import Submission.DG.Analysis.DenseExtension
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Lifting.LowerScaleCoefficientBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/DeTurckLieInsertionCorrection.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_domDomCongrSection
    covariantJetNormSq_mono covariantJetNormSq_nonneg covariantJetNormSq_reindexCoefficientInputSlots
    covariantJetNormSq_rsDomDomCongrSection deTurckLieCovariantDerivativeInsertionField
    domDomCongrSection_sub exists_covariantJetNormSq_three_operatorFieldComposition_tame_bound
    covariantJetNormSq_two_covGrad_le_three reindexCoefficientInputSlots_sub rsDomDomCongrSection
    rsDomDomCongrSection_sub rsDomDomCongrSection_toSection)
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp operatorFieldComposition_sub_left covGrad_sub lieCorrectionZeroInsertion nEndo_diff
    rsDomDomCongr toModel_rsDomDomCongr_apply)
open DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators
  (lieCorrectionZeroInsertionFib lieCorrectionZeroInsertionFib_toModel lieCorrectionZeroNEndo)
open DifferentialGeometry.Geometry.Connection
  (slotInsertEndoCc slotInsertEndoCc_add)
open DifferentialGeometry.Geometry.Curvature
  (slotInsertEndoFib slotInsertEndoFib_apply_eval)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private noncomputable def symmetrizedSlotInsertion
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g 2 2 :=
  let X := slotInsertEndoCc (I := I) (M := M) g 1 Λ
  X + reindexCoefficientInputSlots (I := I) (M := M) g 2 2
    (rsDomDomCongrSection (I := I) (M := M) g 2 2
      (Equiv.swap (0 : Fin 2) 1) X)
    (Equiv.swap (0 : Fin 2) 1)

private theorem covariantJetNormSq_symmetrizedSlotInsertion_le
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (symmetrizedSlotInsertion (I := I) (M := M) g Λ) ≤
      4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  let X : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y : SmoothCcTensor g 2 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 2 2
      (rsDomDomCongrSection (I := I) (M := M) g 2 2
        (Equiv.swap (0 : Fin 2) 1) X)
      (Equiv.swap (0 : Fin 2) 1)
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y =
      covariantJetNormSq (I := I) (M := M) g 2 X := by
    dsimp only [Y]
    rw [covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_rsDomDomCongrSection]
  have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
    simpa only [X, pow_one] using
      RicciDeTurckPairing.covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g 1 2 Λ
  change covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y
    _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 X := by
      rw [hY]
      ring
    _ ≤ 4 * ((Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ)) :=
      mul_le_mul_of_nonneg_left hX (by norm_num)
    _ = 4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem symmetrizedSlotInsertion_sub
    (g : SmoothRiemannianMetric I M)
    (Λ Γ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    symmetrizedSlotInsertion (I := I) (M := M) g (Λ - Γ) =
      symmetrizedSlotInsertion (I := I) (M := M) g Λ -
        symmetrizedSlotInsertion (I := I) (M := M) g Γ := by
  unfold symmetrizedSlotInsertion
  dsimp only
  rw [slotInsertEndoCc_sub, rsDomDomCongrSection_sub, reindexCoefficientInputSlots_sub]
  module

private noncomputable def deTurckLieInsertionCorrectionEndomorphism
    (g gm g_bg : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) gm g_bg -
      deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) gm g) +
    endoDiffSection (I := I) (M := M) g gm g_bg

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma deTurckLieInsertionCorrectionEndomorphism_apply
    (g gm g_bg : SmoothRiemannianMetric I M) (x : M) :
    deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg x =
      (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) gm g_bg x -
        deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) gm g x) +
      (lieCorrectionZeroNEndo (I := I) g gm g_bg x -
        lieCorrectionZeroNEndo (I := I) g gm g x) := by
  rw [deTurckLieInsertionCorrectionEndomorphism]
  change (_ - _) + endoDiffSection (I := I) (M := M) g gm g_bg x = _
  have hdiff : endoDiffSection (I := I) (M := M) g gm g_bg x =
      lieCorrectionZeroNEndo (I := I) g gm g_bg x -
        lieCorrectionZeroNEndo (I := I) g gm g x := by
    simp only [endoDiffSection, ContMDiffSection.coe_sub, Pi.sub_apply]
    exact (nEndo_diff (I := I) (M := M) g gm g_bg x).symm
  rw [hdiff]
  simp only [deTurckVectorFieldCovariantDerivativeEndomorphismSection_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieInsertionCorrection_eq_pair
    (g gm g_bg : SmoothRiemannianMetric I M) :
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gm g) =
      symmetrizedSlotInsertion (I := I) (M := M) g
        (deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  let Λ := deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg
  let X := slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y := reindexCoefficientInputSlots (I := I) (M := M) g 2 2
    (rsDomDomCongrSection (I := I) (M := M) g 2 2
      (Equiv.swap (0 : Fin 2) 1) X)
    (Equiv.swap (0 : Fin 2) 1)
  have hsum :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (X + Y).toSection x) D =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x) D +
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        Y.toSection x) D := rfl
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
            lieCorrectionZeroInsertion (I := I) (M := M) g gm g)).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (X + Y).toSection x) D) m
  rw [hsum, Tensor0SSpace.toModel_add,
    add_apply]
  rw [show
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
            lieCorrectionZeroInsertion (I := I) (M := M) g gm g)).toSection x) D =
        (deTurckLieCovariantDerivativeInsertionFib (I := I) gm g_bg x D -
          deTurckLieCovariantDerivativeInsertionFib (I := I) gm g x D) +
        (lieCorrectionZeroInsertionFib (I := I) g gm g_bg x D -
          lieCorrectionZeroInsertionFib (I := I) g gm g x D) from rfl]
  rw [Tensor0SSpace.toModel_add, add_apply,
    Tensor0SSpace.toModel_sub, sub_apply,
    Tensor0SSpace.toModel_sub, sub_apply]
  rw [deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) gm g_bg x D m,
    deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) gm g x D m,
    lieCorrectionZeroInsertionFib_toModel (I := I) g gm g_bg x D m,
    lieCorrectionZeroInsertionFib_toModel (I := I) g gm g x D m]
  have hX :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x) D =
      slotInsertEndoFib (I := I) (M := M) 2 0 x (Λ x) D := rfl
  rw [hX, slotInsertEndoFib_apply_eval]
  have hY :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        Y.toSection x) D =
      reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (rsDomDomCongrSection (I := I) (M := M) g 2 2
            (Equiv.swap (0 : Fin 2) 1) X).toSection x) D := rfl
  rw [hY, reindexCoefficientInputSlotsFiber_apply]
  rw [show
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (rsDomDomCongrSection (I := I) (M := M) g 2 2
          (Equiv.swap (0 : Fin 2) 1) X).toSection x) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        rsDomDomCongr (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
          (X.toSection x)) from by
        rw [rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hX' :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr
            (Equiv.swap (0 : Fin 2) 1) (Tensor0SSpace.toModel D))) =
      slotInsertEndoFib (I := I) (M := M) 2 0 x (Λ x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr
            (Equiv.swap (0 : Fin 2) 1) (Tensor0SSpace.toModel D))) := rfl
  rw [hX', slotInsertEndoFib_apply_eval,
    Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have harg :
      (fun k => Function.update
        (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0
        (tangentLinearMapToModel (Λ x)
          ((fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0))
        ((Equiv.swap (0 : Fin 2) 1) k)) =
      Function.update m 1 (tangentLinearMapToModel (Λ x) (m 1)) := by
    funext k
    fin_cases k <;> rfl
  rw [harg]
  have hΛ := deTurckLieInsertionCorrectionEndomorphism_apply (I := I) (M := M) g gm g_bg x
  dsimp only [Λ] at hΛ ⊢
  rw [hΛ]
  have hmodel_add (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
      tangentLinearMapToModel (A + B) =
        tangentLinearMapToModel A + tangentLinearMapToModel B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tangentLinearMapToModel_apply, add_apply, map_add]
  have hmodel_sub (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
      tangentLinearMapToModel (A - B) =
        tangentLinearMapToModel A - tangentLinearMapToModel B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tangentLinearMapToModel_apply, sub_apply, map_sub]
  rw [hmodel_add, hmodel_sub, hmodel_sub]
  simp only [add_apply,
    sub_apply,
    ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_sub]
  simp only [sub_eq_add_neg, neg_add_rev]
  ac_rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem cometricRaiseSlot0Field_sub
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W -
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_sub,
    cometricRaiseSlot0Field_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem cometricRaiseSlot0Field_add
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W + W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W +
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_add,
    cometricRaiseSlot0Field_toSection]
  rfl

omit [SigmaCompactSpace M] in
private theorem slotInsert_deTurckLieInsertionCorrectionEndomorphism
    (g gm g_bg : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g 0
        (deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg) =
      cometricRaiseSlot0Field (I := I) (M := M) g 0
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g_bg -
          deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g) := by
  rw [deTurckLieInsertionCorrectionEndomorphism, slotInsertEndoCc_add, slotInsertEndoCc_sub]
  change (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g gm g_bg -
      deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g gm g) +
    slotInsertEndoCc (I := I) (M := M) g 0
      (endoDiffSection (I := I) (M := M) g gm g_bg) = _
  rw [endoDiffSection, slotInsertEndoCc_sub,
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
    connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise,
    connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise]
  rw [deTurckVectorFieldCovariantDerivativeLowered, deTurckVectorFieldCovariantDerivativeLowered, cometricRaiseSlot0Field_add, cometricRaiseSlot0Field_add, cometricRaiseSlot0Field_sub]
  module

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem deTurckVectorFieldCovector_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gU g) =
      ccOperatorFieldComp (I := I) (M := M) g 0 3 1
        (reindexedPureTrace (I := I) (M := M) g gT 1 (Equiv.refl _) -
          reindexedPureTrace (I := I) (M := M) g gU 1 (Equiv.refl _))
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g -
          metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
  rw [deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gT g_bg g,
    deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gU g_bg g]
  rw [operatorFieldComposition_sub_left]

private theorem exists_deTurckVectorFieldCovector_backgroundDifference_covariantJetNormSq_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ (1 / 3 : ℝ)) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ (1 / 3 : ℝ)) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 3
          ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
            (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gU g)) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨Bt, hBt, htrace⟩ :=
    RicciDeTurckLowOrder.exists_pureTrace_one_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
      (by norm_num : 0 ≤ (1 / 3 : ℝ)) (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_three_operatorFieldComposition_tame_bound (I := I) (M := M) hDim g 0 3 1
  let P : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g g -
      metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg
  let JP2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let JP3 : ℝ := covariantJetNormSq (I := I) (M := M) g 3 P
  let Z : ℝ := Ca * (JP2 + JP3)
  let C : ℝ := Real.sqrt Z
  let B : ℝ → ℝ := fun R => C * Bt R
  have hJP2 : 0 ≤ JP2 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hJP3 : 0 ≤ JP3 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g P
  have hZ : 0 ≤ Z := mul_nonneg hCa (add_nonneg hJP2 hJP3)
  have hCsq : C ^ 2 = Z := by
    simpa only [C] using Real.sq_sqrt hZ
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (Real.sqrt_nonneg _) (hBt R hR)
  · intro gT gU T U hT hU hTtie hUtie
      δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    let Q : ℝ := D3 + D2 + A * D2
    let Φ : SmoothCcTensor g 3 1 :=
      reindexedPureTrace (I := I) (M := M) g gT 1 (Equiv.refl _) -
        reindexedPureTrace (I := I) (M := M) g gU 1 (Equiv.refl _)
    have hΦ3 : covariantJetNormSq (I := I) (M := M) g 3 Φ ≤
        (Bt R * Q) ^ 2 := by
      dsimp only [Φ, Q]
      rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
      exact htrace gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    have hΦ2 : covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
        (Bt R * Q) ^ 2 :=
      (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) Φ).trans hΦ3
    rw [deTurckVectorFieldCovector_backgroundDifference_sub (I := I) (M := M) g g_bg gT gU]
    change covariantJetNormSq (I := I) (M := M) g 3
        (ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Φ P) ≤
      (B R * Q) ^ 2
    calc
      covariantJetNormSq (I := I) (M := M) g 3
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Φ P) ≤
        Ca * (covariantJetNormSq (I := I) (M := M) g 3 Φ * JP2 +
          covariantJetNormSq (I := I) (M := M) g 2 Φ * JP3) := by
            simpa only [JP2, JP3] using happ Φ P
      _ ≤ Ca * ((Bt R * Q) ^ 2 * JP2 + (Bt R * Q) ^ 2 * JP3) := by
        apply mul_le_mul_of_nonneg_left _ hCa
        exact add_le_add
          (mul_le_mul_of_nonneg_right hΦ3 hJP2)
          (mul_le_mul_of_nonneg_right hΦ2 hJP3)
      _ = Z * (Bt R * Q) ^ 2 := by
        dsimp only [Z]
        ring
      _ = (B R * Q) ^ 2 := by
        dsimp only [B]
        calc
          Z * (Bt R * Q) ^ 2 = C ^ 2 * (Bt R * Q) ^ 2 := by rw [hCsq]
          _ = (C * Bt R * Q) ^ 2 := by ring
      _ = (B R * (D3 + D2 + A * D2)) ^ 2 := by
        simp only [Q]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference
    (g g_bg gm : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g 0 1
          (deTurckVectorFieldCovector (I := I) (M := M) g gm g_bg -
            deTurckVectorFieldCovector (I := I) (M := M) g gm g)) := by
  unfold deTurckVectorFieldCovariantDerivativeLoweredBase
  rw [← domDomCongrSection_sub, ← covGrad_sub]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g) =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g 0 1
          ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
            (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gU g))) := by
  rw [deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference (I := I) (M := M) g g_bg gT,
    deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference (I := I) (M := M) g g_bg gU,
    ← domDomCongrSection_sub, ← covGrad_sub]

private theorem exists_deTurckVectorFieldCovariantDerivativeLoweredBase_background_difference_jet_two_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ (1 / 3 : ℝ)) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ (1 / 3 : ℝ)) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
              deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
            (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
              deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g)) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨B, hB, hω⟩ := exists_deTurckVectorFieldCovector_backgroundDifference_covariantJetNormSq_tame_bound (I := I) (M := M) hDim g g_bg
  refine ⟨B, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  rw [deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub (I := I) (M := M) g g_bg gT gU, covariantJetNormSq_domDomCongrSection]
  exact (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g
    ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gU g))).trans
    (hω gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3)

omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_two_cometricRaiseSlot0Field
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W) =
      covariantJetNormSq (I := I) (M := M) g 2 W := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq]

theorem exists_deTurckLieInsertionCorrection_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ (1 / 3 : ℝ)) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ (1 / 3 : ℝ)) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g_bg -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
              (lieCorrectionZeroInsertion (I := I) (M := M) g gT g_bg -
                lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
            ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g_bg -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
              (lieCorrectionZeroInsertion (I := I) (M := M) g gU g_bg -
                lieCorrectionZeroInsertion (I := I) (M := M) g gU g))) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨Ba, hBa, hα⟩ := exists_deTurckVectorFieldCovariantDerivativeLoweredBase_background_difference_jet_two_tame_bound (I := I) (M := M) hDim g g_bg
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ := 4 * fr
  let C : ℝ := Real.sqrt Z
  let B : ℝ → ℝ := fun R => C * Ba R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := mul_nonneg (by norm_num) hfr
  have hCsq : C ^ 2 = Z := by
    simpa only [C] using Real.sq_sqrt hZ
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (Real.sqrt_nonneg _) (hBa R hR)
  · intro gT gU T U hT hU hTtie hUtie
      δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    let Q : ℝ := D3 + D2 + A * D2
    let ΛT := deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gT g_bg
    let ΛU := deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gU g_bg
    let AT : SmoothCcTensor g 0 2 :=
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g
    let AU : SmoothCcTensor g 0 2 :=
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g
    let FT : SmoothCcTensor g 2 2 :=
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
        (lieCorrectionZeroInsertion (I := I) (M := M) g gT g_bg -
          lieCorrectionZeroInsertion (I := I) (M := M) g gT g)
    let FU : SmoothCcTensor g 2 2 :=
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
        (lieCorrectionZeroInsertion (I := I) (M := M) g gU g_bg -
          lieCorrectionZeroInsertion (I := I) (M := M) g gU g)
    have hFT : FT = symmetrizedSlotInsertion (I := I) (M := M) g ΛT := by
      simpa only [FT, ΛT] using
        deTurckLieInsertionCorrection_eq_pair (I := I) (M := M) g gT g_bg
    have hFU : FU = symmetrizedSlotInsertion (I := I) (M := M) g ΛU := by
      simpa only [FU, ΛU] using
        deTurckLieInsertionCorrection_eq_pair (I := I) (M := M) g gU g_bg
    have hFsub : FT - FU =
        symmetrizedSlotInsertion (I := I) (M := M) g (ΛT - ΛU) := by
      rw [hFT, hFU, symmetrizedSlotInsertion_sub]
    have hslot :
        slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU) =
          cometricRaiseSlot0Field (I := I) (M := M) g 0 (AT - AU) := by
      dsimp only [ΛT, ΛU, AT, AU]
      rw [slotInsertEndoCc_sub,
        slotInsert_deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gT g_bg,
        slotInsert_deTurckLieInsertionCorrectionEndomorphism (I := I) (M := M) g gU g_bg,
        ← cometricRaiseSlot0Field_sub]
    have hslotJet : covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU)) =
          covariantJetNormSq (I := I) (M := M) g 2 (AT - AU) := by
      rw [hslot, covariantJetNormSq_two_cometricRaiseSlot0Field]
    have hA : covariantJetNormSq (I := I) (M := M) g 2 (AT - AU) ≤
        (Ba R * Q) ^ 2 := by
      simpa only [AT, AU, Q] using
        hα gT gU T U hT hU hTtie hUtie
          hδT_le hδT0 hδT hδU_le hδU0 hδU
          R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    change covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (B R * Q) ^ 2
    rw [hFsub]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (symmetrizedSlotInsertion (I := I) (M := M) g (ΛT - ΛU)) ≤
        4 * fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU)) := by
            simpa only [fr] using
              covariantJetNormSq_symmetrizedSlotInsertion_le (I := I) (M := M) g (ΛT - ΛU)
      _ = 4 * fr * covariantJetNormSq (I := I) (M := M) g 2 (AT - AU) := by
        rw [hslotJet]
      _ ≤ 4 * fr * (Ba R * Q) ^ 2 :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hfr)
      _ = (B R * Q) ^ 2 := by
        dsimp only [B, Z] at hCsq ⊢
        calc
          4 * fr * (Ba R * Q) ^ 2 = C ^ 2 * (Ba R * Q) ^ 2 := by
            rw [hCsq]
          _ = (C * Ba R * Q) ^ 2 := by ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/DeTurckLieInsertionCorrection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/BackgroundLieCorrectionBounds.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le
    covariantJetNormSq_domDomCongrSection covariantJetNormSq_nonneg
    covariantJetNormSq_reindexCoefficientInputSlots covariantJetNormSq_rsDomDomCongrSection
    covariantJetNormSq_smul domDomCongrSection_sub rsDomDomCongrSection_sub
    covariantJetNormSq_zero)
open DifferentialGeometry.Analysis.Sobolev
  (deTurckLieConnectionDifferenceDerivCoeffField deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
    deTurckLieCovariantDerivativeInsertionField metricConnectionDifferenceLoweredCoefficient rsDomDomCongrSection)
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccTensorToHs ccTensorToHs_smul
    metricComparisonEndomorphismField hs2_low2 lieCorrectionZeroMixedConnection lieCorrectionZeroInsertion lieCorrectionZeroKappa lieCorrectionZeroPbLow lieCorrectionZeroField
    lieCorrectionZero_decomp slotExtend slotExtendIter slotExtend_sub
    ccTensor02Symm_eq_self)
open DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators
  (lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open LieCorrectionZeroFiberOperators
open RicciDeTurckPairing

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def backgroundConnectionDifferenceLowering
    (g gm gB : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 3 :=
  lieCorrectionZeroKappa (I := I) (M := M) g gm gB -
    lieCorrectionZeroKappa (I := I) (M := M) g gm g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroKappa_eq_metricConnectionDifferenceLowered
    (g gm gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroKappa (I := I) (M := M) g gm gB =
      metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem backgroundConnectionDifferenceLowering_sub
    (g gT gU gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB -
        backgroundConnectionDifferenceLowering (I := I) (M := M) g gU gB =
      lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g gB := by
  unfold backgroundConnectionDifferenceLowering
  rw [kappa_bg (I := I) (M := M) g gT gB T hTtie,
    kappa_bg (I := I) (M := M) g gU gB U hUtie,
    pbLow_sub (I := I) (M := M) g T U g gB]
  module

private noncomputable def backgroundMixedConnectionHalf
    (g gm gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 2
    (reindexedPureTrace (I := I) (M := M) g gm 2 σ)
    (ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace (I := I) (M := M) g gm 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
        (slotExtendIter (I := I) (M := M) g 0 3 3
          (backgroundConnectionDifferenceLowering (I := I) (M := M) g gm gB))
        (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
          (reindexedPureTrace (I := I) (M := M) g gm 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (lieCorrectionZeroKappa (I := I) (M := M) g gm g)))))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem slotExtendIter_sub
    (g : SmoothRiemannianMetric I M) (r s w : ℕ)
    (A B : SmoothCcTensor g r s) :
    slotExtendIter (I := I) (M := M) g r s w (A - B) =
      slotExtendIter (I := I) (M := M) g r s w A -
        slotExtendIter (I := I) (M := M) g r s w B := by
  induction w with
  | zero => simp only [slotExtendIter]
  | succ w ih =>
      change slotExtend (I := I) (M := M) g (r + w) (s + w)
          (slotExtendIter (I := I) (M := M) g r s w (A - B)) = _
      rw [ih, slotExtend_sub]
      rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem backgroundMixedConnectionHalf_sub
    (g gm gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) :
    lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB σ -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g σ =
      backgroundMixedConnectionHalf (I := I) (M := M) g gm gB σ := by
  unfold lieCorrectionZeroMixedConnectionHalfExpansion backgroundMixedConnectionHalf backgroundConnectionDifferenceLowering
  rw [lieCorrectionZeroKappa_eq_metricConnectionDifferenceLowered,
    lieCorrectionZeroKappa_eq_metricConnectionDifferenceLowered,
    ← operatorFieldComposition_sub_right, ← operatorFieldComposition_sub_right,
    ← operatorFieldComposition_sub_left, ← slotExtendIter_sub]

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroMixedConnection_backgroundDifference_eq
    (g gm gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroMixedConnection (I := I) (M := M) g gm gB -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g =
      (2 : ℝ) •
        (backgroundMixedConnectionHalf (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          backgroundMixedConnectionHalf (I := I) (M := M) g gm gB
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := by
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm gB,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm g]
  have h0 := backgroundMixedConnectionHalf_sub (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have h1 := backgroundMixedConnectionHalf_sub (I := I) (M := M) g gm gB
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  simp only [lieCorrectionZeroMixedConnectionExpansion]
  rw [show
      (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) -
        (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) =
        (2 : ℝ) •
          ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
            (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) by module,
    h0, h1]

private theorem exists_backgroundConnectionDifferenceLowering_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, ∃ C : ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧ 0 ≤ C ∧
      (∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB) ≤ (B R) ^ 2) ∧
      (∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        (D : ℝ), 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB -
              backgroundConnectionDifferenceLowering (I := I) (M := M) g gU gB) ≤ (C * D) ^ 2) := by
  obtain ⟨B, hB, hone⟩ := kappaDiff_h2 (I := I) (M := M) hDim g gB
  obtain ⟨C, hC, hpair⟩ := pbLow_h2_mul (I := I) (M := M) hDim g gB
  refine ⟨B, C, hB, hC, ?_, ?_⟩
  · intro gT T hTtie R hR hT
    have hraw := hone gT T hTtie R hR (by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hT)
    have heq :
        backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB =
          -(lieCorrectionZeroKappa (I := I) (M := M) g gT g -
            lieCorrectionZeroKappa (I := I) (M := M) g gT gB) := by
      unfold backgroundConnectionDifferenceLowering
      module
    rw [heq, show -(lieCorrectionZeroKappa (I := I) (M := M) g gT g -
        lieCorrectionZeroKappa (I := I) (M := M) g gT gB) =
          (-1 : ℝ) • (lieCorrectionZeroKappa (I := I) (M := M) g gT g -
            lieCorrectionZeroKappa (I := I) (M := M) g gT gB) by simp,
      covariantJetNormSq_smul]
    norm_num
    simpa only [covariantJetNormSq, Nat.reduceAdd] using hraw
  · intro gT gU T U hTtie hUtie D hD hTU
    rw [backgroundConnectionDifferenceLowering_sub (I := I) (M := M) g gT gU gB T U hTtie hUtie]
    exact hpair (T - U) D hD (by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hTU)

private lemma ten_mul_sq_le_four_mul_sq (x : ℝ) :
    10 * x ^ 2 ≤ (4 * x) ^ 2 := by
  nlinarith only [sq_nonneg x]

private lemma pairing_single_stage_factorization (O B a A : ℝ) :
    O * B * (a * A) = (O * B * a) * A := by
  ring

private lemma pairing_base_stage_factorization
    (P c b a d N A D : ℝ) :
    P * ((c * N) * (a * A) + b * (d * D)) =
      (P * b * d) * D + (P * c * a) * A * N := by
  ring

private lemma pairing_difference_stage_factorization
    (P c b a d0 d1 N A D : ℝ) :
    P * ((c * N) * (a * A) + b * (d0 * D + d1 * A * N)) =
      (P * b * d0) * D + (P * (c * a + b * d1)) * A * N := by
  ring

private theorem exists_backgroundMixedConnectionHalf_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (σ : Equiv.Perm (Fin 4))
        (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (backgroundMixedConnectionHalf (I := I) (M := M) g gT gB σ -
              backgroundMixedConnectionHalf (I := I) (M := M) g gU gB σ) ≤
          (B0 * D3 + B1 * A *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ2p, Ct2, hρ2p, hCt2, hp2⟩ :=
    RicciDeTurckLowOrder.trace2_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρ2b, Bt2, hρ2b, hBt2, hb2⟩ :=
    RicciDeTurckLowOrder.trace_two_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρ3p, Ct3, hρ3p, hCt3, hp3⟩ :=
    RicciDeTurckLowOrder.trace3_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρ3b, Bt3, hρ3b, hBt3, hb3⟩ :=
    RicciDeTurckLowOrder.trace_three_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρ4p, Ct4, hρ4p, hCt4, hp4⟩ :=
    RicciDeTurckLowOrder.trace4_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρ4b, Bt4, hρ4b, hBt4, hb4⟩ :=
    RicciDeTurckLowOrder.trace_four_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨Kb, Cb, hKb, hCb, hkOne, hkPair⟩ :=
    exists_backgroundConnectionDifferenceLowering_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨Ch, hCh, hhs⟩ := hs2_low2 (I := I) (M := M) g 2
  obtain ⟨O2, hO2, hone2⟩ := exists_operatorFieldComposition_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 4 2
  obtain ⟨P2, hP2, hpair2⟩ := exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 4 2
  obtain ⟨O4, hO4, hone4⟩ := exists_operatorFieldComposition_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 6 4
  obtain ⟨P4, hP4, hpair4⟩ := exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Ok, hOk, honek⟩ := exists_operatorFieldComposition_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Pk, hPk, hpairk⟩ := exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 3 6
  obtain ⟨O3, hO3, hone3⟩ := exists_operatorFieldComposition_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 5 3
  obtain ⟨P3, hP3, hpair3⟩ := exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 5 3
  let sf2 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  let sf3 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3)
  let BK : ℝ := Kb Ch
  let CK : ℝ := Cb * Ch
  let A5 : ℝ := sf2 * 4
  let D5 : ℝ := sf2 * 4
  let A4 : ℝ := O3 * Bt3 * A5
  let D40 : ℝ := P3 * Bt3 * D5
  let D41 : ℝ := P3 * Ct3 * A5
  let AK : ℝ := sf3 * BK
  let DK : ℝ := sf3 * CK
  let A3 : ℝ := Ok * AK * A4
  let D30 : ℝ := Pk * AK * D40
  let D31 : ℝ := Pk * (DK * A4 + AK * D41)
  let A2 : ℝ := O4 * Bt4 * A3
  let D20 : ℝ := P4 * Bt4 * D30
  let D21 : ℝ := P4 * (Ct4 * A3 + Bt4 * D31)
  let B0 : ℝ := P2 * Bt2 * D20
  let B1 : ℝ := P2 * (Ct2 * A2 + Bt2 * D21)
  let ρ : ℝ := min 1
    (min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))))
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num)
      (lt_min hρ2p (lt_min hρ2b
        (lt_min hρ3p (lt_min hρ3b (lt_min hρ4p hρ4b)))))
  have hBK : 0 ≤ BK := hKb Ch hCh
  have hCK : 0 ≤ CK := mul_nonneg hCb hCh
  have hsf2 : 0 ≤ sf2 := Real.sqrt_nonneg _
  have hsf3 : 0 ≤ sf3 := Real.sqrt_nonneg _
  have hA5 : 0 ≤ A5 := by dsimp only [A5]; positivity
  have hD5 : 0 ≤ D5 := by dsimp only [D5]; positivity
  have hA4 : 0 ≤ A4 := by dsimp only [A4]; positivity
  have hD40 : 0 ≤ D40 := by dsimp only [D40]; positivity
  have hD41 : 0 ≤ D41 := by dsimp only [D41]; positivity
  have hAK : 0 ≤ AK := by dsimp only [AK]; positivity
  have hDK : 0 ≤ DK := by dsimp only [DK]; positivity
  have hA3 : 0 ≤ A3 := by dsimp only [A3]; positivity
  have hD30 : 0 ≤ D30 := by dsimp only [D30]; positivity
  have hD31 : 0 ≤ D31 := by dsimp only [D31]; positivity
  have hA2 : 0 ≤ A2 := by dsimp only [A2]; positivity
  have hD20 : 0 ≤ D20 := by dsimp only [D20]; positivity
  have hD21 : 0 ≤ D21 := by dsimp only [D21]; positivity
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro σ T U gT gU hTtie hUtie hTHs hUHs A D3 hA hD3 hT3 hTU3
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    exact min_le_left _ _
  have hρ2p' : ρ ≤ ρ2p := by
    dsimp only [ρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ2b' : ρ ≤ ρ2b := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ ρ2b := min_le_left _ _
  have hρ3p' : ρ ≤ ρ3p := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ ρ3p := min_le_left _ _
  have hρ3b' : ρ ≤ ρ3b := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ min ρ3b (min ρ4p ρ4b) := min_le_right _ _
      _ ≤ ρ3b := min_le_left _ _
  have hρ4p' : ρ ≤ ρ4p := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ min ρ3b (min ρ4p ρ4b) := min_le_right _ _
      _ ≤ min ρ4p ρ4b := min_le_right _ _
      _ ≤ ρ4p := min_le_left _ _
  have hρ4b' : ρ ≤ ρ4b := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ min ρ3b (min ρ4p ρ4b) := min_le_right _ _
      _ ≤ min ρ4p ρ4b := min_le_right _ _
      _ ≤ ρ4b := min_le_right _ _
  have hTHs1 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1 :=
    hTHs.trans hρ1
  have hUHs1 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ 1 :=
    hUHs.trans hρ1
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ch ^ 2 := by
    calc
      _ ≤ (Ch * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * 1) ^ 2 := pow_le_pow_left₀
        (mul_nonneg hCh (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hTHs1 hCh) 2
      _ = Ch ^ 2 := by rw [mul_one]
  have hU2 : covariantJetNormSq (I := I) (M := M) g 2 U ≤ Ch ^ 2 := by
    calc
      _ ≤ (Ch * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs U
      _ ≤ (Ch * 1) ^ 2 := pow_le_pow_left₀
        (mul_nonneg hCh (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hUHs1 hCh) 2
      _ = Ch ^ 2 := by rw [mul_one]
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ (Ch * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
  have hTHs2p := hTHs.trans hρ2p'
  have hUHs2p := hUHs.trans hρ2p'
  have hTHs2b := hTHs.trans hρ2b'
  have hUHs2b := hUHs.trans hρ2b'
  have hTHs3p := hTHs.trans hρ3p'
  have hUHs3p := hUHs.trans hρ3p'
  have hTHs3b := hTHs.trans hρ3b'
  have hUHs3b := hUHs.trans hρ3b'
  have hTHs4p := hTHs.trans hρ4p'
  have hUHs4p := hUHs.trans hρ4p'
  have hTHs4b := hTHs.trans hρ4b'
  have hUHs4b := hUHs.trans hρ4b'
  let Tr2T : SmoothCcTensor g 4 2 := reindexedPureTrace (I := I) (M := M) g gT 2 σ
  let Tr2U : SmoothCcTensor g 4 2 := reindexedPureTrace (I := I) (M := M) g gU 2 σ
  let Tr3T : SmoothCcTensor g 5 3 :=
    reindexedPureTrace (I := I) (M := M) g gT 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let Tr3U : SmoothCcTensor g 5 3 :=
    reindexedPureTrace (I := I) (M := M) g gU 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let Tr4T : SmoothCcTensor g 6 4 :=
    reindexedPureTrace (I := I) (M := M) g gT 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let Tr4U : SmoothCcTensor g 6 4 :=
    reindexedPureTrace (I := I) (M := M) g gU 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let K0T : SmoothCcTensor g 0 3 := lieCorrectionZeroKappa (I := I) (M := M) g gT g
  let K0U : SmoothCcTensor g 0 3 := lieCorrectionZeroKappa (I := I) (M := M) g gU g
  let KbT : SmoothCcTensor g 0 3 := backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB
  let KbU : SmoothCcTensor g 0 3 := backgroundConnectionDifferenceLowering (I := I) (M := M) g gU gB
  let S5T : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 K0T
  let S5U : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 K0U
  let E3T : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 KbT
  let E3U : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 KbU
  let S4T : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3 Tr3T S5T
  let S4U : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3 Tr3U S5U
  let S3T : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T
  let S3U : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U
  let S2T : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4 Tr4T S3T
  let S2U : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4 Tr4U S3U
  have hTr2U : covariantJetNormSq (I := I) (M := M) g 2 Tr2U ≤ Bt2 ^ 2 := by
    rw [show Tr2U = reindexedPureTrace (I := I) (M := M) g gU 2 σ by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb2 U gU hUtie hUHs2b
  have hTr2D : covariantJetNormSq (I := I) (M := M) g 2 (Tr2T - Tr2U) ≤
      (Ct2 * N) ^ 2 := by
    rw [show Tr2T - Tr2U = reindexedPureTrace (I := I) (M := M) g gT 2 σ -
        reindexedPureTrace (I := I) (M := M) g gU 2 σ by rfl, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp2 T U gT gU hTtie hUtie hTHs2p hUHs2p
  have hTr3T : covariantJetNormSq (I := I) (M := M) g 2 Tr3T ≤ Bt3 ^ 2 := by
    rw [show Tr3T = reindexedPureTrace (I := I) (M := M) g gT 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb3 T gT hTtie hTHs3b
  have hTr3U : covariantJetNormSq (I := I) (M := M) g 2 Tr3U ≤ Bt3 ^ 2 := by
    rw [show Tr3U = reindexedPureTrace (I := I) (M := M) g gU 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb3 U gU hUtie hUHs3b
  have hTr3D : covariantJetNormSq (I := I) (M := M) g 2 (Tr3T - Tr3U) ≤
      (Ct3 * N) ^ 2 := by
    rw [show Tr3T - Tr3U = reindexedPureTrace (I := I) (M := M) g gT 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour - reindexedPureTrace (I := I) (M := M) g gU 3
          lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp3 T U gT gU hTtie hUtie hTHs3p hUHs3p
  have hTr4T : covariantJetNormSq (I := I) (M := M) g 2 Tr4T ≤ Bt4 ^ 2 := by
    rw [show Tr4T = reindexedPureTrace (I := I) (M := M) g gT 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb4 T gT hTtie hTHs4b
  have hTr4U : covariantJetNormSq (I := I) (M := M) g 2 Tr4U ≤ Bt4 ^ 2 := by
    rw [show Tr4U = reindexedPureTrace (I := I) (M := M) g gU 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb4 U gU hUtie hUHs4b
  have hTr4D : covariantJetNormSq (I := I) (M := M) g 2 (Tr4T - Tr4U) ≤
      (Ct4 * N) ^ 2 := by
    rw [show Tr4T - Tr4U = reindexedPureTrace (I := I) (M := M) g gT 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne - reindexedPureTrace (I := I) (M := M) g gU 4
          lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp4 T U gT gU hTtie hUtie hTHs4p hUHs4p
  have hK0T : covariantJetNormSq (I := I) (M := M) g 2 K0T ≤ (4 * A) ^ 2 := by
    simpa only [K0T, covariantJetNormSq, Nat.reduceAdd] using
      kappaSelf_h2 (I := I) (M := M) g gT T hTtie A
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hT3)
  have hK0D : covariantJetNormSq (I := I) (M := M) g 2 (K0T - K0U) ≤
      (4 * D3) ^ 2 := by
    have hk := kappa_self_pair_h2 (I := I) (M := M) g gT gU T U hTtie hUtie
    have hk' : covariantJetNormSq (I := I) (M := M) g 2 (K0T - K0U) ≤
        10 * covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
      simpa only [K0T, K0U, covariantJetNormSq, Nat.reduceAdd] using hk
    calc
      _ ≤ 10 * covariantJetNormSq (I := I) (M := M) g 3 (T - U) := hk'
      _ ≤ 10 * D3 ^ 2 := mul_le_mul_of_nonneg_left hTU3 (by norm_num)
      _ ≤ (4 * D3) ^ 2 := ten_mul_sq_le_four_mul_sq D3
  have hKbT : covariantJetNormSq (I := I) (M := M) g 2 KbT ≤ BK ^ 2 := by
    simpa only [KbT, BK] using hkOne gT T hTtie Ch hCh hT2
  have hKbU : covariantJetNormSq (I := I) (M := M) g 2 KbU ≤ BK ^ 2 := by
    simpa only [KbU, BK] using hkOne gU U hUtie Ch hCh hU2
  have hKbD : covariantJetNormSq (I := I) (M := M) g 2 (KbT - KbU) ≤
      (CK * N) ^ 2 := by
    have hk := hkPair gT gU T U hTtie hUtie (Ch * N)
      (mul_nonneg hCh hN) hTU2
    simpa only [KbT, KbU, CK, mul_assoc] using hk
  have hS5T : covariantJetNormSq (I := I) (M := M) g 2 S5T ≤ (A5 * A) ^ 2 := by
    have hs := slotIter_h2b (I := I) (M := M) g 0 3 2 K0T (4 * A)
      (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hK0T)
    simpa only [S5T, covariantJetNormSq, Nat.reduceAdd, A5, sf2, mul_assoc] using hs
  have hS5D : covariantJetNormSq (I := I) (M := M) g 2 (S5T - S5U) ≤
      (D5 * D3) ^ 2 := by
    rw [show S5T - S5U =
        slotExtendIter (I := I) (M := M) g 0 3 2 (K0T - K0U) by
      dsimp only [S5T, S5U]
      rw [slotExtendIter_sub]]
    have hs := slotIter_h2b (I := I) (M := M) g 0 3 2
      (K0T - K0U) (4 * D3)
      (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hK0D)
    simpa only [covariantJetNormSq, Nat.reduceAdd, D5, sf2, mul_assoc] using hs
  have hE3T : covariantJetNormSq (I := I) (M := M) g 2 E3T ≤ AK ^ 2 := by
    simpa only [E3T, AK, sf3, covariantJetNormSq, Nat.reduceAdd] using
      slotIter_h2b (I := I) (M := M) g 0 3 3 KbT BK
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hKbT)
  have hE3U : covariantJetNormSq (I := I) (M := M) g 2 E3U ≤ AK ^ 2 := by
    simpa only [E3U, AK, sf3, covariantJetNormSq, Nat.reduceAdd] using
      slotIter_h2b (I := I) (M := M) g 0 3 3 KbU BK
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hKbU)
  have hE3D : covariantJetNormSq (I := I) (M := M) g 2 (E3T - E3U) ≤
      (DK * N) ^ 2 := by
    rw [show E3T - E3U =
        slotExtendIter (I := I) (M := M) g 0 3 3 (KbT - KbU) by
      dsimp only [E3T, E3U]
      rw [slotExtendIter_sub]]
    have hs := slotIter_h2b (I := I) (M := M) g 0 3 3
      (KbT - KbU) (CK * N)
      (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hKbD)
    simpa only [covariantJetNormSq, Nat.reduceAdd, DK, sf3, mul_assoc] using hs
  have hS4T : covariantJetNormSq (I := I) (M := M) g 2 S4T ≤ (A4 * A) ^ 2 := by
    have hs := hone3 Tr3T S5T Bt3 (A5 * A) hBt3
      (mul_nonneg hA5 hA) hTr3T hS5T
    calc
      _ ≤ (O3 * Bt3 * (A5 * A)) ^ 2 := by simpa only [S4T] using hs
      _ = (A4 * A) ^ 2 := by
        rw [pairing_single_stage_factorization]
  have hS4D : covariantJetNormSq (I := I) (M := M) g 2 (S4T - S4U) ≤
      (D40 * D3 + D41 * A * N) ^ 2 := by
    have hp := hpair3 Tr3T Tr3U S5T S5U (Ct3 * N) Bt3
      (A5 * A) (D5 * D3) (mul_nonneg hCt3 hN) hBt3
      (mul_nonneg hA5 hA) (mul_nonneg hD5 hD3)
      hTr3D hTr3U hS5T hS5D
    calc
      _ ≤ (P3 * ((Ct3 * N) * (A5 * A) + Bt3 * (D5 * D3))) ^ 2 := by
        simpa only [S4T, S4U] using hp
      _ = (D40 * D3 + D41 * A * N) ^ 2 := by
        rw [pairing_base_stage_factorization]
  have hS3T : covariantJetNormSq (I := I) (M := M) g 2 S3T ≤ (A3 * A) ^ 2 := by
    have hs := honek E3T S4T AK (A4 * A) hAK
      (mul_nonneg hA4 hA) hE3T hS4T
    calc
      _ ≤ (Ok * AK * (A4 * A)) ^ 2 := by simpa only [S3T] using hs
      _ = (A3 * A) ^ 2 := by
        rw [pairing_single_stage_factorization]
  have hS3D : covariantJetNormSq (I := I) (M := M) g 2 (S3T - S3U) ≤
      (D30 * D3 + D31 * A * N) ^ 2 := by
    have hp := hpairk E3T E3U S4T S4U (DK * N) AK
      (A4 * A) (D40 * D3 + D41 * A * N)
      (mul_nonneg hDK hN) hAK (mul_nonneg hA4 hA)
      (add_nonneg (mul_nonneg hD40 hD3)
        (mul_nonneg (mul_nonneg hD41 hA) hN))
      hE3D hE3U hS4T hS4D
    calc
      _ ≤ (Pk * ((DK * N) * (A4 * A) +
          AK * (D40 * D3 + D41 * A * N))) ^ 2 := by
        simpa only [S3T, S3U] using hp
      _ = (D30 * D3 + D31 * A * N) ^ 2 := by
        rw [pairing_difference_stage_factorization]
  have hS2T : covariantJetNormSq (I := I) (M := M) g 2 S2T ≤ (A2 * A) ^ 2 := by
    have hs := hone4 Tr4T S3T Bt4 (A3 * A) hBt4
      (mul_nonneg hA3 hA) hTr4T hS3T
    calc
      _ ≤ (O4 * Bt4 * (A3 * A)) ^ 2 := by simpa only [S2T] using hs
      _ = (A2 * A) ^ 2 := by
        rw [pairing_single_stage_factorization]
  have hS2D : covariantJetNormSq (I := I) (M := M) g 2 (S2T - S2U) ≤
      (D20 * D3 + D21 * A * N) ^ 2 := by
    have hp := hpair4 Tr4T Tr4U S3T S3U (Ct4 * N) Bt4
      (A3 * A) (D30 * D3 + D31 * A * N)
      (mul_nonneg hCt4 hN) hBt4 (mul_nonneg hA3 hA)
      (add_nonneg (mul_nonneg hD30 hD3)
        (mul_nonneg (mul_nonneg hD31 hA) hN))
      hTr4D hTr4U hS3T hS3D
    calc
      _ ≤ (P4 * ((Ct4 * N) * (A3 * A) +
          Bt4 * (D30 * D3 + D31 * A * N))) ^ 2 := by
        simpa only [S2T, S2U] using hp
      _ = (D20 * D3 + D21 * A * N) ^ 2 := by
        rw [pairing_difference_stage_factorization]
  have hp := hpair2 Tr2T Tr2U S2T S2U (Ct2 * N) Bt2
    (A2 * A) (D20 * D3 + D21 * A * N)
    (mul_nonneg hCt2 hN) hBt2 (mul_nonneg hA2 hA)
    (add_nonneg (mul_nonneg hD20 hD3)
      (mul_nonneg (mul_nonneg hD21 hA) hN))
    hTr2D hTr2U hS2T hS2D
  have hhalfT : backgroundMixedConnectionHalf (I := I) (M := M) g gT gB σ =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Tr2T S2T := by rfl
  have hhalfU : backgroundMixedConnectionHalf (I := I) (M := M) g gU gB σ =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Tr2U S2U := by rfl
  rw [hhalfT, hhalfU]
  calc
    _ ≤ (P2 * ((Ct2 * N) * (A2 * A) +
        Bt2 * (D20 * D3 + D21 * A * N))) ^ 2 := hp
    _ = (B0 * D3 + B1 * A * N) ^ 2 := by
      rw [pairing_difference_stage_factorization]

theorem exists_lieCorrectionZeroMixedConnection_backgroundDifference_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
              (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) ≤
          (B0 * D3 +
            B1 * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (T - U)‖ +
            B1 * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C0, C1, hρ, hC0, hC1, hhalf⟩ :=
    exists_backgroundMixedConnectionHalf_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let B0 : ℝ := 4 * C0
  let B1 : ℝ := 4 * C1
  have hB0 : 0 ≤ B0 := mul_nonneg (by norm_num) hC0
  have hB1 : 0 ≤ B1 := mul_nonneg (by norm_num) hC1
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hTtie hUtie hTHs hUHs A D3 hA hD3 hT3 hTU3
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Q : ℝ := C0 * D3 + C1 * A * N
  let Q' : ℝ := C0 * D3 + C1 * N + C1 * A * N
  have hN : 0 ≤ N := norm_nonneg _
  have hQ : 0 ≤ Q :=
    add_nonneg (mul_nonneg hC0 hD3) (mul_nonneg (mul_nonneg hC1 hA) hN)
  have hQ' : 0 ≤ Q' :=
    add_nonneg (add_nonneg (mul_nonneg hC0 hD3) (mul_nonneg hC1 hN))
      (mul_nonneg (mul_nonneg hC1 hA) hN)
  have hQQ' : Q ≤ Q' := by
    dsimp only [Q, Q']
    nlinarith [mul_nonneg hC1 hN]
  let D0 : SmoothCcTensor g 2 2 :=
    backgroundMixedConnectionHalf (I := I) (M := M) g gT gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
      backgroundMixedConnectionHalf (I := I) (M := M) g gU gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let D1 : SmoothCcTensor g 2 2 :=
    backgroundMixedConnectionHalf (I := I) (M := M) g gT gB
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
      backgroundMixedConnectionHalf (I := I) (M := M) g gU gB
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  have hD0 : covariantJetNormSq (I := I) (M := M) g 2 D0 ≤ Q ^ 2 := by
    simpa only [D0, Q, N] using hhalf lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne T U gT gU
      hTtie hUtie hTHs hUHs A D3 hA hD3 hT3 hTU3
  have hD1 : covariantJetNormSq (I := I) (M := M) g 2 D1 ≤ Q ^ 2 := by
    simpa only [D1, Q, N] using
      hhalf (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) T U gT gU
        hTtie hUtie hTHs hUHs A D3 hA hD3 hT3 hTU3
  have hsum : covariantJetNormSq (I := I) (M := M) g 2 (D0 + D1) ≤
      (2 * Q) ^ 2 := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 D0 +
          covariantJetNormSq (I := I) (M := M) g 2 D1) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 D0 D1
      _ ≤ 2 * (Q ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hD0 hD1) (by norm_num)
      _ = (2 * Q) ^ 2 := by ring
  have heq :
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g) =
      (2 : ℝ) • (D0 + D1) := by
    rw [lieCorrectionZeroMixedConnection_backgroundDifference_eq (I := I) (M := M) g gT gB,
      lieCorrectionZeroMixedConnection_backgroundDifference_eq (I := I) (M := M) g gU gB]
    dsimp only [D0, D1]
    module
  rw [heq, covariantJetNormSq_smul]
  norm_num
  calc
    4 * covariantJetNormSq (I := I) (M := M) g 2 (D0 + D1) ≤
        4 * (2 * Q) ^ 2 := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (4 * Q) ^ 2 := by ring
    _ ≤ (4 * Q') ^ 2 := pow_le_pow_left₀
      (mul_nonneg (by norm_num) hQ)
      (mul_le_mul_of_nonneg_left hQQ' (by norm_num)) 2
    _ = (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
      dsimp only [B0, B1, Q', N]
      ring

private lemma four_six_sq_le_two_three_sq
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a ^ 2 + 6 * b ^ 2 ≤ (2 * a + 3 * b) ^ 2 := by
  nlinarith only [mul_nonneg ha hb, sq_nonneg b]

private lemma two_three_mul_eq
    (C A K X Y : ℝ) :
    2 * (C * A * X) + 3 * (C * Y * K) =
      (2 * C * A) * X + (3 * C * K) * Y := by
  ring

private theorem deTurckLieBackgroundDifferenceLoweredCoefficient_raw_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      ∀ (gT gU : SmoothRiemannianMetric I M) (X Y : ℝ),
        0 ≤ X → 0 ≤ Y →
        covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
              metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ X ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
              deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤ Y ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
              deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU gB) ≤
          (P * X + Q * Y) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 0 3 4
  let JA : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gB)
  let JC : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifferenceCoefficient (I := I) g gB)
  let KA : ℝ := Real.sqrt JA
  let KC : ℝ := Real.sqrt JC
  let P : ℝ := 2 * Ca * KA
  let Q : ℝ := 3 * Ca * KC
  have hJA : 0 ≤ JA := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hJC : 0 ≤ JC := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hKA : 0 ≤ KA := Real.sqrt_nonneg _
  have hKC : 0 ≤ KC := Real.sqrt_nonneg _
  have hKAsq : KA ^ 2 = JA := by
    simpa only [KA] using Real.sq_sqrt hJA
  have hKCsq : KC ^ 2 = JC := by
    simpa only [KC] using Real.sq_sqrt hJC
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (by norm_num) hCa) hKA
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (by norm_num) hCa) hKC
  refine ⟨P, Q, hP, hQ, ?_⟩
  intro gT gU X Y hX hY hconn harm
  let X1 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 0)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gB)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU))
  let X2 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 1)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gB))
  let X3 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 2)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gB))
  let a : ℝ := Ca * KA * X
  let b : ℝ := Ca * Y * KC
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hCa hKA) hX
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hCa hY) hKC
  have hX1 : covariantJetNormSq (I := I) (M := M) g 2 X1 ≤ a ^ 2 := by
    dsimp only [X1]
    rw [covariantJetNormSq_domDomCongrSection]
    exact happ _ _ KA X hKA hX (le_of_eq hKAsq.symm) hconn
  have hX2 : covariantJetNormSq (I := I) (M := M) g 2 X2 ≤ b ^ 2 := by
    dsimp only [X2]
    rw [covariantJetNormSq_domDomCongrSection]
    exact happ _ _ Y KC hY hKC harm (le_of_eq hKCsq.symm)
  have hX3 : covariantJetNormSq (I := I) (M := M) g 2 X3 ≤ b ^ 2 := by
    dsimp only [X3]
    rw [covariantJetNormSq_domDomCongrSection]
    exact happ _ _ Y KC hY hKC harm (le_of_eq hKCsq.symm)
  have h12sum := covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-1 : ℝ) • X1) X2
  have h123sum := covariantJetNormSq_add_le (I := I) (M := M) g 2
    ((-1 : ℝ) • X1 + X2) X3
  have hneg : covariantJetNormSq (I := I) (M := M) g 2 ((-1 : ℝ) • X1) =
      covariantJetNormSq (I := I) (M := M) g 2 X1 := by
    rw [covariantJetNormSq_smul]
    norm_num
  have hsum : covariantJetNormSq (I := I) (M := M) g 2
      (((-1 : ℝ) • X1 + X2) + X3) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 X1 +
          4 * covariantJetNormSq (I := I) (M := M) g 2 X2 +
          2 * covariantJetNormSq (I := I) (M := M) g 2 X3 := by
    rw [hneg] at h12sum
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (((-1 : ℝ) • X1 + X2) + X3) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 ((-1 : ℝ) • X1 + X2) +
            covariantJetNormSq (I := I) (M := M) g 2 X3) := h123sum
      _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 X1 +
              covariantJetNormSq (I := I) (M := M) g 2 X2) +
            covariantJetNormSq (I := I) (M := M) g 2 X3) :=
        mul_le_mul_of_nonneg_left (add_le_add h12sum le_rfl) (by norm_num)
      _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 X1 +
          4 * covariantJetNormSq (I := I) (M := M) g 2 X2 +
          2 * covariantJetNormSq (I := I) (M := M) g 2 X3 := by ring
  rw [deTurckLieBackgroundDifferenceLoweredCoefficient_sub (I := I) (M := M) g gT gU gB]
  change covariantJetNormSq (I := I) (M := M) g 2
    (((-1 : ℝ) • X1 + X2) + X3) ≤ _
  calc
    _ ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * b ^ 2 := by
      exact hsum.trans
        (add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hX1 (show 0 ≤ (4 : ℝ) by norm_num))
            (mul_le_mul_of_nonneg_left hX2 (show 0 ≤ (4 : ℝ) by norm_num)))
          (mul_le_mul_of_nonneg_left hX3 (show 0 ≤ (2 : ℝ) by norm_num)))
    _ = 4 * a ^ 2 + 6 * b ^ 2 := by ring
    _ ≤ (2 * a + 3 * b) ^ 2 := four_six_sq_le_two_three_sq a b ha hb
    _ = (P * X + Q * Y) ^ 2 := by
      rw [two_three_mul_eq]

private theorem deTurckLieBackgroundDifferenceLoweredCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU gB) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨P, Q, hP, hQ, hraw⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_raw_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨S0, S1, hS0, hS1, hs⟩ :=
    exists_bilinearSlotInsertionCoefficient_connectionDifferenceEndomorphism_jet_two_difference_bound (I := I) (M := M) hDim g
  let fr : ℝ := Module.finrank ℝ E
  let B0 : ℝ → ℝ := fun R => P * W0 R + Q * (fr * S0 R)
  let B1 : ℝ → ℝ := fun R => P * W1 R + Q * (fr * S1 R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact add_nonneg (mul_nonneg hP (hW0 R hR))
      (mul_nonneg hQ (mul_nonneg hfr (hS0 R hR)))
  · intro R hR
    exact add_nonneg (mul_nonneg hP (hW1 R hR))
      (mul_nonneg hQ (mul_nonneg hfr (hS1 R hR)))
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    let X : ℝ := W0 R * D3 + W1 R * D2 + W1 R * A * D2
    let Y : ℝ := fr * S0 R * D3 + fr * S1 R * D2 +
      fr * S1 R * A * D2
    have hX : 0 ≤ X :=
      add_nonneg
        (add_nonneg (mul_nonneg (hW0 R hR) hD3)
          (mul_nonneg (hW1 R hR) hD2))
        (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
    have hY : 0 ≤ Y :=
      add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hfr (hS0 R hR)) hD3)
          (mul_nonneg (mul_nonneg hfr (hS1 R hR)) hD2))
        (mul_nonneg (mul_nonneg (mul_nonneg hfr (hS1 R hR)) hA) hD2)
    have hconnEq :
        metricLoweredConnectionDifference (I := I) (M := M) g gT g -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g =
          metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
      simp only [metricLoweredConnectionDifference]
      module
    have hconn : covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ X ^ 2 := by
      rw [← hconnEq]
      dsimp only [X]
      exact hw gT gU g T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    have harm : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤ Y ^ 2 := by
      rw [deTurckLieCovariantDerivativeSecondOrderCoefficient, deTurckLieCovariantDerivativeSecondOrderCoefficient]
      dsimp only [Y, fr]
      exact hs gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    calc
      _ ≤ (P * X + Q * Y) ^ 2 := hraw gT gU X Y hX hY hconn harm
      _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
        dsimp only [B0, B1, X, Y]
        ring

private theorem deTurckLieBackgroundDifferenceLoweredCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ C0 C1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C1 R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) ≤
        (C0 R + C1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB)
  let K : ℝ := Real.sqrt J0
  let C0 : ℝ → ℝ := fun R => 2 * (K + B1 0 * R)
  let C1 : ℝ → ℝ := fun R => 2 * (B0 0 + B1 0 * R)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = J0 := by
    simpa only [K] using Real.sq_sqrt hJ0
  refine ⟨C0, C1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg hK (mul_nonneg (hB1 0 (by norm_num)) hR))
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (hB0 0 (by norm_num))
        (mul_nonneg (hB1 0 (by norm_num)) hR))
  · intro gT T hT hTtie δ hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hzero : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
          ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
      intro x u v
      rw [ccTensorBilin_zero, ccTensorBilin_zero]
    have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
        g.inner x u v = g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
      intro x u v
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      ring
    have hzeroOp : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ := by
      intro x v w
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      simpa only [zero_add, mul_zero, abs_zero] using
        (mul_nonneg (mul_nonneg hδ0 (Real.sqrt_nonneg (g.inner x v v)))
          (Real.sqrt_nonneg (g.inner x w w)))
    have hz2 : covariantJetNormSq (I := I) (M := M) g 2
        (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
      rw [covariantJetNormSq_zero]
      norm_num
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
        (T - (0 : SmoothCcTensor g 0 2)) ≤ R ^ 2 := by
      simpa only [sub_zero] using hT2
    have hTU3 : covariantJetNormSq (I := I) (M := M) g 3
        (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
      simpa only [sub_zero] using hT3
    have hpair0 : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB) ≤
        (B0 0 * A + B1 0 * R + B1 0 * A * R) ^ 2 :=
      hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hzero hTtie hzeroTie hδ_le hδ0 hδT hzeroOp
        0 A R A (by norm_num) hA hR hA hz2 hT3 hTU2 hTU3
    have hdecomp : deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB =
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB) +
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB := by
      module
    let L : ℝ := B0 0 * A + B1 0 * R + B1 0 * A * R
    have hL : 0 ≤ L := by
      dsimp only [L]
      exact add_nonneg
        (add_nonneg (mul_nonneg (hB0 0 (by norm_num)) hA)
          (mul_nonneg (hB1 0 (by norm_num)) hR))
        (mul_nonneg (mul_nonneg (hB1 0 (by norm_num)) hA) hR)
    have hmain : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) ≤
          2 * (L ^ 2 + J0) := by
      rw [hdecomp]
      exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (by simpa only [L] using hpair0) le_rfl) (by norm_num))
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) ≤
        2 * (L ^ 2 + J0) := hmain
      _ = 2 * (L ^ 2 + K ^ 2) := by rw [hKsq]
      _ ≤ (2 * (K + L)) ^ 2 := by
        nlinarith [mul_nonneg hK hL]
      _ = (C0 R + C1 R * A) ^ 2 := by
        dsimp only [C0, C1, L]
        ring

private theorem reindexedThirdSlot_pairing_secondOrder_bound
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
          slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  have hsymm : ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    rw [ccTensor02Symm_sub,
      ccTensor02Symm_eq_self (I := I) (M := M) g T hT,
      ccTensor02Symm_eq_self (I := I) (M := M) g U hU]
  rw [← slotInsertEndoCc_sub,
    RicciDeTurckLowOrder.fullRev_sub (I := I) (M := M)
      g gT gU T U hTtie hUtie]
  exact covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le (I := I) (M := M) g 3 2 (T - U) hsymm

private theorem reindexedThirdSlot_secondOrder_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ),
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤
        (B R) ^ 2 := by
  let A0 : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 A0
  let fr : ℝ := Module.finrank ℝ E
  let L : ℝ → ℝ := fun R => 2 * (fr ^ 3 * R ^ 2 + J0)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A0
  refine ⟨B, fun R => Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie R hP2
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  let A : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gm g)
  have hpair : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    simpa only [A, A0, fr, sub_zero] using
      reindexedThirdSlot_pairing_secondOrder_bound (I := I) (M := M) g gm g P
        (0 : SmoothCcTensor g 0 2) hP hzero htie hzeroTie
  have hpairR : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * R ^ 2 :=
    hpair.trans (mul_le_mul_of_nonneg_left hP2 (by positivity))
  have hL : 0 ≤ L R := by
    dsimp only [L]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by positivity) (sq_nonneg R)) hJ0)
  have hBsq : (B R) ^ 2 = L R := by
    simpa only [B] using Real.sq_sqrt hL
  have hAeq : A = (A - A0) + A0 := by module
  change covariantJetNormSq (I := I) (M := M) g 2 A ≤ (B R) ^ 2
  rw [hAeq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((A - A0) + A0) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (A - A0) +
          covariantJetNormSq (I := I) (M := M) g 2 A0) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 (A - A0) A0
    _ ≤ 2 * (fr ^ 3 * R ^ 2 + J0) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hpairR le_rfl) (by norm_num)
    _ = L R := by rfl
    _ = (B R) ^ 2 := hBsq.symm

private theorem deTurckLieBackgroundDifferenceCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨Br, hBr, hrev⟩ := reindexedThirdSlot_secondOrder_bound (I := I) (M := M) g
  obtain ⟨C, hC, happ⟩ := exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 0 4 4
  obtain ⟨P0, P1, hP0, hP1, hlowPair⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨D0, D1, hD0, hD1, hlowBdd⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_secondOrder_bound (I := I) (M := M) hDim g gB
  let fr : ℝ := Module.finrank ℝ E
  let sf : ℝ := Real.sqrt (fr ^ 3)
  let B0 : ℝ → ℝ := fun R => 2 * C * (Br R * P0 R)
  let B1 : ℝ → ℝ := fun R =>
    2 * C * (sf * (D0 R + D1 R) + Br R * P1 R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hsf : 0 ≤ sf := Real.sqrt_nonneg _
  have hsfSq : sf ^ 2 = fr ^ 3 := by
    simpa only [sf] using Real.sq_sqrt (pow_nonneg hfr 3)
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (mul_nonneg (hBr R) (hP0 R hR))
  · intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg
        (mul_nonneg hsf (add_nonneg (hD0 R hR) (hD1 R hR)))
        (mul_nonneg (hBr R) (hP1 R hR)))
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
    let ST : SmoothCcTensor g 4 4 :=
      slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gT g)
    let SU : SmoothCcTensor g 4 4 :=
      slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gU g)
    let LT : SmoothCcTensor g 0 4 :=
      deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB
    let LU : SmoothCcTensor g 0 4 :=
      deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU gB
    let HT : SmoothCcTensor g 0 4 :=
      ccOperatorFieldComp (I := I) (M := M) g 0 4 4 ST LT
    let HU : SmoothCcTensor g 0 4 :=
      ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU LU
    let FD : ℝ := sf * D2
    let FB : ℝ := Br R
    let WB : ℝ := D0 R + D1 R * A
    let WD : ℝ := P0 R * D3 + P1 R * D2 + P1 R * A * D2
    have hFD : 0 ≤ FD := mul_nonneg hsf hD2
    have hFB : 0 ≤ FB := hBr R
    have hWB : 0 ≤ WB :=
      add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
    have hWD : 0 ≤ WD :=
      add_nonneg
        (add_nonneg (mul_nonneg (hP0 R hR) hD3)
          (mul_nonneg (hP1 R hR) hD2))
        (mul_nonneg (mul_nonneg (hP1 R hR) hA) hD2)
    have hSD : covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) ≤ FD ^ 2 := by
      refine (reindexedThirdSlot_pairing_secondOrder_bound (I := I) (M := M) g gT gU T U
        hT hU hTtie hUtie).trans ?_
      calc
        fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
            fr ^ 3 * D2 ^ 2 :=
          mul_le_mul_of_nonneg_left hTU2 (pow_nonneg hfr 3)
        _ = FD ^ 2 := by
          simp only [FD, mul_pow, hsfSq]
    have hSU : covariantJetNormSq (I := I) (M := M) g 2 SU ≤ FB ^ 2 := by
      simpa only [SU, FB] using hrev gU U hU hUtie R hU2
    have hLT : covariantJetNormSq (I := I) (M := M) g 2 LT ≤ WB ^ 2 := by
      simpa only [LT, WB] using
        hlowBdd gT T hT hTtie hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hLD : covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) ≤ WD ^ 2 := by
      simpa only [LT, LU, WD] using
        hlowPair gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
          R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    have hhalf : covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) ≤
        (C * (FD * WB + FB * WD)) ^ 2 := by
      simpa only [HT, HU] using
        happ ST SU LT LU FD FB WB WD hFD hFB hWB hWD hSD hSU hLT hLD
    have hcore : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB =
        domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
          (HT - HU) := by
      rw [deTurckLieBackgroundDifferenceCoefficient, deTurckLieBackgroundDifferenceCoefficient]
      change (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HT + HT) -
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HU + HU) = _
      rw [domDomCongrSection_sub]
      module
    have hcoreJet : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) := by
      rw [hcore]
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
              (HT - HU)) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2
              (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU)) +
            covariantJetNormSq (I := I) (M := M) g 2 (HT - HU)) :=
          covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
        _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) := by
          rw [covariantJetNormSq_domDomCongrSection]
          ring
    let Z : ℝ := 2 * C * (FD * WB + FB * WD)
    let Qout : ℝ := B0 R * D3 + B1 R * D2 + B1 R * A * D2
    have hZ : 0 ≤ Z :=
      mul_nonneg (mul_nonneg (by norm_num) hC)
        (add_nonneg (mul_nonneg hFD hWB) (mul_nonneg hFB hWD))
    have hmain : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤ Z ^ 2 :=
      hcoreJet.trans <| calc
        4 * covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) ≤
            4 * (C * (FD * WB + FB * WD)) ^ 2 :=
          mul_le_mul_of_nonneg_left hhalf (by norm_num)
        _ = Z ^ 2 := by
          dsimp only [Z]
          ring
    have he0 : 0 ≤ 2 * C * sf * D1 R * D2 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hsf)
          (hD1 R hR)) hD2
    have he1 : 0 ≤ 2 * C * sf * D0 R * A * D2 :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hsf)
            (hD0 R hR)) hA) hD2
    have hQeq : Qout = Z +
        (2 * C * sf * D1 R * D2 + 2 * C * sf * D0 R * A * D2) := by
      dsimp only [Qout, Z, B0, B1, FD, FB, WB, WD]
      ring
    have hZQ : Z ≤ Qout := by
      rw [hQeq]
      exact le_add_of_nonneg_right (add_nonneg he0 he1)
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤ Z ^ 2 := hmain
      _ ≤ Qout ^ 2 := pow_le_pow_left₀ hZ hZQ 2
      _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
        rfl

private theorem deTurckLieBackgroundDifferenceCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ C0 C1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C1 R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤
        (C0 R + C1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    deTurckLieBackgroundDifferenceCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB)
  let K : ℝ := Real.sqrt J0
  let C0 : ℝ → ℝ := fun R => 2 * (K + B1 R * R)
  let C1 : ℝ → ℝ := fun R => 2 * (B0 R + B1 R * R)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = J0 := by
    simpa only [K] using Real.sq_sqrt hJ0
  refine ⟨C0, C1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg hK (mul_nonneg (hB1 R hR) hR))
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hR))
  · intro gT T hT hTtie δ hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hzero : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
          ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
      intro x u v
      rw [ccTensorBilin_zero, ccTensorBilin_zero]
    have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
        g.inner x u v = g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
      intro x u v
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      ring
    have hzeroOp : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ := by
      intro x v w
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      simpa only [zero_add, mul_zero, abs_zero] using
        (mul_nonneg (mul_nonneg hδ0 (Real.sqrt_nonneg (g.inner x v v)))
          (Real.sqrt_nonneg (g.inner x w w)))
    have hz2 : covariantJetNormSq (I := I) (M := M) g 2
        (0 : SmoothCcTensor g 0 2) ≤ R ^ 2 := by
      rw [covariantJetNormSq_zero]
      exact sq_nonneg R
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
        (T - (0 : SmoothCcTensor g 0 2)) ≤ R ^ 2 := by
      simpa only [sub_zero] using hT2
    have hTU3 : covariantJetNormSq (I := I) (M := M) g 3
        (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
      simpa only [sub_zero] using hT3
    have hpair0 : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB) ≤
        (B0 R * A + B1 R * R + B1 R * A * R) ^ 2 :=
      hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hzero hTtie hzeroTie hδ_le hδ0 hδT hzeroOp
        R A R A hR hA hR hA hT2 hz2 hT3 hTU2 hTU3
    have hdecomp : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB =
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB) +
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB := by
      module
    let L : ℝ := B0 R * A + B1 R * R + B1 R * A * R
    have hL : 0 ≤ L := by
      dsimp only [L]
      exact add_nonneg
        (add_nonneg (mul_nonneg (hB0 R hR) hA)
          (mul_nonneg (hB1 R hR) hR))
        (mul_nonneg (mul_nonneg (hB1 R hR) hA) hR)
    have hmain : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤
          2 * (L ^ 2 + J0) := by
      rw [hdecomp]
      exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (by simpa only [L] using hpair0) le_rfl) (by norm_num))
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤
        2 * (L ^ 2 + J0) := hmain
      _ = 2 * (L ^ 2 + K ^ 2) := by rw [hKsq]
      _ ≤ (2 * (K + L)) ^ 2 := by
        nlinarith [mul_nonneg hK hL]
      _ = (C0 R + C1 R * A) ^ 2 := by
        dsimp only [C0, C1, L]
        ring

private noncomputable def deTurckLieConnectionDifferenceDerivativeBackgroundTransfer
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    SmoothCcTensor g 2 6 :=
  rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
    (slotExtendIter (I := I) (M := M) g 0 4 2 S)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_sub
    (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 0 4) :
    deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g (A - B) =
      deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g A -
        deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g B := by
  unfold deTurckLieConnectionDifferenceDerivativeBackgroundTransfer
  rw [slotExtendIter_sub, rsDomDomCongrSection_sub]

private theorem covariantJetNormSq_two_deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_le
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g S) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 S := by
  unfold deTurckLieConnectionDifferenceDerivativeBackgroundTransfer
  rw [covariantJetNormSq_rsDomDomCongrSection]
  simpa only [covariantJetNormSq] using
    slotIter_h2 (I := I) (M := M) g 0 4 2 S

theorem exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_two_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N) ^ 2 := by
  obtain ⟨C, hC, happ⟩ := exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g 2 6 2
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hcore⟩ :=
    deTurckLieBackgroundDifferenceCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨Bt0, Bt1, hBt0, hBt1, hcoreBdd⟩ :=
    deTurckLieBackgroundDifferenceCoefficient_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρp, Cp, hρp, hCp, htracePair⟩ :=
    RicciDeTurckLowOrder.pairTrace_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρb, Pb, hρb, hPb, htraceBdd⟩ :=
    RicciDeTurckLowOrder.pair_trace_sobolev_two_bound (I := I) (M := M) hDim g
  let fr : ℝ := Module.finrank ℝ E
  let a : ℝ := C * fr
  let ρ : ℝ := min ρp ρb
  let S : ℝ → ℝ := fun R =>
    Pb * Bc1 R + Cp * Bt0 R + Cp * Bt1 R
  let B0 : ℝ → ℝ := fun R => a * (Pb * Bc0 R)
  let B1 : ℝ → ℝ := fun R => a * S R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have ha : 0 ≤ a := mul_nonneg hC hfr
  have hρ : 0 < ρ := lt_min hρp hρb
  refine ⟨ρ, B0, B1, hρ, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg ha (mul_nonneg hPb (hBc0 R hR))
  · intro R hR
    exact mul_nonneg ha
      (add_nonneg
        (add_nonneg (mul_nonneg hPb (hBc1 R hR))
          (mul_nonneg hCp (hBt0 R hR)))
        (mul_nonneg hCp (hBt1 R hR)))
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      hTHs hUHs R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
    dsimp only
    let N : ℝ :=
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    let PT : SmoothCcTensor g 6 2 :=
      cometricDoublePairTraceCoefficient (I := I) (M := M) g gT
    let PU : SmoothCcTensor g 6 2 :=
      cometricDoublePairTraceCoefficient (I := I) (M := M) g gU
    let XT : SmoothCcTensor g 2 6 :=
      deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB)
    let XU : SmoothCcTensor g 2 6 :=
      deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB)
    let YT : SmoothCcTensor g 2 2 :=
      ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PT XT
    let YU : SmoothCcTensor g 2 2 :=
      ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU XU
    let FT : SmoothCcTensor g 2 2 :=
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g
    let FU : SmoothCcTensor g 2 2 :=
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g
    let X : ℝ := Bc0 R * D3 + Bc1 R * D2 + Bc1 R * A * D2
    let Y : ℝ := Bt0 R + Bt1 R * A
    have hN : 0 ≤ N := norm_nonneg _
    have hX : 0 ≤ X :=
      add_nonneg
        (add_nonneg (mul_nonneg (hBc0 R hR) hD3)
          (mul_nonneg (hBc1 R hR) hD2))
        (mul_nonneg (mul_nonneg (hBc1 R hR) hA) hD2)
    have hY : 0 ≤ Y :=
      add_nonneg (hBt0 R hR) (mul_nonneg (hBt1 R hR) hA)
    have hFT : FT = (-1 : ℝ) • YT := by
      dsimp only [FT, YT, PT, XT]
      simpa only [deTurckLieConnectionDifferenceDerivativeBackgroundTransfer] using
        (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g gB gT)
    have hFU : FU = (-1 : ℝ) • YU := by
      dsimp only [FU, YU, PU, XU]
      simpa only [deTurckLieConnectionDifferenceDerivativeBackgroundTransfer] using
        (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g gB gU)
    have hFsub : FT - FU = (-1 : ℝ) • (YT - YU) := by
      rw [hFT, hFU]
      module
    have hXsub : XT - XU =
        deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) := by
      simpa only [XT, XU] using
        (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_sub (I := I) (M := M) g
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB)
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB)).symm
    have hTHsp : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) T‖ ≤ ρp := hTHs.trans (min_le_left _ _)
    have hUHsp : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρp := hUHs.trans (min_le_left _ _)
    have hUHsb : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρb := hUHs.trans (min_le_right _ _)
    have hPU : covariantJetNormSq (I := I) (M := M) g 2 PU ≤ Pb ^ 2 := by
      simpa only [PU] using htraceBdd U gU hUtie hUHsb
    have hPD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
        (Cp * N) ^ 2 := by
      simpa only [PT, PU, N] using
        htracePair T U gT gU hTtie hUtie hTHsp hUHsp
    have hcoreD : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤ X ^ 2 := by
      simpa only [X] using
        hcore gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
          R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
    have hcoreT : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤ Y ^ 2 := by
      simpa only [Y] using
        hcoreBdd gT T hT hTtie hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hXD : covariantJetNormSq (I := I) (M := M) g 2 (XT - XU) ≤
        (fr * X) ^ 2 := by
      rw [hXsub]
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
              (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
                deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB)) ≤
          fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
              deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) :=
          covariantJetNormSq_two_deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_le (I := I) (M := M) g _
        _ ≤ fr ^ 2 * X ^ 2 :=
          mul_le_mul_of_nonneg_left hcoreD (pow_nonneg hfr 2)
        _ = (fr * X) ^ 2 := by ring
    have hXT : covariantJetNormSq (I := I) (M := M) g 2 XT ≤
        (fr * Y) ^ 2 := by
      dsimp only [XT]
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
              (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB)) ≤
          fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) :=
          covariantJetNormSq_two_deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_le (I := I) (M := M) g _
        _ ≤ fr ^ 2 * Y ^ 2 :=
          mul_le_mul_of_nonneg_left hcoreT (pow_nonneg hfr 2)
        _ = (fr * Y) ^ 2 := by ring
    have hpairY : covariantJetNormSq (I := I) (M := M) g 2 (YT - YU) ≤
        (C * ((Cp * N) * (fr * Y) + Pb * (fr * X))) ^ 2 := by
      simpa only [YT, YU] using
        happ PT PU XT XU (Cp * N) Pb (fr * Y) (fr * X)
          (mul_nonneg hCp hN) hPb (mul_nonneg hfr hY)
          (mul_nonneg hfr hX) hPD hPU hXT hXD
    have hFjet : covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) =
        covariantJetNormSq (I := I) (M := M) g 2 (YT - YU) := by
      rw [hFsub]
      simpa only [neg_one_sq, one_mul] using
        (covariantJetNormSq_smul (I := I) (M := M) g 2 (-1 : ℝ) (YT - YU))
    let V : ℝ :=
      Pb * Bc0 R * D3 + Pb * Bc1 R * D2 + Pb * Bc1 R * A * D2 +
        Cp * Bt0 R * N + Cp * Bt1 R * A * N
    let W : ℝ :=
      Pb * Bc0 R * D3 + S R * D2 + S R * A * D2 + S R * N + S R * A * N
    have hPbBc : Pb * Bc1 R ≤ S R := by
      dsimp only [S]
      exact (le_add_of_nonneg_right (mul_nonneg hCp (hBt0 R hR))).trans
        (le_add_of_nonneg_right (mul_nonneg hCp (hBt1 R hR)))
    have hCpBt0 : Cp * Bt0 R ≤ S R := by
      dsimp only [S]
      exact (le_add_of_nonneg_left (mul_nonneg hPb (hBc1 R hR))).trans
        (le_add_of_nonneg_right (mul_nonneg hCp (hBt1 R hR)))
    have hCpBt1 : Cp * Bt1 R ≤ S R := by
      dsimp only [S]
      exact le_add_of_nonneg_left
        (add_nonneg (mul_nonneg hPb (hBc1 R hR))
          (mul_nonneg hCp (hBt0 R hR)))
    have hVleW : V ≤ W := by
      dsimp only [V, W]
      exact add_le_add
        (add_le_add
          (add_le_add
            (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hPbBc hD2))
            (by
              simpa only [mul_assoc] using
                mul_le_mul_of_nonneg_right hPbBc (mul_nonneg hA hD2)))
          (mul_le_mul_of_nonneg_right hCpBt0 hN))
        (by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right hCpBt1 (mul_nonneg hA hN))
    have hrootEq :
        C * ((Cp * N) * (fr * Y) + Pb * (fr * X)) = a * V := by
      dsimp only [a, V, X, Y]
      ring
    have htargetEq :
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
            B1 R * N + B1 R * A * N = a * W := by
      dsimp only [B0, B1, W]
      ring
    have hroot0 : 0 ≤ C * ((Cp * N) * (fr * Y) + Pb * (fr * X)) :=
      mul_nonneg hC
        (add_nonneg
          (mul_nonneg (mul_nonneg hCp hN) (mul_nonneg hfr hY))
          (mul_nonneg hPb (mul_nonneg hfr hX)))
    have hrootLe : C * ((Cp * N) * (fr * Y) + Pb * (fr * X)) ≤
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N := by
      rw [hrootEq, htargetEq]
      exact mul_le_mul_of_nonneg_left hVleW ha
    change covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
        B1 R * N + B1 R * A * N) ^ 2
    rw [hFjet]
    exact hpairY.trans (pow_le_pow_left₀ hroot0 hrootLe 2)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieCoefficient_backgroundDifference_split_secondOrder_bound
    (g gT gU gB : SmoothRiemannianMetric I M) :
    ((deTurckLieCoeffField (I := I) (M := M) g gT gB +
          lieCorrectionZeroField (I := I) (M := M) g gT gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gT g +
          lieCorrectionZeroField (I := I) (M := M) g gT g)) -
      ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
          lieCorrectionZeroField (I := I) (M := M) g gU gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gU g +
          lieCorrectionZeroField (I := I) (M := M) g gU g)) =
      (((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
            deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
            deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) +
        (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
            (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
          ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
            (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g gU g)))) +
      ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) := by
  rw [← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gT gB,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gT g,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gU gB,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gU g,
    lieCorrectionZero_decomp (I := I) (M := M) g gT gB,
    lieCorrectionZero_decomp (I := I) (M := M) g gT g,
    lieCorrectionZero_decomp (I := I) (M := M) g gU gB,
    lieCorrectionZero_decomp (I := I) (M := M) g gU g]
  module

private lemma weighted_three_sq_sum_eq (x y z : ℝ) :
    2 * (2 * (x ^ 2 + y ^ 2) + z ^ 2) =
      4 * x ^ 2 + 4 * y ^ 2 + 2 * z ^ 2 := by
  ring

private lemma weighted_three_sq_le_sum_sq
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    4 * x ^ 2 + 4 * y ^ 2 + 2 * z ^ 2 ≤
      (2 * (x + y + z)) ^ 2 := by
  nlinarith only [mul_nonneg hx hy, mul_nonneg hx hz,
    mul_nonneg hy hz, sq_nonneg z]

private lemma deTurckLieCoefficient_envelope_eq
    (a0 a1 b m0 m1 D3 D2 A N : ℝ) :
    2 * (a0 + b + m0) * D3 + 2 * (a1 + b + m1) * D2 +
        2 * (a1 + b + m1) * A * D2 + 2 * (a1 + b + m1) * N +
        2 * (a1 + b + m1) * A * N =
      2 * ((a0 * D3 + a1 * D2 + a1 * A * D2 + a1 * N + a1 * A * N) +
          b * (D3 + D2 + A * D2) + (m0 * D3 + m1 * N + m1 * A * N)) +
        2 * (m1 * D2 + m1 * A * D2 + b * N + b * A * N) := by
  ring

theorem exists_deTurckLieCoefficient_backgroundDifference_covariantJetNormSq_two_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
                lieCorrectionZeroField (I := I) (M := M) g gT gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gT g +
                lieCorrectionZeroField (I := I) (M := M) g gT g)) -
            ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
                lieCorrectionZeroField (I := I) (M := M) g gU gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gU g +
                lieCorrectionZeroField (I := I) (M := M) g gU g))) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N) ^ 2 := by
  obtain ⟨ρa, Ba0, Ba1, hρa, hBa0, hBa1, hDLa⟩ :=
    exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_two_difference_bound (I := I) (M := M) hDim g gB
  obtain ⟨Bb, hBb, hDLb⟩ :=
    exists_deTurckLieInsertionCorrection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρm, Bm0, Bm1, hρm, hBm0, hBm1, hAMix⟩ :=
    exists_lieCorrectionZeroMixedConnection_backgroundDifference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g gB
  let ρ : ℝ := min ρa ρm
  let B0 : ℝ → ℝ := fun R => 2 * (Ba0 R + Bb R + Bm0)
  let B1 : ℝ → ℝ := fun R => 2 * (Ba1 R + Bb R + Bm1)
  have hρ : 0 < ρ := lt_min hρa hρm
  refine ⟨ρ, B0, B1, hρ, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hBa0 R hR) (hBb R hR)) hBm0)
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hBa1 R hR) (hBb R hR)) hBm1)
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      hTHs hUHs R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    dsimp only
    let N : ℝ :=
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    let X : SmoothCcTensor g 2 2 :=
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)
    let Y : SmoothCcTensor g 2 2 :=
      ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g gU g))
    let Z : SmoothCcTensor g 2 2 :=
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)
    let SX : ℝ :=
      Ba0 R * D3 + Ba1 R * D2 + Ba1 R * A * D2 +
        Ba1 R * N + Ba1 R * A * N
    let SY : ℝ := Bb R * (D3 + D2 + A * D2)
    let SZ : ℝ := Bm0 * D3 + Bm1 * N + Bm1 * A * N
    have hN : 0 ≤ N := norm_nonneg _
    have hBa0R : 0 ≤ Ba0 R := hBa0 R hR
    have hBa1R : 0 ≤ Ba1 R := hBa1 R hR
    have hBbR : 0 ≤ Bb R := hBb R hR
    have hSX : 0 ≤ SX := by
      dsimp only [SX]
      exact add_nonneg
        (add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg hBa0R hD3) (mul_nonneg hBa1R hD2))
            (mul_nonneg (mul_nonneg hBa1R hA) hD2))
          (mul_nonneg hBa1R hN))
        (mul_nonneg (mul_nonneg hBa1R hA) hN)
    have hSY : 0 ≤ SY := by
      dsimp only [SY]
      exact mul_nonneg hBbR
        (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2))
    have hSZ : 0 ≤ SZ := by
      dsimp only [SZ]
      exact add_nonneg
        (add_nonneg (mul_nonneg hBm0 hD3) (mul_nonneg hBm1 hN))
        (mul_nonneg (mul_nonneg hBm1 hA) hN)
    have hTHsa : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) T‖ ≤ ρa := hTHs.trans (min_le_left _ _)
    have hUHsa : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρa := hUHs.trans (min_le_left _ _)
    have hTHsm : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) T‖ ≤ ρm := hTHs.trans (min_le_right _ _)
    have hUHsm : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρm := hUHs.trans (min_le_right _ _)
    have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ SX ^ 2 := by
      simpa only [X, SX, N] using
        hDLa gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
          hTHsa hUHsa R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3
          hTU2 hTU3
    have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ SY ^ 2 := by
      simpa only [Y, SY] using
        hDLb gT gU T U hT hU hTtie hUtie
          hδ_le hδ0 hδT hδ_le hδ0 hδU
          R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    have hZ : covariantJetNormSq (I := I) (M := M) g 2 Z ≤ SZ ^ 2 := by
      simpa only [Z, SZ, N] using
        hAMix gT gU T U hTtie hUtie hTHsm hUHsm
          A D3 hA hD3 hT3 hTU3
    have hsplit :
        ((deTurckLieCoeffField (I := I) (M := M) g gT gB +
              lieCorrectionZeroField (I := I) (M := M) g gT gB) -
            (deTurckLieCoeffField (I := I) (M := M) g gT g +
              lieCorrectionZeroField (I := I) (M := M) g gT g)) -
          ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
              lieCorrectionZeroField (I := I) (M := M) g gU gB) -
            (deTurckLieCoeffField (I := I) (M := M) g gU g +
              lieCorrectionZeroField (I := I) (M := M) g gU g)) =
        (X + Y) + Z := by
      simpa only [X, Y, Z] using
        deTurckLieCoefficient_backgroundDifference_split_secondOrder_bound (I := I) (M := M) g gT gU gB
    have hsum : covariantJetNormSq (I := I) (M := M) g 2 ((X + Y) + Z) ≤
        4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 2 ((X + Y) + Z) ≤
            2 * (covariantJetNormSq (I := I) (M := M) g 2 (X + Y) +
              covariantJetNormSq (I := I) (M := M) g 2 Z) :=
          covariantJetNormSq_add_le (I := I) (M := M) g 2 (X + Y) Z
        _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
                covariantJetNormSq (I := I) (M := M) g 2 Y) +
              covariantJetNormSq (I := I) (M := M) g 2 Z) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y) le_rfl)
            (by norm_num)
        _ ≤ 2 * (2 * (SX ^ 2 + SY ^ 2) + SZ ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)) hZ)
            (by norm_num)
        _ = 4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 :=
          weighted_three_sq_sum_eq SX SY SZ
    have hsq : 4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 ≤
        (2 * (SX + SY + SZ)) ^ 2 := by
      exact weighted_three_sq_le_sum_sq SX SY SZ hSX hSY hSZ
    let Extra : ℝ :=
      Bm1 * D2 + Bm1 * A * D2 + Bb R * N + Bb R * A * N
    have hExtra : 0 ≤ Extra := by
      dsimp only [Extra]
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hBm1 hD2)
            (mul_nonneg (mul_nonneg hBm1 hA) hD2))
          (mul_nonneg hBbR hN))
        (mul_nonneg (mul_nonneg hBbR hA) hN)
    have hlin :
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
            B1 R * N + B1 R * A * N =
          2 * (SX + SY + SZ) + 2 * Extra := by
      simpa only [B0, B1, SX, SY, SZ, Extra] using
        deTurckLieCoefficient_envelope_eq (Ba0 R) (Ba1 R) (Bb R) Bm0 Bm1 D3 D2 A N
    have hroot0 : 0 ≤ 2 * (SX + SY + SZ) :=
      mul_nonneg (by norm_num) (add_nonneg (add_nonneg hSX hSY) hSZ)
    have hrootLe : 2 * (SX + SY + SZ) ≤
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N := by
      rw [hlin]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hExtra)
    rw [hsplit]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 ((X + Y) + Z) ≤
          4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := hsum
      _ ≤ (2 * (SX + SY + SZ)) ^ 2 := hsq
      _ ≤ (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N) ^ 2 :=
        pow_le_pow_left₀ hroot0 hrootLe 2

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/BackgroundLieCorrectionBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Background/FirstOrder/Pairing.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq
  covariantJetNormSq_add_le covariantJetNormSq_nonneg covariantJetNormSq_smul)
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs ccTensorToHs_smul lieCorrectionZeroField)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def bg0Fam
    (g gB : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
      g gB T hδ hδZ s -
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
      g g T hδ hδZ s

omit [SigmaCompactSpace M] in
private theorem bg0Fam_eq
    (g gB : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    bg0Fam (I := I) (M := M) g gB T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      (deTurckLieCoeffField (I := I) (M := M) g gm gB +
          lieCorrectionZeroField (I := I) (M := M) g gm gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gm g +
          lieCorrectionZeroField (I := I) (M := M) g gm g) := by
  simp only [bg0Fam, RicciDeTurckLowOrder.pathIntegrand]
  module

omit [SigmaCompactSpace M] in
private theorem bg0Fam_joint
    (g gB : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2
      (bg0Fam (I := I) (M := M) g gB T hδ hδZ)
      (δ := δ) (δ' := δ) := by
  exact covariantJetJoint_sub (I := I) (M := M) g _ _
    (RicciDeTurckLowOrder.selfLow_joint
      (I := I) (M := M) g gB T hδ hδZ)
    (RicciDeTurckLowOrder.selfLow_joint
      (I := I) (M := M) g g T hδ hδZ)

private noncomputable def bg0PairInt
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (fun s =>
      bg0Fam (I := I) (M := M) g gB T hδT hδZ s -
        bg0Fam (I := I) (M := M) g gB U hδU hδZ s)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (covariantJetJoint_sub (I := I) (M := M) g _ _
      (bg0Fam_joint (I := I) (M := M) g gB T hδT hδZ)
      (bg0Fam_joint (I := I) (M := M) g gB U hδU hδZ))

omit [SigmaCompactSpace M] in
private theorem bg0PairInt_toModel
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (x : M) :
    TensorRSSpace.toModel
        ((bg0PairInt (I := I) (M := M)
          g gB T U hδ_lt hδT hδU hδZ).toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((bg0Fam (I := I) (M := M) g gB T hδT hδZ s -
          bg0Fam (I := I) (M := M) g gB U hδU hδZ s).toSection x) := by
  unfold bg0PairInt
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g 2 2 _ _ _ _ _ x

omit [SigmaCompactSpace M] in
private theorem bg0_int_eq
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g gB T hδ_lt hδT hδZ -
        RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g T hδ_lt hδT hδZ) -
      (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g gB U hδ_lt hδU hδZ -
        RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g U hδ_lt hδU hδZ) =
      bg0PairInt (I := I) (M := M)
        g gB T U hδ_lt hδT hδU hδZ := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain (δ := δ) (δ' := δ) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hBT := jointContMDiff_toModel_continuous_slice
    (I := I) g 2 2
    (RicciDeTurckLowOrder.pathIntegrand
      (I := I) (M := M) g gB T hδT hδZ)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (RicciDeTurckLowOrder.selfLow_joint
      (I := I) (M := M) g gB T hδT hδZ) x
  have h0T := jointContMDiff_toModel_continuous_slice
    (I := I) g 2 2
    (RicciDeTurckLowOrder.pathIntegrand
      (I := I) (M := M) g g T hδT hδZ)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (RicciDeTurckLowOrder.selfLow_joint
      (I := I) (M := M) g g T hδT hδZ) x
  have hBU := jointContMDiff_toModel_continuous_slice
    (I := I) g 2 2
    (RicciDeTurckLowOrder.pathIntegrand
      (I := I) (M := M) g gB U hδU hδZ)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (RicciDeTurckLowOrder.selfLow_joint
      (I := I) (M := M) g gB U hδU hδZ) x
  have h0U := jointContMDiff_toModel_continuous_slice
    (I := I) g 2 2
    (RicciDeTurckLowOrder.pathIntegrand
      (I := I) (M := M) g g U hδU hδZ)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (RicciDeTurckLowOrder.selfLow_joint
      (I := I) (M := M) g g U hδU hδZ) x
  have hBTi : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((RicciDeTurckLowOrder.pathIntegrand
          (I := I) (M := M) g gB T hδT hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hBT.mono hSI).intervalIntegrable
  have h0Ti : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((RicciDeTurckLowOrder.pathIntegrand
          (I := I) (M := M) g g T hδT hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (h0T.mono hSI).intervalIntegrable
  have hBUi : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((RicciDeTurckLowOrder.pathIntegrand
          (I := I) (M := M) g gB U hδU hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hBU.mono hSI).intervalIntegrable
  have h0Ui : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((RicciDeTurckLowOrder.pathIntegrand
          (I := I) (M := M) g g U hδU hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (h0U.mono hSI).intervalIntegrable
  simp only [SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, TensorRSSpace.toModel_sub]
  rw [RicciDeTurckLowOrder.selfLowInt_toModel,
    RicciDeTurckLowOrder.selfLowInt_toModel,
    RicciDeTurckLowOrder.selfLowInt_toModel,
    RicciDeTurckLowOrder.selfLowInt_toModel,
    bg0PairInt_toModel]
  simp only [bg0Fam, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, TensorRSSpace.toModel_sub]
  rw [intervalIntegral.integral_sub (hBTi.sub h0Ti) (hBUi.sub h0Ui),
    intervalIntegral.integral_sub hBTi h0Ti,
    intervalIntegral.integral_sub hBUi h0Ui]

private theorem zeroOrderBackgroundCoefficient_sub
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g gB T hδ_lt hδT hδZ).zeroOrderCoefficient -
        (lowerScaleActionCoefficients (I := I) (M := M) g gB U hδ_lt hδU hδZ).zeroOrderCoefficient =
      ricciDeTurckLowOrderDifference (I := I) (M := M) g T U hδ_lt hδT hδU hδZ +
        bg0PairInt (I := I) (M := M)
          g gB T U hδ_lt hδT hδU hδZ := by
  have hsame :
      RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g T hδ_lt hδT hδZ -
        RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g U hδ_lt hδU hδZ =
      ricciDeTurckLowOrderDifference (I := I) (M := M)
        g T U hδ_lt hδT hδU hδZ := by
    calc
      _ = (lowerScaleActionCoefficients (I := I) (M := M)
              g g T hδ_lt hδT hδZ).zeroOrderCoefficient -
            (lowerScaleActionCoefficients (I := I) (M := M)
              g g U hδ_lt hδU hδZ).zeroOrderCoefficient := by
        rw [RicciDeTurckLowOrder.zeroOrderCoefficient_eq, RicciDeTurckLowOrder.zeroOrderCoefficient_eq]
        module
      _ = ricciDeTurckLowOrderDifference (I := I) (M := M)
          g T U hδ_lt hδT hδU hδZ :=
        lowerScaleActionCoefficients_zeroOrderCoefficient_sub (I := I) (M := M)
          g T U hδ_lt hδT hδU hδZ
  have hbg := bg0_int_eq (I := I) (M := M)
    g gB T U hδ_lt hδT hδU hδZ
  rw [RicciDeTurckLowOrder.zeroOrderCoefficient_eq, RicciDeTurckLowOrder.zeroOrderCoefficient_eq]
  calc
    _ = RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g gB T hδ_lt hδT hδZ -
        RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g gB U hδ_lt hδU hδZ := by
      module
    _ = (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
            g g T hδ_lt hδT hδZ -
          RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
            g g U hδ_lt hδU hδZ) +
        ((RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
              g gB T hδ_lt hδT hδZ -
            RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
              g g T hδ_lt hδT hδZ) -
          (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
              g gB U hδ_lt hδU hδZ -
            RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
              g g U hδ_lt hδU hδZ)) := by
      module
    _ = ricciDeTurckLowOrderDifference (I := I) (M := M)
          g T U hδ_lt hδT hδU hδZ +
        bg0PairInt (I := I) (M := M)
          g gB T U hδ_lt hδT hδU hδZ := by
      rw [hsame, hbg]

theorem bg0_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 1
          (bg0PairInt (I := I) (M := M) g gB T U
            (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδU hδZ) ≤
        (B0 R A * D2 + B1 A * N) ^ 2 := by
  obtain ⟨ρ, B0, B1, hρ, hB0, hB1, hpair⟩ :=
    exists_deTurckLieCoefficient_backgroundDifference_pairing_firstOrder_bound (I := I) (M := M) hDim g gB
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    hTHs hUHs R A D2 N hR hA hD2 hN hU2 hT3 hTU2 hTUn
  let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let Φ : ℝ → SmoothCcTensor g 2 2 := fun s =>
    bg0Fam (I := I) (M := M) g gB T hδT hδZ s -
      bg0Fam (I := I) (M := M) g gB U hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint : linearizedRicciCovariantJetJointSmoothness
      (I := I) (M := M) g 2 Φ (δ := δ) (δ' := δ) :=
    covariantJetJoint_sub (I := I) (M := M) g _ _
      (bg0Fam_joint (I := I) (M := M) g gB T hδT hδZ)
      (bg0Fam_joint (I := I) (M := M) g gB U hδU hδZ)
  let B : ℝ := B0 R A * D2 + B1 A * N
  have hB : 0 ≤ B :=
    add_nonneg (mul_nonneg (hB0 R A) hD2)
      (mul_nonneg (hB1 A) hN)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 1 (Φ s) ≤ B ^ 2 := by
    intro s hs
    set gmT : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
    set gmU : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
    set P : SmoothCcTensor g 0 2 := s • T with hP
    set Q : SmoothCcTensor g 0 2 := s • U with hQ
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have hs2 : s ^ 2 ≤ (1 : ℝ) := by
      nlinarith [hs.1, hs.2]
    have hsabs : ‖s‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g P x u v =
          ccTensorBilin (I := I) g P x v u := by
      intro x u v
      simp only [hP, ccTensorBilin_apply, ccTensorModel_smul,
        smul_apply, smul_eq_mul]
      apply congrArg (fun z : ℝ => s * z)
      simpa only [ccTensorBilin_apply] using hT x u v
    have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g Q x u v =
          ccTensorBilin (I := I) g Q x v u := by
      intro x u v
      simp only [hQ, ccTensorBilin_apply, ccTensorModel_smul,
        smul_apply, smul_eq_mul]
      apply congrArg (fun z : ℝ => s * z)
      simpa only [ccTensorBilin_apply] using hU x u v
    have hPtie : ∀ (x : M) (u v : TangentSpace I x),
        gmT.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
      intro x u v
      simpa only [hgmT, hP, convexPerturbation, smul_zero, zero_add] using
        metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
    have hQtie : ∀ (x : M) (u v : TangentSpace I x),
        gmU.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
      intro x u v
      simpa only [hgmU, hQ, convexPerturbation, smul_zero, zero_add] using
        metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
    have hδP : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g P) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [hP, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hδQ : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g Q) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [hQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ := by
      rw [hP, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hTHs)
    have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ := by
      rw [hQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hUHs)
    have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
      rw [hQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
    have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
      rw [hP, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
    have hPQ : P - Q = s • (T - U) := by
      rw [hP, hQ, smul_sub]
    have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D2 ^ 2 := by
      rw [hPQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (T - U)) hs2).trans hTU2
    have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
      rw [hPQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hTUn)
    have hp := hpair gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ hPn hQn
      R A D2 hR hA hD2 hQ2 hP3 hPQ2
    have hΦ : Φ s =
        (deTurckLieCoeffField (I := I) (M := M) g gmT gB +
            lieCorrectionZeroField (I := I) (M := M) g gmT gB -
          (deTurckLieCoeffField (I := I) (M := M) g gmT g +
            lieCorrectionZeroField (I := I) (M := M) g gmT g)) -
        (deTurckLieCoeffField (I := I) (M := M) g gmU gB +
            lieCorrectionZeroField (I := I) (M := M) g gmU gB -
          (deTurckLieCoeffField (I := I) (M := M) g gmU g +
            lieCorrectionZeroField (I := I) (M := M) g gmU g)) := by
      dsimp only [Φ]
      rw [bg0Fam_eq (I := I) (M := M) g gB T hδT hδZ s,
        bg0Fam_eq (I := I) (M := M) g gB U hδU hδZ s,
        ← hgmT, ← hgmU]
    rw [hΦ]
    have hactual0 : 0 ≤ B0 R A * D2 +
        B1 A * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ :=
      add_nonneg (mul_nonneg (hB0 R A) hD2)
        (mul_nonneg (hB1 A) (norm_nonneg _))
    have hlin : B0 R A * D2 +
        B1 A * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ B := by
      dsimp only [B]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hPQn (hB1 A))
    exact hp.trans (pow_le_pow_left₀ hactual0 hlin 2)
  have hpath := path_jetL2_le (I := I) (M := M)
    g 2 2 1 Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := B)
    (by
      intro s hs
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hpoint s hs)
  simpa only [covariantJetNormSq, bg0PairInt, Φ, S, B, Nat.reduceAdd] using hpath

theorem bg0_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (bg0PairInt (I := I) (M := M) g gB T U
            (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδU hδZ) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N) ^ 2 := by
  obtain ⟨ρ, B0, B1, hρ, hB0, hB1, hpair⟩ :=
    exists_deTurckLieCoefficient_backgroundDifference_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g gB
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    hTHs hUHs R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let Φ : ℝ → SmoothCcTensor g 2 2 := fun s =>
    bg0Fam (I := I) (M := M) g gB T hδT hδZ s -
      bg0Fam (I := I) (M := M) g gB U hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint : linearizedRicciCovariantJetJointSmoothness
      (I := I) (M := M) g 2 Φ (δ := δ) (δ' := δ) :=
    covariantJetJoint_sub (I := I) (M := M) g _ _
      (bg0Fam_joint (I := I) (M := M) g gB T hδT hδZ)
      (bg0Fam_joint (I := I) (M := M) g gB U hδU hδZ)
  let B : ℝ :=
    B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
      B1 R * N + B1 R * A * N
  have hB0R : 0 ≤ B0 R := hB0 R hR
  have hB1R : 0 ≤ B1 R := hB1 R hR
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hB0R hD3) (mul_nonneg hB1R hD2))
          (mul_nonneg (mul_nonneg hB1R hA) hD2))
        (mul_nonneg hB1R hN))
      (mul_nonneg (mul_nonneg hB1R hA) hN)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 2 (Φ s) ≤ B ^ 2 := by
    intro s hs
    set gmT : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
    set gmU : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
    set P : SmoothCcTensor g 0 2 := s • T with hP
    set Q : SmoothCcTensor g 0 2 := s • U with hQ
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have hs2 : s ^ 2 ≤ (1 : ℝ) := by
      nlinarith [hs.1, hs.2]
    have hsabs : ‖s‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g P x u v =
          ccTensorBilin (I := I) g P x v u := by
      intro x u v
      simp only [hP, ccTensorBilin_apply, ccTensorModel_smul,
        smul_apply, smul_eq_mul]
      apply congrArg (fun z : ℝ => s * z)
      simpa only [ccTensorBilin_apply] using hT x u v
    have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g Q x u v =
          ccTensorBilin (I := I) g Q x v u := by
      intro x u v
      simp only [hQ, ccTensorBilin_apply, ccTensorModel_smul,
        smul_apply, smul_eq_mul]
      apply congrArg (fun z : ℝ => s * z)
      simpa only [ccTensorBilin_apply] using hU x u v
    have hPtie : ∀ (x : M) (u v : TangentSpace I x),
        gmT.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
      intro x u v
      simpa only [hgmT, hP, convexPerturbation, smul_zero, zero_add] using
        metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
    have hQtie : ∀ (x : M) (u v : TangentSpace I x),
        gmU.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
      intro x u v
      simpa only [hgmU, hQ, convexPerturbation, smul_zero, zero_add] using
        metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
    have hδP : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g P) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [hP, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hδQ : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g Q) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [hQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ := by
      rw [hP, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hTHs)
    have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ := by
      rw [hQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hUHs)
    have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
      rw [hP, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
    have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
      rw [hQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
    have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
      rw [hP, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
    have hQ3 : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 := by
      rw [hQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g U) hs2).trans hU3
    have hPQ : P - Q = s • (T - U) := by
      rw [hP, hQ, smul_sub]
    have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D2 ^ 2 := by
      rw [hPQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (T - U)) hs2).trans hTU2
    have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
      rw [hPQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
    have hPQn : ‖ccTensorToHs (I := I) (M := M)
        g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
      rw [hPQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hTUn)
    have hp := hpair gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδQ hPn hQn
      R A D2 D3 hR hA hD2 hD3 hP2 hQ2 hP3 hQ3 hPQ2 hPQ3
    dsimp only at hp
    have hΦ : Φ s =
        (deTurckLieCoeffField (I := I) (M := M) g gmT gB +
            lieCorrectionZeroField (I := I) (M := M) g gmT gB -
          (deTurckLieCoeffField (I := I) (M := M) g gmT g +
            lieCorrectionZeroField (I := I) (M := M) g gmT g)) -
        (deTurckLieCoeffField (I := I) (M := M) g gmU gB +
            lieCorrectionZeroField (I := I) (M := M) g gmU gB -
          (deTurckLieCoeffField (I := I) (M := M) g gmU g +
            lieCorrectionZeroField (I := I) (M := M) g gmU g)) := by
      dsimp only [Φ]
      rw [bg0Fam_eq (I := I) (M := M) g gB T hδT hδZ s,
        bg0Fam_eq (I := I) (M := M) g gB U hδU hδZ s,
        ← hgmT, ← hgmU]
    rw [hΦ]
    have hactual0 : 0 ≤
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (P - Q)‖ +
          B1 R * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (P - Q)‖ := by
      exact add_nonneg
        (add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg hB0R hD3) (mul_nonneg hB1R hD2))
            (mul_nonneg (mul_nonneg hB1R hA) hD2))
          (mul_nonneg hB1R (norm_nonneg _)))
        (mul_nonneg (mul_nonneg hB1R hA) (norm_nonneg _))
    have hlin :
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
            B1 R * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ +
            B1 R * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ ≤ B := by
      dsimp only [B]
      exact add_le_add
        (add_le_add
          (add_le_add (add_le_add le_rfl le_rfl) le_rfl)
          (mul_le_mul_of_nonneg_left hPQn hB1R))
        (mul_le_mul_of_nonneg_left hPQn (mul_nonneg hB1R hA))
    exact hp.trans (pow_le_pow_left₀ hactual0 hlin 2)
  have hpath := path_jetL2_le (I := I) (M := M)
    g 2 2 2 Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := B)
    (by
      intro s hs
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hpoint s hs)
  simpa only [covariantJetNormSq, bg0PairInt, Φ, S, B, Nat.reduceAdd] using hpath

theorem zeroOrderBackgroundCoefficient_pairing_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ Bs : ℝ → ℝ,
      ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ Bs R) ∧
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 1
          ((lowerScaleActionCoefficients (I := I) (M := M) g gB T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ).zeroOrderCoefficient -
            (lowerScaleActionCoefficients (I := I) (M := M) g gB U
              (lt_of_le_of_lt hδ_le (by norm_num)) hδU hδZ).zeroOrderCoefficient) ≤
        2 * (Bs R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) +
          (B0 R A * D2 + B1 A * N) ^ 2) := by
  obtain ⟨ρc, Bs, hρc, hBs, hc⟩ :=
    zeroOrderCoefficientDifference_tame (I := I) (M := M) hDim g
  obtain ⟨ρb, B0, B1, hρb, hB0, hB1, hb⟩ :=
    bg0_pair_h1 (I := I) (M := M) hDim g gB
  refine ⟨min ρc ρb, Bs, B0, B1, lt_min hρc hρb,
    hBs, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn
  have hc0 := hc T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hb0 := hb T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    R A D2 N hR hA hD2 hN hU2 hT3 hTU2 hTUn
  rw [zeroOrderBackgroundCoefficient_sub (I := I) (M := M) g gB T U
    (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδU hδZ]
  exact (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hc0 hb0) (by norm_num))

theorem zeroOrderBackgroundCoefficient_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ Bs B0 B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ Bs R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          ((lowerScaleActionCoefficients (I := I) (M := M) g gB T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ).zeroOrderCoefficient -
            (lowerScaleActionCoefficients (I := I) (M := M) g gB U
              (lt_of_le_of_lt hδ_le (by norm_num)) hδU hδZ).zeroOrderCoefficient) ≤
        2 * ((Bs R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 +
          (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
            B1 R * N + B1 R * A * N) ^ 2) := by
  obtain ⟨ρc, Bs, hρc, hBs, hc⟩ :=
    exists_ricciDeTurckLowOrderDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, B0, B1, hρb, hB0, hB1, hb⟩ :=
    bg0_pair_h2 (I := I) (M := M) hDim g gB
  refine ⟨min ρc ρb, Bs, B0, B1, lt_min hρc hρb,
    hBs, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3
    hTn hUn hTUn
  have hc0 := hc T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hb0 := hb T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  rw [zeroOrderBackgroundCoefficient_sub (I := I) (M := M) g gB T U
    (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδU hδZ]
  exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hc0 hb0) (by norm_num))

private noncomputable def firstOrderBackgroundCoefficientDifference
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 3 2
    (fun s =>
      ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB U 0 hδU hδZ s)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (covariantJetJoint_sub (I := I) (M := M) g _ _
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gB T 0 hδT hδZ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gB U 0 hδU hδZ))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem firstOrderBackgroundCoefficientDifference_toModel
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (x : M) :
    TensorRSSpace.toModel
        ((firstOrderBackgroundCoefficientDifference (I := I) (M := M)
          g gB T U hδ_lt hδT hδU hδZ).toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
            g gB T 0 hδT hδZ s -
          ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
            g gB U 0 hδU hδZ s).toSection x) := by
  unfold firstOrderBackgroundCoefficientDifference
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g 3 2 _ _ _ _ _ x

private theorem firstOrderBackgroundCoefficient_sub
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g gB T hδ_lt hδT hδZ).firstOrderCoefficient -
        (lowerScaleActionCoefficients (I := I) (M := M) g gB U hδ_lt hδU hδZ).firstOrderCoefficient =
      firstOrderBackgroundCoefficientDifference (I := I) (M := M) g gB T U hδ_lt hδT hδU hδZ := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain (δ := δ) (δ' := δ) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hTcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 3 2
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB
        T 0 hδT hδZ s)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gB T 0 hδT hδZ) x
  have hUcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 3 2
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB
        U 0 hδU hδZ s)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gB U 0 hδU hδZ) x
  have hTint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB
          T 0 hδT hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hTcont.mono hSI).intervalIntegrable
  have hUint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB
          U 0 hδU hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hUcont.mono hSI).intervalIntegrable
  simp only [lowerScaleActionCoefficients, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, TensorRSSpace.toModel_sub]
  rw [ricciDeTurckRemainderFirstOrderPathIntegral_toModel,
    ricciDeTurckRemainderFirstOrderPathIntegral_toModel,
    firstOrderBackgroundCoefficientDifference_toModel]
  simp only [SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, TensorRSSpace.toModel_sub]
  rw [intervalIntegral.integral_sub hTint hUint]

theorem ricciDeTurckRemainderFirstOrderCoefficient_background_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let D2 := ‖ccTensorToHs (I := I) (M := M)
        g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          ((-2 : ℝ) •
              (linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gT -
                linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gU) +
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
              deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB)) ≤
        (B0 * D3 + B1 * D2 + B1 * A * D2) ^ 2 := by
  obtain ⟨ρr, R0, R1, hρr, hR0, hR1, hricci⟩ :=
    exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρl, L0, L1, hρl, hL0, hL1, hlie⟩ :=
    exists_deTurckLieFirstOrderCoefficient_backgroundDifference_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let ρ : ℝ := min ρr ρl
  let B0 : ℝ := 4 * R0 + 2 * L0
  let B1 : ℝ := 4 * R1 + 2 * L1
  have hρ : 0 < ρ := lt_min hρr hρl
  have hB0 : 0 ≤ B0 :=
    add_nonneg (mul_nonneg (by norm_num) hR0)
      (mul_nonneg (by norm_num) hL0)
  have hB1 : 0 ≤ B1 :=
    add_nonneg (mul_nonneg (by norm_num) hR1)
      (mul_nonneg (by norm_num) hL1)
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ hTHs hUHs
    A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let XR : ℝ := R0 * D3 + R1 * N + R1 * A * N
  let XL : ℝ := L0 * D3 + L1 * N + L1 * A * N
  let VR : SmoothCcTensor g 3 2 :=
    linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gT -
      linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gU
  let VL : SmoothCcTensor g 3 2 :=
    deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
      deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB
  have hN : 0 ≤ N := norm_nonneg _
  have hXR : 0 ≤ XR :=
    add_nonneg
      (add_nonneg (mul_nonneg hR0 hD3) (mul_nonneg hR1 hN))
      (mul_nonneg (mul_nonneg hR1 hA) hN)
  have hXL : 0 ≤ XL :=
    add_nonneg
      (add_nonneg (mul_nonneg hL0 hD3) (mul_nonneg hL1 hN))
      (mul_nonneg (mul_nonneg hL1 hA) hN)
  have hVR : covariantJetNormSq (I := I) (M := M) g 2 VR ≤ XR ^ 2 := by
    simpa only [VR, XR, N] using
      hricci gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU hδZ
        (hTHs.trans (min_le_left _ _))
        (hUHs.trans (min_le_left _ _))
        A D3 hA hD3 hT3 hTU3
  have hVL : covariantJetNormSq (I := I) (M := M) g 2 VL ≤ XL ^ 2 := by
    simpa only [VL, XL, N] using
      hlie gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU
        (hTHs.trans (min_le_right _ _))
        (hUHs.trans (min_le_right _ _))
        A D3 hA hD3 hT3 hTU3
  have hRicS :
      covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR) ≤
        (2 * XR) ^ 2 := by
    rw [covariantJetNormSq_smul]
    nlinarith
  change covariantJetNormSq (I := I) (M := M) g 2
      ((-2 : ℝ) • VR + VL) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR + VL) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR) +
          covariantJetNormSq (I := I) (M := M) g 2 VL) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-2 : ℝ) • VR) VL
    _ ≤ 2 * ((2 * XR) ^ 2 + XL ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hRicS hVL) (by norm_num)
    _ ≤ (2 * (2 * XR + XL)) ^ 2 := by
      nlinarith [sq_nonneg XR, sq_nonneg XL, mul_nonneg hXR hXL]
    _ = (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
      simp only [B0, B1, XR, XL]
      ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem rhs1_bg_sub
    (g gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB U 0 hδU hδZ s =
      (-2 : ℝ) •
          (linearizedRicciConnectionDifferenceOrder1Coeff
              (I := I) g T 0 hδT hδZ s -
            linearizedRicciConnectionDifferenceOrder1Coeff
              (I := I) g U 0 hδU hδZ s) +
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) gB -
          deTurckLieFirstOrderCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) gB) := by
  simp only [ricciDeTurckRemainderFirstOrderCoefficient, smul_sub]
  abel

theorem firstOrderBackgroundCoefficient_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          ((lowerScaleActionCoefficients (I := I) (M := M) g gB T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ).firstOrderCoefficient -
            (lowerScaleActionCoefficients (I := I) (M := M) g gB U
              (lt_of_le_of_lt hδ_le (by norm_num)) hδU hδZ).firstOrderCoefficient) ≤
        (B0 * D3 +
          B1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ +
          B1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ, B0, B1, hρ, hB0, hB1, hkernel⟩ :=
    ricciDeTurckRemainderFirstOrderCoefficient_background_pairing_h2_bound (I := I) (M := M) hDim g gB
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    hTHs hUHs A D3 hA hD3 hT3 hTU3
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  rw [firstOrderBackgroundCoefficient_sub (I := I) (M := M) g gB T U hδ_lt hδT hδU hδZ]
  let Φ : ℝ → SmoothCcTensor g 3 2 := fun s =>
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB T 0 hδT hδZ s -
      ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gB U 0 hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let B : ℝ := B0 * D3 + B1 * N + B1 * A * N
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B :=
    add_nonneg
      (add_nonneg (mul_nonneg hB0 hD3) (mul_nonneg hB1 hN))
      (mul_nonneg (mul_nonneg hB1 hA) hN)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint :
      linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 3 Φ
        (δ := δ) (δ' := δ) := by
    dsimp only [Φ]
    exact covariantJetJoint_sub (I := I) (M := M) g _ _
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gB T 0 hδT hδZ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gB U 0 hδU hδZ)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 2 (Φ s) ≤ B ^ 2 := by
    intro s hs
    set gmT : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
    set gmU : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
    set P : SmoothCcTensor g 0 2 := s • T with hP
    set Q : SmoothCcTensor g 0 2 := s • U with hQ
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have hsabs : ‖s‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    have hs2 : s ^ 2 ≤ (1 : ℝ) := by
      nlinarith [hs.1, hs.2]
    have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g P x u v =
          ccTensorBilin (I := I) g P x v u := by
      intro x u v
      simp only [hP, ccTensorBilin_apply, ccTensorModel_smul,
        smul_apply, smul_eq_mul]
      apply congrArg (fun z : ℝ => s * z)
      simpa only [ccTensorBilin_apply] using hT x u v
    have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g Q x u v =
          ccTensorBilin (I := I) g Q x v u := by
      intro x u v
      simp only [hQ, ccTensorBilin_apply, ccTensorModel_smul,
        smul_apply, smul_eq_mul]
      apply congrArg (fun z : ℝ => s * z)
      simpa only [ccTensorBilin_apply] using hU x u v
    have hPtie : ∀ (x : M) (u v : TangentSpace I x),
        gmT.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
      intro x u v
      simpa only [hgmT, hP, convexPerturbation, smul_zero, zero_add] using
        metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
    have hQtie : ∀ (x : M) (u v : TangentSpace I x),
        gmU.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
      intro x u v
      simpa only [hgmU, hQ, convexPerturbation, smul_zero, zero_add] using
        metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
    have hδP : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g P) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [hP, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hδQ : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g Q) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [hQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hPnorm :
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ := by
      rw [hP, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hTHs)
    have hQnorm :
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ := by
      rw [hQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using hUHs)
    have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
      rw [hP, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
    have hPQ : P - Q = s • (T - U) := by
      rw [hP, hQ, smul_sub]
    have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
      rw [hPQ, covariantJetNormSq_smul]
      exact (mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
    have hPQn :
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
      rw [hPQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs hN).trans (by simp)
    have hraw := hkernel gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδQ hδZ hPnorm hQnorm
      A D3 hA hD3 hP3 hPQ3
    have hbase0 :
        0 ≤ B0 * D3 +
          B1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (P - Q)‖ +
          B1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (P - Q)‖ :=
      add_nonneg
        (add_nonneg (mul_nonneg hB0 hD3)
          (mul_nonneg hB1 (norm_nonneg _)))
        (mul_nonneg (mul_nonneg hB1 hA) (norm_nonneg _))
    have hbase :
        B0 * D3 +
            B1 * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ +
            B1 * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ ≤ B := by
      dsimp only [B]
      have h1 := mul_le_mul_of_nonneg_left hPQn hB1
      have h2 := mul_le_mul_of_nonneg_left hPQn (mul_nonneg hB1 hA)
      dsimp only [N] at h1 h2 ⊢
      linarith
    have hΦeq :
        Φ s =
          (-2 : ℝ) •
              (linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gmT -
                linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gmU) +
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g gmT gB -
              deTurckLieFirstOrderCoeff (I := I) (M := M) g gmU gB) := by
      dsimp only [Φ, gmT, gmU]
      rw [rhs1_bg_sub (I := I) (M := M) g gB T U hδT hδU hδZ s]
      rfl
    rw [hΦeq]
    exact hraw.trans (pow_le_pow_left₀ hbase0 hbase 2)
  have hpath := path_jetL2_le (I := I) (M := M)
    g 3 2 2 Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := B) hpoint
  simpa only [covariantJetNormSq, firstOrderBackgroundCoefficientDifference, Φ, S, N, B, Nat.reduceAdd,
    hδ_lt] using hpath

theorem firstOrderActionSecondToFirstOrder_background_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ Bs : ℝ → ℝ,
      ∃ Z0 : ℝ → ℝ → ℝ, ∃ Z1 : ℝ → ℝ,
      ∃ O0 O1 Ca : ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ Bs R) ∧
      (∀ R A : ℝ, 0 ≤ Z0 R A) ∧
      (∀ A : ℝ, 0 ≤ Z1 A) ∧
      0 ≤ O0 ∧ 0 ≤ O1 ∧ 0 ≤ Ca ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      let AT := lowerScaleActionCoefficients (I := I) (M := M) g gB T
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
      let AU := lowerScaleActionCoefficients (I := I) (M := M) g gB U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
      ‖AT.firstOrderActionSecondToFirstOrder (I := I) (M := M) - AU.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
        Ca *
          (Real.sqrt
              (2 *
                (Bs R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) +
                  (Z0 R A * D2 + Z1 A * N) ^ 2)) +
            (O0 * D3 + O1 * N + O1 * A * N)) := by
  obtain ⟨ρ0, Bs, Z0, Z1, hρ0, hBs, hZ0, hZ1, hc0⟩ :=
    zeroOrderBackgroundCoefficient_pairing_h1_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρ1, O0, O1, hρ1, hO0, hO1, hc1⟩ :=
    firstOrderBackgroundCoefficient_pairing_h2_bound (I := I) (M := M) hDim g gB
  obtain ⟨Ca, hCa, hop⟩ := exists_firstOrderActionSecondToFirstOrder_difference_bound (I := I) (M := M) hDim g
  refine ⟨min ρ0 ρ1, Bs, Z0, Z1, O0, O1, Ca,
    lt_min hρ0 hρ1, hBs, hZ0, hZ1, hO0, hO1, hCa, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
    hTU2 hTU3 hTn hUn hTUn
  dsimp only
  let AT := lowerScaleActionCoefficients (I := I) (M := M) g gB T
    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
  let AU := lowerScaleActionCoefficients (I := I) (M := M) g gB U
    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
  have hM0 := hc0 T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hM1 := hc1 T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    A D3 hA hD3 hT3 hTU3
  let E0 : ℝ :=
    2 *
      (Bs R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) +
        (Z0 R A * D2 + Z1 A * N) ^ 2)
  let R0 : ℝ := Real.sqrt E0
  let R1 : ℝ := O0 * D3 + O1 * N + O1 * A * N
  have hmain : 0 ≤
      Bs R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) :=
    mul_nonneg (hBs R hR)
      (mul_nonneg (by positivity)
        (add_nonneg (sq_nonneg D2) (sq_nonneg N)))
  have hE0 : 0 ≤ E0 := by
    dsimp only [E0]
    exact mul_nonneg (by norm_num)
      (add_nonneg hmain (sq_nonneg _))
  have hR0 : 0 ≤ R0 := Real.sqrt_nonneg _
  have hR1 : 0 ≤ R1 := by
    dsimp only [R1]
    exact add_nonneg
      (add_nonneg (mul_nonneg hO0 hD3) (mul_nonneg hO1 hN))
      (mul_nonneg (mul_nonneg hO1 hA) hN)
  have hj0 :
      covariantJetNormSq (I := I) (M := M) g 1 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) ≤ R0 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 1 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) ≤ E0 := by
        simpa only [AT, AU, E0] using hM0
      _ = R0 ^ 2 := by
        change E0 = Real.sqrt E0 ^ 2
        exact (Real.sq_sqrt hE0).symm
  have hactual0 : 0 ≤
      O0 * D3 +
        O1 * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ +
        O1 * A * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ :=
    add_nonneg
      (add_nonneg (mul_nonneg hO0 hD3)
        (mul_nonneg hO1 (norm_nonneg _)))
      (mul_nonneg (mul_nonneg hO1 hA) (norm_nonneg _))
  have hactual_le :
      O0 * D3 +
          O1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ +
          O1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ ≤ R1 := by
    dsimp only [R1]
    have h1 := mul_le_mul_of_nonneg_left hTUn hO1
    have h2 := mul_le_mul_of_nonneg_left hTUn (mul_nonneg hO1 hA)
    linarith
  have hj1 :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤ R1 ^ 2 := by
    have hm :
        covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤
          (O0 * D3 +
              O1 * ‖ccTensorToHs (I := I) (M := M)
                g 2 (2 : ℝ) (T - U)‖ +
              O1 * A * ‖ccTensorToHs (I := I) (M := M)
                g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
      simpa only [AT, AU] using hM1
    exact hm.trans (pow_le_pow_left₀ hactual0 hactual_le 2)
  have hpair := hop AT AU R0 R1 hR0 hR1 hj0 hj1
  simpa only [AT, AU, R0, E0, R1] using hpair

theorem firstOrderActionThirdToSecondOrder_self_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, ∃ O0 O1 Ca : ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      0 ≤ O0 ∧ 0 ≤ O1 ∧ 0 ≤ Ca ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      let AT := lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
      let AU := lowerScaleActionCoefficients (I := I) (M := M) g g U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
      ‖AT.firstOrderActionThirdToSecondOrder (I := I) (M := M) - AU.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        Ca * Real.sqrt
          ((B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 +
            (O0 * D3 + O1 * N + O1 * A * N) ^ 2) := by
  obtain ⟨ρ0, B, hρ0, hB, hc0⟩ :=
    exists_ricciDeTurckLowOrderDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨ρ1, O0, O1, hρ1, hO0, hO1, hc1⟩ :=
    firstOrderBackgroundCoefficient_pairing_h2_bound (I := I) (M := M) hDim g g
  obtain ⟨Ca, hCa, hop⟩ := exists_firstOrderAction_spectralSobolev_difference_bounds (I := I) (M := M) hDim g
  refine ⟨min ρ0 ρ1, B, O0, O1, Ca,
    lt_min hρ0 hρ1, hB, hO0, hO1, hCa, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
    hTU2 hTU3 hTn hUn hTUn
  dsimp only
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  let AT := lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδT hδZ
  let AU := lowerScaleActionCoefficients (I := I) (M := M) g g U hδ_lt hδU hδZ
  have hM0 := hc0 T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hM1 := hc1 T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    A D3 hA hD3 hT3 hTU3
  let R0 : ℝ := B R * (1 + A ^ 2) * (D3 + D2 + N)
  let R1 : ℝ := O0 * D3 + O1 * N + O1 * A * N
  let Q : ℝ := R0 ^ 2 + R1 ^ 2
  let Rt : ℝ := Real.sqrt Q
  have hR0 : 0 ≤ R0 := by
    dsimp only [R0]
    exact mul_nonneg
      (mul_nonneg (hB R hR) (add_nonneg (by norm_num) (sq_nonneg A)))
      (by linarith)
  have hR1 : 0 ≤ R1 := by
    dsimp only [R1]
    exact add_nonneg
      (add_nonneg (mul_nonneg hO0 hD3) (mul_nonneg hO1 hN))
      (mul_nonneg (mul_nonneg hO1 hA) hN)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact add_nonneg (sq_nonneg R0) (sq_nonneg R1)
  have hRt : 0 ≤ Rt := Real.sqrt_nonneg _
  have hC0eq :
      AT.zeroOrderCoefficient - AU.zeroOrderCoefficient =
        ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
          hδ_lt hδT hδU hδZ := by
    simpa only [AT, AU] using
      lowerScaleActionCoefficients_zeroOrderCoefficient_sub (I := I) (M := M) g T U hδ_lt hδT hδU hδZ
  have hj0 :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) ≤ R0 ^ 2 := by
    rw [hC0eq]
    simpa only [R0] using hM0
  have hactual0 : 0 ≤
      O0 * D3 +
        O1 * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ +
        O1 * A * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ :=
    add_nonneg
      (add_nonneg (mul_nonneg hO0 hD3)
        (mul_nonneg hO1 (norm_nonneg _)))
      (mul_nonneg (mul_nonneg hO1 hA) (norm_nonneg _))
  have hactual_le :
      O0 * D3 +
          O1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ +
          O1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ ≤ R1 := by
    dsimp only [R1]
    have h1 := mul_le_mul_of_nonneg_left hTUn hO1
    have h2 := mul_le_mul_of_nonneg_left hTUn (mul_nonneg hO1 hA)
    linarith
  have hj1 :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤ R1 ^ 2 := by
    have hm :
        covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤
          (O0 * D3 +
              O1 * ‖ccTensorToHs (I := I) (M := M)
                g 2 (2 : ℝ) (T - U)‖ +
              O1 * A * ‖ccTensorToHs (I := I) (M := M)
                g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
      simpa only [AT, AU] using hM1
    exact hm.trans (pow_le_pow_left₀ hactual0 hactual_le 2)
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) +
          covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤
        Rt ^ 2 := by
    calc
      _ ≤ R0 ^ 2 + R1 ^ 2 := add_le_add hj0 hj1
      _ = Rt ^ 2 := by
        change Q = Real.sqrt Q ^ 2
        exact (Real.sq_sqrt hQ).symm
  have hpair := (hop AT AU Rt hRt hcoeff).1
  simpa only [AT, AU, Rt, Q, R0, R1] using hpair

theorem firstOrderActionThirdToSecondOrder_background_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ Bs B0 B1 : ℝ → ℝ, ∃ O0 O1 Ca : ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ Bs R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      0 ≤ O0 ∧ 0 ≤ O1 ∧ 0 ≤ Ca ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      let AT := lowerScaleActionCoefficients (I := I) (M := M) g gB T
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
      let AU := lowerScaleActionCoefficients (I := I) (M := M) g gB U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
      ‖AT.firstOrderActionThirdToSecondOrder (I := I) (M := M) - AU.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        Ca * Real.sqrt
          (2 * ((Bs R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 +
              (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
                B1 R * N + B1 R * A * N) ^ 2) +
            (O0 * D3 + O1 * N + O1 * A * N) ^ 2) := by
  obtain ⟨ρ0, Bs, B0, B1, hρ0, hBs, hB0, hB1, hc0⟩ :=
    zeroOrderBackgroundCoefficient_pairing_h2_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρ1, O0, O1, hρ1, hO0, hO1, hc1⟩ :=
    firstOrderBackgroundCoefficient_pairing_h2_bound (I := I) (M := M) hDim g gB
  obtain ⟨Ca, hCa, hop⟩ := exists_firstOrderAction_spectralSobolev_difference_bounds (I := I) (M := M) hDim g
  refine ⟨min ρ0 ρ1, Bs, B0, B1, O0, O1, Ca,
    lt_min hρ0 hρ1, hBs, hB0, hB1, hO0, hO1, hCa, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
    hTU2 hTU3 hTn hUn hTUn
  dsimp only
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  let AT := lowerScaleActionCoefficients (I := I) (M := M) g gB T hδ_lt hδT hδZ
  let AU := lowerScaleActionCoefficients (I := I) (M := M) g gB U hδ_lt hδU hδZ
  have hM0 := hc0 T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hM1 := hc1 T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    A D3 hA hD3 hT3 hTU3
  let E0 : ℝ :=
    2 * ((Bs R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 +
      (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
        B1 R * N + B1 R * A * N) ^ 2)
  let R1 : ℝ := O0 * D3 + O1 * N + O1 * A * N
  let Q : ℝ := E0 + R1 ^ 2
  let Rt : ℝ := Real.sqrt Q
  have hE0 : 0 ≤ E0 := by
    dsimp only [E0]
    exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hR1 : 0 ≤ R1 := by
    dsimp only [R1]
    exact add_nonneg
      (add_nonneg (mul_nonneg hO0 hD3) (mul_nonneg hO1 hN))
      (mul_nonneg (mul_nonneg hO1 hA) hN)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact add_nonneg hE0 (sq_nonneg R1)
  have hRt : 0 ≤ Rt := Real.sqrt_nonneg _
  have hj0 :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) ≤ E0 := by
    simpa only [AT, AU, E0] using hM0
  have hactual0 : 0 ≤
      O0 * D3 +
        O1 * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ +
        O1 * A * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ :=
    add_nonneg
      (add_nonneg (mul_nonneg hO0 hD3)
        (mul_nonneg hO1 (norm_nonneg _)))
      (mul_nonneg (mul_nonneg hO1 hA) (norm_nonneg _))
  have hactual_le :
      O0 * D3 +
          O1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ +
          O1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ ≤ R1 := by
    dsimp only [R1]
    have h1 := mul_le_mul_of_nonneg_left hTUn hO1
    have h2 := mul_le_mul_of_nonneg_left hTUn (mul_nonneg hO1 hA)
    linarith
  have hj1 :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤ R1 ^ 2 := by
    have hm :
        covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤
          (O0 * D3 +
              O1 * ‖ccTensorToHs (I := I) (M := M)
                g 2 (2 : ℝ) (T - U)‖ +
              O1 * A * ‖ccTensorToHs (I := I) (M := M)
                g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
      simpa only [AT, AU] using hM1
    exact hm.trans (pow_le_pow_left₀ hactual0 hactual_le 2)
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) +
          covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤
        Rt ^ 2 := by
    calc
      _ ≤ E0 + R1 ^ 2 := add_le_add hj0 hj1
      _ = Rt ^ 2 := by
        change Q = Real.sqrt Q ^ 2
        exact (Real.sq_sqrt hQ).symm
  have hpair := (hop AT AU Rt hRt hcoeff).1
  simpa only [AT, AU, Rt, Q, E0, R1] using hpair

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Background/FirstOrder/Pairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderCommutator.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem jetNN
    (g : SmoothRiemannianMetric I M) {r s m : ℕ}
    (S : SmoothCcTensor g r s) :
    0 ≤ covariantJetNormSq (I := I) (M := M) g m S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem firstOrderAction_jet_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g) :
    ∃ Q : ℝ, 0 ≤ Q ∧
      (∀ W : SmoothCcTensor g 0 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (A.firstOrderAction (I := I) (M := M) W) ≤
          Q * covariantJetNormSq (I := I) (M := M) g 3 W) ∧
      (∀ W : SmoothCcTensor g 0 2,
        covariantJetNormSq (I := I) (M := M) g 1
            (A.firstOrderAction (I := I) (M := M) W) ≤
          Q * covariantJetNormSq (I := I) (M := M) g 2 W) := by
  obtain ⟨Ch, hCh, hhigh⟩ :=
    exists_lowerScaleFirstOrderAction_thirdToSecondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Cl, hCl, hlow⟩ :=
    exists_lowerScaleFirstOrderAction_secondToFirstOrder_bound (I := I) (M := M) hDim g
  let J : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
      covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient
  let B : ℝ := Real.sqrt J
  let C : ℝ := Ch + Cl
  let Q : ℝ := (C * B) ^ 2
  have hJ : 0 ≤ J := by
    exact add_nonneg
      (jetNN (I := I) (M := M) g A.zeroOrderCoefficient)
      (jetNN (I := I) (M := M) g A.firstOrderCoefficient)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = J := by
    simpa only [B] using Real.sq_sqrt hJ
  have hC : 0 ≤ C := add_nonneg hCh hCl
  have hQ : 0 ≤ Q := sq_nonneg _
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
          covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ B ^ 2 := by
    rw [hBsq]
  have hHi : ∀ W : SmoothCcTensor g 0 2,
      covariantJetNormSq (I := I) (M := M) g 2
          (A.firstOrderAction (I := I) (M := M) W) ≤
        Q * covariantJetNormSq (I := I) (M := M) g 3 W := by
    intro W
    let D : ℝ :=
      Real.sqrt (covariantJetNormSq (I := I) (M := M) g 3 W)
    have hW : 0 ≤ covariantJetNormSq (I := I) (M := M) g 3 W :=
      jetNN (I := I) (M := M) g W
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hDsq :
        D ^ 2 = covariantJetNormSq (I := I) (M := M) g 3 W := by
      simpa only [D] using Real.sq_sqrt hW
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (A.firstOrderAction (I := I) (M := M) W) ≤
        (Ch * B * D) ^ 2 :=
          hhigh A W B D hB hD hcoeff (by rw [hDsq])
      _ ≤ (C * B * D) ^ 2 := by
        exact pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCh hB) hD)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right hCl) hB) hD) 2
      _ = Q * covariantJetNormSq (I := I) (M := M) g 3 W := by
        rw [show (C * B * D) ^ 2 = (C * B) ^ 2 * D ^ 2 by ring,
          hDsq]
  have hLo : ∀ W : SmoothCcTensor g 0 2,
      covariantJetNormSq (I := I) (M := M) g 1
          (A.firstOrderAction (I := I) (M := M) W) ≤
        Q * covariantJetNormSq (I := I) (M := M) g 2 W := by
    intro W
    let D : ℝ :=
      Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 W)
    have hW : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 W :=
      jetNN (I := I) (M := M) g W
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hDsq :
        D ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 W := by
      simpa only [D] using Real.sq_sqrt hW
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (A.firstOrderAction (I := I) (M := M) W) ≤
        (Cl * B * D) ^ 2 :=
          hlow A W B D hB hD hcoeff (by rw [hDsq])
      _ ≤ (C * B * D) ^ 2 := by
        exact pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCl hB) hD)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left hCh) hB) hD) 2
      _ = Q * covariantJetNormSq (I := I) (M := M) g 2 W := by
        rw [show (C * B * D) ^ 2 = (C * B) ^ 2 * D ^ 2 by ring,
          hDsq]
  exact ⟨Q, hQ, hHi, hLo⟩

theorem first_order_action_sobolev_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g) :
    (tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
          (A.firstOrderActionThirdToSecondOrder (I := I) (M := M)) =
      (A.firstOrderActionSecondToFirstOrder (I := I) (M := M)).comp
        (tensorHsInclusion (I := I) (M := M) (g := g)
          (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)) := by
  obtain ⟨_, _, hpair⟩ := exists_firstOrderAction_spectralSobolev_extensions (I := I) (M := M) g
  obtain ⟨Q, hQ, hHi, hLo⟩ := firstOrderAction_jet_bound (I := I) (M := M) hDim g A
  exact (hpair A Q hQ hHi hLo).2.2.2.2

theorem firstOrderActionThirdToSecondOrder_apply
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) :
    A.firstOrderActionThirdToSecondOrder (I := I) (M := M)
        (ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W) =
      ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (A.firstOrderAction (I := I) (M := M) W) := by
  obtain ⟨_, _, hpair⟩ := exists_firstOrderAction_spectralSobolev_extensions (I := I) (M := M) g
  obtain ⟨Q, hQ, hHi, hLo⟩ := firstOrderAction_jet_bound (I := I) (M := M) hDim g A
  exact (hpair A Q hQ hHi hLo).2.2.1 W

theorem firstOrderActionSecondToFirstOrder_apply
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) :
    A.firstOrderActionSecondToFirstOrder (I := I) (M := M)
        (ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W) =
      ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        (A.firstOrderAction (I := I) (M := M) W) := by
  obtain ⟨_, _, hpair⟩ := exists_firstOrderAction_spectralSobolev_extensions (I := I) (M := M) g
  obtain ⟨Q, hQ, hHi, hLo⟩ := firstOrderAction_jet_bound (I := I) (M := M) hDim g A
  exact (hpair A Q hQ hHi hLo).2.2.2.1 W

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem firstOrderAction_add_core
    (g : SmoothRiemannianMetric I M) (A B F : LowerScaleActionCoefficients g)
    (h0 : F.zeroOrderCoefficient = A.zeroOrderCoefficient + B.zeroOrderCoefficient) (h1 : F.firstOrderCoefficient = A.firstOrderCoefficient + B.firstOrderCoefficient)
    (W : SmoothCcTensor g 0 2) :
    F.firstOrderAction (I := I) (M := M) W =
      A.firstOrderAction (I := I) (M := M) W + B.firstOrderAction (I := I) (M := M) W := by
  simp only [LowerScaleActionCoefficients.firstOrderAction, h0, h1, operatorFieldApplication_add_left]
  abel

theorem firstOrderActionThirdToSecondOrder_add
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A B F : LowerScaleActionCoefficients g)
    (h0 : F.zeroOrderCoefficient = A.zeroOrderCoefficient + B.zeroOrderCoefficient) (h1 : F.firstOrderCoefficient = A.firstOrderCoefficient + B.firstOrderCoefficient) :
    F.firstOrderActionThirdToSecondOrder (I := I) (M := M) =
      A.firstOrderActionThirdToSecondOrder (I := I) (M := M) + B.firstOrderActionThirdToSecondOrder (I := I) (M := M) := by
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by norm_num)
  apply ContinuousLinearMap.ext
  intro x
  refine hdense.induction_on x
    (isClosed_eq (F.firstOrderActionThirdToSecondOrder (I := I) (M := M)).continuous
      (A.firstOrderActionThirdToSecondOrder (I := I) (M := M) +
        B.firstOrderActionThirdToSecondOrder (I := I) (M := M)).continuous) ?_
  intro W
  rw [ccToHsLin_apply, add_apply,
    firstOrderActionThirdToSecondOrder_apply (I := I) (M := M) hDim g F W,
    firstOrderActionThirdToSecondOrder_apply (I := I) (M := M) hDim g A W,
    firstOrderActionThirdToSecondOrder_apply (I := I) (M := M) hDim g B W,
    firstOrderAction_add_core (I := I) (M := M) g A B F h0 h1 W,
    ccTensorToHs_add]

theorem firstOrderActionSecondToFirstOrder_add
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A B F : LowerScaleActionCoefficients g)
    (h0 : F.zeroOrderCoefficient = A.zeroOrderCoefficient + B.zeroOrderCoefficient) (h1 : F.firstOrderCoefficient = A.firstOrderCoefficient + B.firstOrderCoefficient) :
    F.firstOrderActionSecondToFirstOrder (I := I) (M := M) =
      A.firstOrderActionSecondToFirstOrder (I := I) (M := M) + B.firstOrderActionSecondToFirstOrder (I := I) (M := M) := by
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by norm_num)
  apply ContinuousLinearMap.ext
  intro x
  refine hdense.induction_on x
    (isClosed_eq (F.firstOrderActionSecondToFirstOrder (I := I) (M := M)).continuous
      (A.firstOrderActionSecondToFirstOrder (I := I) (M := M) +
        B.firstOrderActionSecondToFirstOrder (I := I) (M := M)).continuous) ?_
  intro W
  rw [ccToHsLin_apply, add_apply,
    firstOrderActionSecondToFirstOrder_apply (I := I) (M := M) hDim g F W,
    firstOrderActionSecondToFirstOrder_apply (I := I) (M := M) hDim g A W,
    firstOrderActionSecondToFirstOrder_apply (I := I) (M := M) hDim g B W,
    firstOrderAction_add_core (I := I) (M := M) g A B F h0 h1 W,
    ccTensorToHs_add]

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderCommutator.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Background/Time/Basic.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq exists_covariantJetNormSq_le_spectralSobolevNorm_sq)
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs ccTensorToHs_coeff ccToHsLin ccToHsLin_apply ccToHsLin_dense
    ccToHs_injective deTurckSmoothRemainder)
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev metricThirdOrderSobolev (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem zero_fibre_bound
    (g : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : 0 ≤ δ) :
    gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ := by
  intro x u v
  refine
    (gFibreOpBound_ccTensorBilinSymm_zero
      (I := I) (M := M) g x u v).trans ?_
  simp only [zero_mul]
  exact mul_nonneg
    (mul_nonneg hδ (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

noncomputable def lowCoreActionCoefficientsBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowerScaleActionCoefficients g :=
  lowerScaleActionCoefficients (I := I) (M := M) g gB
    (lowRadial (I := I) (M := M) g ρ T)
    (lt_of_le_of_lt hδ_le (by norm_num))
    (hreal _ (lowRadial_norm (I := I) (M := M) g hρ T))
    (zero_fibre_bound (I := I) (M := M) g hδ0)

theorem lowCoreBackground_split
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := lowRadial (I := I) (M := M) g ρ T
    let A := lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    deTurckSmoothRemainder (I := I) g gB S
          (lt_of_le_of_lt hδ_le (by norm_num))
          (hreal S (lowRadial_norm (I := I) (M := M) g hρ T)) -
        deTurckSmoothRemainder (I := I) g gB
          (0 : SmoothCcTensor g 0 2)
          (lt_of_le_of_lt hδ_le (by norm_num))
          (zero_fibre_bound (I := I) (M := M) g hδ0) =
      A.secondOrderAction (I := I) (M := M) S + A.firstOrderAction (I := I) (M := M) S := by
  obtain ⟨_, _, hsplit⟩ := lowData_split (I := I) (M := M) g gB
  let S := lowRadial (I := I) (M := M) g ρ T
  have hs := hsplit S
    (lowRadial_symm (I := I) (M := M) g ρ T)
    hδ_le hδ0
    (hreal S (lowRadial_norm (I := I) (M := M) g hρ T))
    (zero_fibre_bound (I := I) (M := M) g hδ0)
  have hA : lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T =
    lowerScaleActionCoefficients (I := I) (M := M) g gB S
      (lt_of_le_of_lt hδ_le (by norm_num))
      (hreal S (lowRadial_norm (I := I) (M := M) g hρ T))
      (zero_fibre_bound (I := I) (M := M) g hδ0) := rfl
  have hs' := hs.1
  rw [← hA] at hs'
  simpa only [S] using hs'

private abbrev lowA2LoBackgroundOp (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
    TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private noncomputable def lowBackgroundRep
    (g : SmoothRiemannianMetric I M)
    (x : LowerScaleTime.SecondOrderDenseCore (I := I) (M := M) g) :
    SmoothCcTensor g 0 2 :=
  Classical.choose x.property

private theorem lowBackgroundRep_spec
    (g : SmoothRiemannianMetric I M)
    (x : LowerScaleTime.SecondOrderDenseCore (I := I) (M := M) g) :
    ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)
        (lowBackgroundRep (I := I) (M := M) g x) =
      (x : metricH2 (I := I) (M := M) g) :=
  Classical.choose_spec x.property

private noncomputable def lowBackgroundCore
    {Y : Type*} (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y) :
    LowerScaleTime.SecondOrderDenseCore (I := I) (M := M) g → Y :=
  fun x => proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal (lowBackgroundRep (I := I) (M := M) g x))

private theorem lowBackgroundCore_value
    {Y : Type*} (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y) (T : SmoothCcTensor g 0 2) :
    lowBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal proj
        ⟨ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T, ⟨T, rfl⟩⟩ =
      proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T) := by
  have hrep : lowBackgroundRep (I := I) (M := M) g
      ⟨ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T, ⟨T, rfl⟩⟩ = T := by
    apply ccToHs_injective (I := I) (M := M) g 2 (2 : ℝ)
    simpa only [ccToHsLin_apply] using
      lowBackgroundRep_spec (I := I) (M := M) g
        ⟨ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T, ⟨T, rfl⟩⟩
  simp only [lowBackgroundCore, hrep]

private noncomputable def highBackgroundRep
    (g : SmoothRiemannianMetric I M)
    (x : LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g) :
    SmoothCcTensor g 0 2 :=
  Classical.choose x.property

private theorem highBackgroundRep_spec
    (g : SmoothRiemannianMetric I M)
    (x : LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g) :
    ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)
        (highBackgroundRep (I := I) (M := M) g x) =
      (x : metricThirdOrderSobolev (I := I) (M := M) g) :=
  Classical.choose_spec x.property

private noncomputable def highBackgroundCore
    {Y : Type*} (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y) :
    LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g → Y :=
  fun x => proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal (highBackgroundRep (I := I) (M := M) g x))

private theorem highBackgroundCore_value
    {Y : Type*} (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y) (T : SmoothCcTensor g 0 2) :
    highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal proj
        ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ =
      proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T) := by
  have hrep : highBackgroundRep (I := I) (M := M) g
      ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ = T := by
    apply ccToHs_injective (I := I) (M := M) g 2 (3 : ℝ)
    simpa only [ccToHsLin_apply] using
      highBackgroundRep_spec (I := I) (M := M) g
        ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩
  simp only [highBackgroundCore, hrep]

def BackgroundFirstOrderActionCorePair
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) : Prop :=
  ∀ r : ℝ, ∃ K : ℝ, ∀ T U : SmoothCcTensor g 0 2,
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ r →
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r →
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) -
          (lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
        K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
          ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖

def BackgroundFirstOrderActionThirdToSecondOrderCorePair
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) : Prop :=
  ∀ r : ℝ, ∃ K : ℝ, ∀ T U : SmoothCcTensor g 0 2,
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ r →
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r →
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) -
          (lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
          ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖

noncomputable def lowerScaleFirstOrderActionThirdToSecondOrderBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    metricThirdOrderSobolev (I := I) (M := M) g →
      LowerScaleTime.FirstOrderActionThirdToSecondOrderSpace (I := I) (M := M) g :=
  Dense.extend
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.firstOrderActionThirdToSecondOrder (I := I) (M := M))

noncomputable def lowerScaleFirstOrderActionSecondToFirstOrderBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    metricThirdOrderSobolev (I := I) (M := M) g →
      LowerScaleTime.FirstOrderActionSecondToFirstOrderSpace (I := I) (M := M) g :=
  Dense.extend
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.firstOrderActionSecondToFirstOrder (I := I) (M := M))

private theorem inclCc32_bg
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
        (ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T) =
      ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
  refine TensorHs.ext ?_
  funext i
  rw [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff,
    ccTensorToHs_coeff]

private theorem ccToHsSub_bg
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (T U : SmoothCcTensor g 0 2) :
    ccTensorToHs (I := I) (M := M) g 2 σ (T - U) =
      ccTensorToHs (I := I) (M := M) g 2 σ T -
        ccTensorToHs (I := I) (M := M) g 2 σ U := by
  simpa only [ccToHsLin_apply] using
    map_sub (ccToHsLin (I := I) (M := M) g 2 σ) T U

private theorem sqrt_scale
    (q d : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    Real.sqrt (q * d ^ 2) = Real.sqrt q * d := by
  rw [Real.sqrt_mul hq, Real.sqrt_sq hd]

theorem radialFirstOrderActionBackground_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ₀)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ),
        BackgroundFirstOrderActionCorePair (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal := by
  obtain ⟨ρ₀, Bs, Z0, Z1, O0, O1, Ca, hρ₀, hBs, hZ0, hZ1,
      hO0, hO1, hCa, hpair⟩ :=
    firstOrderActionSecondToFirstOrder_background_pairing_bound (I := I) (M := M) hDim g gB
  obtain ⟨C₂, hC₂, hjet₂⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  obtain ⟨C₃, hC₃, hjet₃⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ δ hρ hρρ₀ hδ0 hδ_le hreal
  dsimp only [BackgroundFirstOrderActionCorePair]
  intro r
  let R₂ : ℝ := C₂ * ρ
  let A₃ : ℝ := C₃ * r
  let L : ℝ := 1 + (1 / ρ) * r
  let P : ℝ := 1 + A₃ + A₃ ^ 2
  let E0 : ℝ :=
    2 *
      (Bs R₂ * (P ^ 4 * (C₂ ^ 2 + 1)) +
        (Z0 R₂ A₃ * C₂ + Z1 A₃) ^ 2)
  let E1 : ℝ := O0 * C₃ * L + O1 + O1 * A₃
  let K : ℝ := Ca * (Real.sqrt E0 + E1)
  refine ⟨K, ?_⟩
  intro T U hTr hUr
  have hr : 0 ≤ r := (norm_nonneg _).trans hTr
  have hρ0 : 0 ≤ ρ := hρ.le
  have hR₂ : 0 ≤ R₂ := mul_nonneg hC₂ hρ0
  have hA₃ : 0 ≤ A₃ := mul_nonneg hC₃ hr
  have hρinv : 0 ≤ (1 / ρ : ℝ) := (one_div_pos.mpr hρ).le
  have hL : 0 ≤ L := by
    simp only [L]
    positivity
  let D : ℝ :=
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
      ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖
  let D₂ : ℝ := C₂ * D
  let D₃ : ℝ := C₃ * L * D
  have hD : 0 ≤ D := norm_nonneg _
  have hD₂ : 0 ≤ D₂ := mul_nonneg hC₂ hD
  have hD₃ : 0 ≤ D₃ := mul_nonneg (mul_nonneg hC₃ hL) hD
  let T₀ : SmoothCcTensor g 0 2 :=
    lowRadial (I := I) (M := M) g ρ T
  let U₀ : SmoothCcTensor g 0 2 :=
    lowRadial (I := I) (M := M) g ρ U
  have hT₀ρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T₀‖ ≤ ρ :=
    lowRadial_norm (I := I) (M := M) g hρ0 T
  have hU₀ρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U₀‖ ≤ ρ :=
    lowRadial_norm (I := I) (M := M) g hρ0 U
  have hTδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g T₀) δ :=
    hreal T₀ hT₀ρ
  have hUδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g U₀) δ :=
    hreal U₀ hU₀ρ
  have hZδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ :=
    zero_fibre_bound (I := I) (M := M) g hδ0
  have hT₂ :
      covariantJetNormSq (I := I) (M := M) g 2 T₀ ≤ R₂ ^ 2 := by
    refine (hjet₂ T₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hT₀ρ hC₂) 2
  have hU₂ :
      covariantJetNormSq (I := I) (M := M) g 2 U₀ ≤ R₂ ^ 2 := by
    refine (hjet₂ U₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hU₀ρ hC₂) 2
  have hT₀top :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T₀‖ ≤ r := by
    have hrad := lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T)
    rw [lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ T] at hrad
    simp only [ccToHsLin_apply] at hrad
    exact hrad.trans hTr
  have hU₀top :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U₀‖ ≤ r := by
    have hrad := lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ U] at hrad
    simp only [ccToHsLin_apply] at hrad
    exact hrad.trans hUr
  have hT₃ :
      covariantJetNormSq (I := I) (M := M) g 3 T₀ ≤ A₃ ^ 2 := by
    refine (hjet₃ T₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hT₀top hC₃) 2
  have hU₃ :
      covariantJetNormSq (I := I) (M := M) g 3 U₀ ≤ A₃ ^ 2 := by
    refine (hjet₃ U₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hU₀top hC₃) 2
  have hincl :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ D := by
    have h := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
      (ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
        ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [map_sub, inclCc32_bg (I := I) (M := M) g T,
      inclCc32_bg (I := I) (M := M) g U] at h
    simpa only [D, ccToHsLin_apply] using h
  have hrad₂ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T₀ - U₀)‖ ≤ D := by
    rw [ccToHsSub_bg]
    exact (lowRadial_lip (I := I) (M := M) g hρ0 T U).trans hincl
  have hTU₂ :
      covariantJetNormSq (I := I) (M := M) g 2 (T₀ - U₀) ≤ D₂ ^ 2 := by
    refine (hjet₂ (T₀ - U₀)).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hrad₂ hC₂) 2
  have hmax :
      max
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r :=
    max_le hTr hUr
  have hprod :
      max
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
            ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
        r * D :=
    mul_le_mul hmax hincl (norm_nonneg _) hr
  have hrad₃ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T₀ - U₀)‖ ≤
        L * D := by
    rw [ccToHsSub_bg]
    refine (lowRadial_h3_sub (I := I) (M := M) g hρ T U).trans ?_
    have hscaled := mul_le_mul_of_nonneg_left hprod hρinv
    have hscaled' :
        (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          (1 / ρ) * (r * D) := by
      calc
        (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ =
            (1 / ρ) *
              (max
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                  ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖) := by ring
        _ ≤ (1 / ρ) * (r * D) := hscaled
    calc
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ +
            (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          D + (1 / ρ) * (r * D) := by
        change D + _ ≤ D + _
        exact add_le_add_right hscaled' D
      _ = L * D := by
        simp only [L]
        ring
  have hTU₃ :
      covariantJetNormSq (I := I) (M := M) g 3 (T₀ - U₀) ≤ D₃ ^ 2 := by
    refine (hjet₃ (T₀ - U₀)).trans ?_
    dsimp only [D₃]
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hthree]
    simpa only [mul_assoc] using pow_le_pow_left₀
      (mul_nonneg hC₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hrad₃ hC₃) 2
  have hout := hpair T₀ U₀
    (lowRadial_symm (I := I) (M := M) g ρ T)
    (lowRadial_symm (I := I) (M := M) g ρ U)
    hδ_le hδ0 hTδ hUδ hZδ
    R₂ A₃ D₂ D₃ D hR₂ hA₃ hD₂ hD₃ hD
    hT₂ hU₂ hT₃ hU₃ hTU₂ hTU₃
    (hT₀ρ.trans hρρ₀) (hU₀ρ.trans hρρ₀) hrad₂
  dsimp only at hout
  have hcore :
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) -
          (lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
        Ca *
          (Real.sqrt
              (2 *
                (Bs R₂ * (P ^ 4 * (D₂ ^ 2 + D ^ 2)) +
                  (Z0 R₂ A₃ * D₂ + Z1 A₃ * D) ^ 2)) +
            (O0 * D₃ + O1 * D + O1 * A₃ * D)) := by
    simpa only [lowCoreActionCoefficientsBackground, T₀, U₀, P, A₃] using hout
  have hfirst :
      0 ≤ Bs R₂ * (P ^ 4 * (C₂ ^ 2 + 1)) :=
    mul_nonneg (hBs R₂ hR₂)
      (mul_nonneg (by positivity) (by nlinarith [sq_nonneg C₂]))
  have hE0 : 0 ≤ E0 := by
    dsimp only [E0]
    exact mul_nonneg (by norm_num)
      (add_nonneg hfirst (sq_nonneg _))
  have hquad :
      2 *
          (Bs R₂ * (P ^ 4 * (D₂ ^ 2 + D ^ 2)) +
            (Z0 R₂ A₃ * D₂ + Z1 A₃ * D) ^ 2) =
        E0 * D ^ 2 := by
    simp only [D₂, E0]
    ring
  have hsqrt :
      Real.sqrt
          (2 *
            (Bs R₂ * (P ^ 4 * (D₂ ^ 2 + D ^ 2)) +
              (Z0 R₂ A₃ * D₂ + Z1 A₃ * D) ^ 2)) =
        Real.sqrt E0 * D := by
    rw [hquad]
    exact sqrt_scale E0 D hE0 hD
  have hlin :
      O0 * D₃ + O1 * D + O1 * A₃ * D = E1 * D := by
    simp only [D₃, E1]
    ring
  calc
    ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
        Ca *
          (Real.sqrt
              (2 *
                (Bs R₂ * (P ^ 4 * (D₂ ^ 2 + D ^ 2)) +
                  (Z0 R₂ A₃ * D₂ + Z1 A₃ * D) ^ 2)) +
            (O0 * D₃ + O1 * D + O1 * A₃ * D)) := hcore
    _ = K * D := by
      rw [hsqrt, hlin]
      simp only [K]
      ring
    _ = K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
        ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
      simp only [D]

theorem radialFirstOrderActionThirdToSecondOrder_self
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ₀)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ),
        BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
          g g hρ.le hδ0 hδ_le hreal := by
  obtain ⟨ρ₀, B, O0, O1, Ca, hρ₀, hB, hO0, hO1, hCa, hpair⟩ :=
    firstOrderActionThirdToSecondOrder_self_pairing_bound (I := I) (M := M) hDim g
  obtain ⟨C₂, hC₂, hjet₂⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  obtain ⟨C₃, hC₃, hjet₃⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ δ hρ hρρ₀ hδ0 hδ_le hreal
  dsimp only [BackgroundFirstOrderActionThirdToSecondOrderCorePair]
  intro r
  let R₂ : ℝ := C₂ * ρ
  let A₃ : ℝ := C₃ * r
  let L : ℝ := 1 + (1 / ρ) * r
  let F0 : ℝ := B R₂ * (1 + A₃ ^ 2) * (C₃ * L + C₂ + 1)
  let F1 : ℝ := O0 * C₃ * L + O1 + O1 * A₃
  let E0 : ℝ := F0 ^ 2 + F1 ^ 2
  let K : ℝ := Ca * Real.sqrt E0
  refine ⟨K, ?_⟩
  intro T U hTr hUr
  have hr : 0 ≤ r := (norm_nonneg _).trans hTr
  have hρ0 : 0 ≤ ρ := hρ.le
  have hR₂ : 0 ≤ R₂ := mul_nonneg hC₂ hρ0
  have hA₃ : 0 ≤ A₃ := mul_nonneg hC₃ hr
  have hρinv : 0 ≤ (1 / ρ : ℝ) := (one_div_pos.mpr hρ).le
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  let D : ℝ :=
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
      ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖
  let D₂ : ℝ := C₂ * D
  let D₃ : ℝ := C₃ * L * D
  have hD : 0 ≤ D := norm_nonneg _
  have hD₂ : 0 ≤ D₂ := mul_nonneg hC₂ hD
  have hD₃ : 0 ≤ D₃ := mul_nonneg (mul_nonneg hC₃ hL) hD
  let T₀ : SmoothCcTensor g 0 2 :=
    lowRadial (I := I) (M := M) g ρ T
  let U₀ : SmoothCcTensor g 0 2 :=
    lowRadial (I := I) (M := M) g ρ U
  have hT₀ρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T₀‖ ≤ ρ :=
    lowRadial_norm (I := I) (M := M) g hρ0 T
  have hU₀ρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U₀‖ ≤ ρ :=
    lowRadial_norm (I := I) (M := M) g hρ0 U
  have hTδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g T₀) δ :=
    hreal T₀ hT₀ρ
  have hUδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g U₀) δ :=
    hreal U₀ hU₀ρ
  have hZδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ :=
    zero_fibre_bound (I := I) (M := M) g hδ0
  have hT₂ :
      covariantJetNormSq (I := I) (M := M) g 2 T₀ ≤ R₂ ^ 2 := by
    refine (hjet₂ T₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hT₀ρ hC₂) 2
  have hU₂ :
      covariantJetNormSq (I := I) (M := M) g 2 U₀ ≤ R₂ ^ 2 := by
    refine (hjet₂ U₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hU₀ρ hC₂) 2
  have hT₀top :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T₀‖ ≤ r := by
    have hrad := lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T)
    rw [lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ T] at hrad
    simp only [ccToHsLin_apply] at hrad
    exact hrad.trans hTr
  have hU₀top :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U₀‖ ≤ r := by
    have hrad := lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ U] at hrad
    simp only [ccToHsLin_apply] at hrad
    exact hrad.trans hUr
  have hT₃ :
      covariantJetNormSq (I := I) (M := M) g 3 T₀ ≤ A₃ ^ 2 := by
    refine (hjet₃ T₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hT₀top hC₃) 2
  have hU₃ :
      covariantJetNormSq (I := I) (M := M) g 3 U₀ ≤ A₃ ^ 2 := by
    refine (hjet₃ U₀).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hU₀top hC₃) 2
  have hincl :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ D := by
    have h := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
      (ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
        ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [map_sub, inclCc32_bg (I := I) (M := M) g T,
      inclCc32_bg (I := I) (M := M) g U] at h
    simpa only [D, ccToHsLin_apply] using h
  have hrad₂ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T₀ - U₀)‖ ≤ D := by
    rw [ccToHsSub_bg]
    exact (lowRadial_lip (I := I) (M := M) g hρ0 T U).trans hincl
  have hTU₂ :
      covariantJetNormSq (I := I) (M := M) g 2 (T₀ - U₀) ≤ D₂ ^ 2 := by
    refine (hjet₂ (T₀ - U₀)).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hrad₂ hC₂) 2
  have hmax :
      max
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r :=
    max_le hTr hUr
  have hprod :
      max
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
            ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
        r * D :=
    mul_le_mul hmax hincl (norm_nonneg _) hr
  have hrad₃ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T₀ - U₀)‖ ≤
        L * D := by
    rw [ccToHsSub_bg]
    refine (lowRadial_h3_sub (I := I) (M := M) g hρ T U).trans ?_
    have hscaled := mul_le_mul_of_nonneg_left hprod hρinv
    have hscaled' :
        (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          (1 / ρ) * (r * D) := by
      calc
        (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ =
            (1 / ρ) *
              (max
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                  ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖) := by ring
        _ ≤ (1 / ρ) * (r * D) := hscaled
    calc
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ +
            (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          D + (1 / ρ) * (r * D) := by
        change D + _ ≤ D + _
        exact add_le_add_right hscaled' D
      _ = L * D := by
        simp only [L]
        ring
  have hTU₃ :
      covariantJetNormSq (I := I) (M := M) g 3 (T₀ - U₀) ≤ D₃ ^ 2 := by
    refine (hjet₃ (T₀ - U₀)).trans ?_
    dsimp only [D₃]
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hthree]
    simpa only [mul_assoc] using pow_le_pow_left₀
      (mul_nonneg hC₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hrad₃ hC₃) 2
  have hout := hpair T₀ U₀
    (lowRadial_symm (I := I) (M := M) g ρ T)
    (lowRadial_symm (I := I) (M := M) g ρ U)
    hδ_le hδ0 hTδ hUδ hZδ
    R₂ A₃ D₂ D₃ D hR₂ hA₃ hD₂ hD₃ hD
    hT₂ hU₂ hT₃ hU₃ hTU₂ hTU₃
    (hT₀ρ.trans hρρ₀) (hU₀ρ.trans hρρ₀) hrad₂
  dsimp only at hout
  have hcore :
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
            g g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) -
          (lowCoreActionCoefficientsBackground (I := I) (M := M)
            g g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        Ca * Real.sqrt
          ((B R₂ * (1 + A₃ ^ 2) * (D₃ + D₂ + D)) ^ 2 +
            (O0 * D₃ + O1 * D + O1 * A₃ * D) ^ 2) := by
    simpa only [lowCoreActionCoefficientsBackground, T₀, U₀] using hout
  have hE0 : 0 ≤ E0 := by
    dsimp only [E0]
    exact add_nonneg (sq_nonneg F0) (sq_nonneg F1)
  have hquad :
      (B R₂ * (1 + A₃ ^ 2) * (D₃ + D₂ + D)) ^ 2 +
          (O0 * D₃ + O1 * D + O1 * A₃ * D) ^ 2 =
        E0 * D ^ 2 := by
    simp only [D₂, D₃, E0, F0, F1]
    ring
  have hsqrt :
      Real.sqrt
          ((B R₂ * (1 + A₃ ^ 2) * (D₃ + D₂ + D)) ^ 2 +
            (O0 * D₃ + O1 * D + O1 * A₃ * D) ^ 2) =
        Real.sqrt E0 * D := by
    rw [hquad]
    exact sqrt_scale E0 D hE0 hD
  calc
    ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        Ca * Real.sqrt
          ((B R₂ * (1 + A₃ ^ 2) * (D₃ + D₂ + D)) ^ 2 +
            (O0 * D₃ + O1 * D + O1 * A₃ * D) ^ 2) := hcore
    _ = K * D := by
      rw [hsqrt]
      simp only [K]
      ring
    _ = K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
        ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
      simp only [D]

theorem radialFirstOrderActionThirdToSecondOrderBackground_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ₀)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ),
        BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal := by
  obtain ⟨ρ₀, Bs, B0, B1, O0, O1, Ca, hρ₀, hBs, hB0, hB1,
      hO0, hO1, hCa, hpair⟩ :=
    firstOrderActionThirdToSecondOrder_background_pairing_bound (I := I) (M := M) hDim g gB
  obtain ⟨C2, hC2, hjet2⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  obtain ⟨C3, hC3, hjet3⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ δ hρ hρρ₀ hδ0 hδ_le hreal
  dsimp only [BackgroundFirstOrderActionThirdToSecondOrderCorePair]
  intro r
  let R2 : ℝ := C2 * ρ
  let A3 : ℝ := C3 * r
  let L : ℝ := 1 + (1 / ρ) * r
  let Fs : ℝ := Bs R2 * (1 + A3 ^ 2) * (C3 * L + C2 + 1)
  let Fb : ℝ :=
    B0 R2 * C3 * L + B1 R2 * C2 + B1 R2 * A3 * C2 +
      B1 R2 + B1 R2 * A3
  let F1 : ℝ := O0 * C3 * L + O1 + O1 * A3
  let E0 : ℝ := 2 * (Fs ^ 2 + Fb ^ 2) + F1 ^ 2
  let K : ℝ := Ca * Real.sqrt E0
  refine ⟨K, ?_⟩
  intro T U hTr hUr
  have hr : 0 ≤ r := (norm_nonneg _).trans hTr
  have hρ0 : 0 ≤ ρ := hρ.le
  have hR2 : 0 ≤ R2 := mul_nonneg hC2 hρ0
  have hA3 : 0 ≤ A3 := mul_nonneg hC3 hr
  have hρinv : 0 ≤ (1 / ρ : ℝ) := (one_div_pos.mpr hρ).le
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  let D : ℝ :=
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
      ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖
  let D2r : ℝ := C2 * D
  let D3r : ℝ := C3 * L * D
  have hD : 0 ≤ D := norm_nonneg _
  have hD2r : 0 ≤ D2r := mul_nonneg hC2 hD
  have hD3r : 0 ≤ D3r := mul_nonneg (mul_nonneg hC3 hL) hD
  let T0 : SmoothCcTensor g 0 2 :=
    lowRadial (I := I) (M := M) g ρ T
  let U0 : SmoothCcTensor g 0 2 :=
    lowRadial (I := I) (M := M) g ρ U
  have hT0ρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T0‖ ≤ ρ :=
    lowRadial_norm (I := I) (M := M) g hρ0 T
  have hU0ρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U0‖ ≤ ρ :=
    lowRadial_norm (I := I) (M := M) g hρ0 U
  have hTδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g T0) δ :=
    hreal T0 hT0ρ
  have hUδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g U0) δ :=
    hreal U0 hU0ρ
  have hZδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ :=
    zero_fibre_bound (I := I) (M := M) g hδ0
  have hT2 :
      covariantJetNormSq (I := I) (M := M) g 2 T0 ≤ R2 ^ 2 := by
    refine (hjet2 T0).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hT0ρ hC2) 2
  have hU2 :
      covariantJetNormSq (I := I) (M := M) g 2 U0 ≤ R2 ^ 2 := by
    refine (hjet2 U0).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hU0ρ hC2) 2
  have hT0top :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T0‖ ≤ r := by
    have hrad := lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T)
    rw [lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ T] at hrad
    simp only [ccToHsLin_apply] at hrad
    exact hrad.trans hTr
  have hU0top :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U0‖ ≤ r := by
    have hrad := lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ U] at hrad
    simp only [ccToHsLin_apply] at hrad
    exact hrad.trans hUr
  have hT3 :
      covariantJetNormSq (I := I) (M := M) g 3 T0 ≤ A3 ^ 2 := by
    refine (hjet3 T0).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hT0top hC3) 2
  have hU3 :
      covariantJetNormSq (I := I) (M := M) g 3 U0 ≤ A3 ^ 2 := by
    refine (hjet3 U0).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hU0top hC3) 2
  have hincl :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ D := by
    have h := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
      (ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
        ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [map_sub, inclCc32_bg (I := I) (M := M) g T,
      inclCc32_bg (I := I) (M := M) g U] at h
    simpa only [D, ccToHsLin_apply] using h
  have hrad2 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T0 - U0)‖ ≤ D := by
    rw [ccToHsSub_bg]
    exact (lowRadial_lip (I := I) (M := M) g hρ0 T U).trans hincl
  have hTU2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T0 - U0) ≤ D2r ^ 2 := by
    refine (hjet2 (T0 - U0)).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hrad2 hC2) 2
  have hmax :
      max
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r :=
    max_le hTr hUr
  have hprod :
      max
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
            ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
        r * D :=
    mul_le_mul hmax hincl (norm_nonneg _) hr
  have hrad3 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T0 - U0)‖ ≤
        L * D := by
    rw [ccToHsSub_bg]
    refine (lowRadial_h3_sub (I := I) (M := M) g hρ T U).trans ?_
    have hscaled := mul_le_mul_of_nonneg_left hprod hρinv
    have hscaled' :
        (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          (1 / ρ) * (r * D) := by
      calc
        (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ =
            (1 / ρ) *
              (max
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                  ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖) := by ring
        _ ≤ (1 / ρ) * (r * D) := hscaled
    calc
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ +
            (1 / ρ) *
              max
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          D + (1 / ρ) * (r * D) := by
        change D + _ ≤ D + _
        exact add_le_add_right hscaled' D
      _ = L * D := by
        simp only [L]
        ring
  have hTU3 :
      covariantJetNormSq (I := I) (M := M) g 3 (T0 - U0) ≤ D3r ^ 2 := by
    refine (hjet3 (T0 - U0)).trans ?_
    dsimp only [D3r]
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hthree]
    simpa only [mul_assoc] using pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hrad3 hC3) 2
  have hout := hpair T0 U0
    (lowRadial_symm (I := I) (M := M) g ρ T)
    (lowRadial_symm (I := I) (M := M) g ρ U)
    hδ_le hδ0 hTδ hUδ hZδ
    R2 A3 D2r D3r D hR2 hA3 hD2r hD3r hD
    hT2 hU2 hT3 hU3 hTU2 hTU3
    (hT0ρ.trans hρρ₀) (hU0ρ.trans hρρ₀) hrad2
  dsimp only at hout
  have hcore :
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) -
          (lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        Ca * Real.sqrt
          (2 * ((Bs R2 * (1 + A3 ^ 2) * (D3r + D2r + D)) ^ 2 +
              (B0 R2 * D3r + B1 R2 * D2r + B1 R2 * A3 * D2r +
                B1 R2 * D + B1 R2 * A3 * D) ^ 2) +
            (O0 * D3r + O1 * D + O1 * A3 * D) ^ 2) := by
    simpa only [lowCoreActionCoefficientsBackground, T0, U0] using hout
  have hE0 : 0 ≤ E0 := by
    dsimp only [E0]
    exact add_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg Fs) (sq_nonneg Fb)))
      (sq_nonneg F1)
  have hquad :
      2 * ((Bs R2 * (1 + A3 ^ 2) * (D3r + D2r + D)) ^ 2 +
            (B0 R2 * D3r + B1 R2 * D2r + B1 R2 * A3 * D2r +
              B1 R2 * D + B1 R2 * A3 * D) ^ 2) +
          (O0 * D3r + O1 * D + O1 * A3 * D) ^ 2 =
        E0 * D ^ 2 := by
    simp only [D2r, D3r, E0, Fs, Fb, F1]
    ring
  have hsqrt :
      Real.sqrt
          (2 * ((Bs R2 * (1 + A3 ^ 2) * (D3r + D2r + D)) ^ 2 +
                (B0 R2 * D3r + B1 R2 * D2r + B1 R2 * A3 * D2r +
                  B1 R2 * D + B1 R2 * A3 * D) ^ 2) +
            (O0 * D3r + O1 * D + O1 * A3 * D) ^ 2) =
        Real.sqrt E0 * D := by
    rw [hquad]
    exact sqrt_scale E0 D hE0 hD
  calc
    ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
        Ca * Real.sqrt
          (2 * ((Bs R2 * (1 + A3 ^ 2) * (D3r + D2r + D)) ^ 2 +
              (B0 R2 * D3r + B1 R2 * D2r + B1 R2 * A3 * D2r +
                B1 R2 * D + B1 R2 * A3 * D) ^ 2) +
            (O0 * D3r + O1 * D + O1 * A3 * D) ^ 2) := hcore
    _ = K * D := by
      rw [hsqrt]
      simp only [K]
      ring
    _ = K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
        ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
      simp only [D]


theorem lowerScaleFirstOrderActionSecondToFirstOrderBackground_apply_ccToHsLin
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ}
    (hpair : BackgroundFirstOrderActionCorePair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal)
    (T : SmoothCcTensor g 0 2) :
    lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
        (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
      (lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) :=
  DifferentialGeometry.Analysis.extend_pair_apply
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (fun U => (lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (highBackgroundCore_value (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal
        (fun A => A.firstOrderActionSecondToFirstOrder (I := I) (M := M)))
    (by simpa only [BackgroundFirstOrderActionCorePair] using hpair) T


theorem lowerScaleFirstOrderActionSecondToFirstOrderBackground_continuous
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ}
    (hpair : BackgroundFirstOrderActionCorePair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal) :
    Continuous (lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal) :=
  DifferentialGeometry.Analysis.cont_extend_pair
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (fun U => (lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (highBackgroundCore_value (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal
        (fun A => A.firstOrderActionSecondToFirstOrder (I := I) (M := M)))
    (by simpa only [BackgroundFirstOrderActionCorePair] using hpair)

theorem lowerScaleFirstOrderActionSecondToFirstOrderBackground_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ}
    (hpair : BackgroundFirstOrderActionCorePair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal)
    (u : Ω → metricThirdOrderSobolev (I := I) (M := M) g)
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable
      (fun t => lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal (u t)) μ :=
  (lowerScaleFirstOrderActionSecondToFirstOrderBackground_continuous (I := I) (M := M) g gB hpair).comp_aestronglyMeasurable hu


theorem lowerScaleFirstOrderActionThirdToSecondOrderBackground_apply_ccToHsLin
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ}
    (hpair : BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal)
    (T : SmoothCcTensor g 0 2) :
    lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
        (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
      (lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) :=
  DifferentialGeometry.Analysis.extend_pair_apply
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.firstOrderActionThirdToSecondOrder (I := I) (M := M))
    (fun U => (lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M))
    (highBackgroundCore_value (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal
        (fun A => A.firstOrderActionThirdToSecondOrder (I := I) (M := M)))
    (by simpa only [BackgroundFirstOrderActionThirdToSecondOrderCorePair] using hpair) T


theorem lowerScaleFirstOrderActionThirdToSecondOrderBackground_continuous
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ}
    (hpair : BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal) :
    Continuous (lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal) :=
  DifferentialGeometry.Analysis.cont_extend_pair
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (highBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.firstOrderActionThirdToSecondOrder (I := I) (M := M))
    (fun U => (lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder (I := I) (M := M))
    (highBackgroundCore_value (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal
        (fun A => A.firstOrderActionThirdToSecondOrder (I := I) (M := M)))
    (by simpa only [BackgroundFirstOrderActionThirdToSecondOrderCorePair] using hpair)

theorem lowerScaleFirstOrderActionThirdToSecondOrderBackground_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ}
    (hpair : BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal)
    (u : Ω → metricThirdOrderSobolev (I := I) (M := M) g)
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable
      (fun t => lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal (u t)) μ :=
  (lowerScaleFirstOrderActionThirdToSecondOrderBackground_continuous (I := I) (M := M) g gB hpair).comp_aestronglyMeasurable hu

theorem lowerScaleFirstOrderActionBackground_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hHi : BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
      g g hρ.le hδ0 hδ_le hreal)
    (hLo : BackgroundFirstOrderActionCorePair (I := I) (M := M)
      g g hρ.le hδ0 hδ_le hreal)
    (v : metricThirdOrderSobolev (I := I) (M := M) g) :
    (tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
        (lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M)
          g g hρ.le hδ0 hδ_le hreal v) =
      (lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
          g g hρ.le hδ0 hδ_le hreal v).comp
        (tensorHsInclusion (I := I) (M := M) (g := g)
          (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)) := by
  obtain ⟨_, _, _, _, hcoreComm⟩ :=
    radialFirstOrderAction_pairing_bound (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal
  let J12 :=
    tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)
  let J23 :=
    tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)
  let AHi := lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M)
    g g hρ.le hδ0 hδ_le hreal
  let ALo := lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
    g g hρ.le hδ0 hδ_le hreal
  have hleft : Continuous (fun w => J12.comp (AHi w)) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk
          (lowerScaleFirstOrderActionThirdToSecondOrderBackground_continuous (I := I) (M := M) g g hHi))
  have hright : Continuous (fun w => (ALo w).comp J23) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        ((lowerScaleFirstOrderActionSecondToFirstOrderBackground_continuous (I := I) (M := M) g g hLo).prodMk
          continuous_const)
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  refine hdense.induction_on v (isClosed_eq hleft hright) ?_
  intro T
  rw [lowerScaleFirstOrderActionThirdToSecondOrderBackground_apply_ccToHsLin (I := I) (M := M) g g hHi T,
    lowerScaleFirstOrderActionSecondToFirstOrderBackground_apply_ccToHsLin (I := I) (M := M) g g hLo T]
  simpa only [lowCoreActionCoefficientsBackground, lowCoreActionCoefficients] using (hcoreComm T).2.2

theorem lowerScaleFirstOrderActionBackground_extensions_commute_background
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hHi : BackgroundFirstOrderActionThirdToSecondOrderCorePair (I := I) (M := M)
      g gB hρ.le hδ0 hδ_le hreal)
    (hLo : BackgroundFirstOrderActionCorePair (I := I) (M := M)
      g gB hρ.le hδ0 hδ_le hreal)
    (v : metricThirdOrderSobolev (I := I) (M := M) g) :
    (tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
        (lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal v) =
      (lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal v).comp
        (tensorHsInclusion (I := I) (M := M) (g := g)
          (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)) := by
  let J12 :=
    tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)
  let J23 :=
    tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)
  let AHi := lowerScaleFirstOrderActionThirdToSecondOrderBackground (I := I) (M := M)
    g gB hρ.le hδ0 hδ_le hreal
  let ALo := lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
    g gB hρ.le hδ0 hδ_le hreal
  have hleft : Continuous (fun w => J12.comp (AHi w)) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk
          (lowerScaleFirstOrderActionThirdToSecondOrderBackground_continuous (I := I) (M := M) g gB hHi))
  have hright : Continuous (fun w => (ALo w).comp J23) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        ((lowerScaleFirstOrderActionSecondToFirstOrderBackground_continuous (I := I) (M := M) g gB hLo).prodMk
          continuous_const)
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  refine hdense.induction_on v (isClosed_eq hleft hright) ?_
  intro T
  rw [lowerScaleFirstOrderActionThirdToSecondOrderBackground_apply_ccToHsLin (I := I) (M := M) g gB hHi T,
    lowerScaleFirstOrderActionSecondToFirstOrderBackground_apply_ccToHsLin (I := I) (M := M) g gB hLo T]
  exact first_order_action_sobolev_extensions_commute (I := I) (M := M) hDim g
    (lowCoreActionCoefficientsBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal T)

noncomputable def lowerScaleSecondOrderActionFourthToSecondOrderBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    metricH2 (I := I) (M := M) g → lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g :=
  Dense.extend
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (lowBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.secondOrderActionFourthToSecondOrder (I := I) (M := M))

noncomputable def lowerScaleSecondOrderActionThirdToFirstOrderBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    metricH2 (I := I) (M := M) g → lowA2LoBackgroundOp (I := I) (M := M) g :=
  Dense.extend
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (lowBackgroundCore (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      fun A => A.secondOrderActionThirdToFirstOrder (I := I) (M := M))

private theorem lowBackgroundCore_pair
    {Y : Type*} [NormedAddCommGroup Y]
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ C : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y)
    (hpair : ∀ T U : SmoothCcTensor g 0 2,
      ‖proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T) -
        proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal U)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖)
    (x y : LowerScaleTime.SecondOrderDenseCore (I := I) (M := M) g) :
    ‖lowBackgroundCore (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal proj x -
        lowBackgroundCore (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal proj y‖ ≤
      C * ‖(x : metricH2 (I := I) (M := M) g) -
        (y : metricH2 (I := I) (M := M) g)‖ := by
  obtain ⟨T, hT⟩ := x.property
  obtain ⟨U, hU⟩ := y.property
  have hx : x =
      ⟨ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T, ⟨T, rfl⟩⟩ := by
    apply Subtype.ext
    exact hT.symm
  have hy : y =
      ⟨ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) U, ⟨U, rfl⟩⟩ := by
    apply Subtype.ext
    exact hU.symm
  rw [hx, hy, lowBackgroundCore_value, lowBackgroundCore_value, ← map_sub]
  simpa only [ccToHsLin_apply] using hpair T U

private theorem lowBackground_ext_lip
    {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ C : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y) (hC : 0 ≤ C)
    (hpair : ∀ T U : SmoothCcTensor g 0 2,
      ‖proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T) -
        proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal U)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) :
    LipschitzWith ⟨C, hC⟩
      (Dense.extend
        (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
        (lowBackgroundCore (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal proj)) := by
  refine DifferentialGeometry.Analysis.Parabolic.QuasiLinear.dense_lipschitz
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)) _ ?_
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy := lowBackgroundCore_pair (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal proj hpair x y
  have hcoe : ((⟨C, hC⟩ : NNReal) : ℝ) = C := rfl
  calc
    dist (lowBackgroundCore (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal proj x)
        (lowBackgroundCore (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal proj y) ≤
      C * dist x y := by
        simpa only [dist_eq_norm, Subtype.dist_eq] using hxy
    _ = ((⟨C, hC⟩ : NNReal) : ℝ) * dist x y := by rw [hcoe]

private theorem lowBackground_ext_core
    {Y : Type*} [NormedAddCommGroup Y]
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ C : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (proj : LowerScaleActionCoefficients g → Y) (hC : 0 ≤ C)
    (hpair : ∀ T U : SmoothCcTensor g 0 2,
      ‖proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T) -
        proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal U)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖)
    (T : SmoothCcTensor g 0 2) :
    Dense.extend
        (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
        (lowBackgroundCore (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal proj)
        (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) =
      proj (lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T) := by
  let D : Set (metricH2 (I := I) (M := M) g) :=
    Set.range (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))
  let F : D → Y := lowBackgroundCore (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal proj
  have hF : LipschitzWith ⟨C, hC⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxy := lowBackgroundCore_pair (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal proj hpair x y
    have hcoe : ((⟨C, hC⟩ : NNReal) : ℝ) = C := rfl
    calc
      dist (F x) (F y) ≤ C * dist x y := by
        simpa only [dist_eq_norm, Subtype.dist_eq, F] using hxy
      _ = ((⟨C, hC⟩ : NNReal) : ℝ) * dist x y := by rw [hcoe]
  let x : D :=
    ⟨ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T, ⟨T, rfl⟩⟩
  have hext :=
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)).extend_eq
      hF.continuous x
  change Dense.extend
      (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
      F (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) = _
  calc
    Dense.extend
        (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
        F (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) = F x := hext
    _ = _ := lowBackgroundCore_value (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal proj T

theorem radialSecondOrderActionBackground_lipschitz
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {ρ₀ δ : ℝ} (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    ∃ (ρ : ℝ) (C : NNReal) (_hρ : 0 < ρ) (hρ_le : ρ ≤ ρ₀),
      ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ ρ),
        let hreal' : ∀ S : SmoothCcTensor g 0 2,
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ r →
              gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g S) δ :=
          fun S hS => hreal S (hS.trans (hr_le.trans hρ_le))
        LipschitzWith C
            (lowerScaleSecondOrderActionFourthToSecondOrderBackground (I := I) (M := M)
              g gB hr0 hδ0 hδ_le hreal') ∧
          LipschitzWith C
            (lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
              g gB hr0 hδ0 hδ_le hreal') ∧
          (∀ T : SmoothCcTensor g 0 2,
            lowerScaleSecondOrderActionFourthToSecondOrderBackground (I := I) (M := M)
                g gB hr0 hδ0 hδ_le hreal'
                (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) =
              (lowCoreActionCoefficientsBackground (I := I) (M := M)
                g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionFourthToSecondOrder (I := I) (M := M)) ∧
          (∀ T : SmoothCcTensor g 0 2,
            lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
                g gB hr0 hδ0 hδ_le hreal'
                (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) =
              (lowCoreActionCoefficientsBackground (I := I) (M := M)
                g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionThirdToFirstOrder (I := I) (M := M)) ∧
          ∀ v : metricH2 (I := I) (M := M) g,
            (tensorHsInclusion (I := I) (M := M) (g := g)
                (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
                (lowerScaleSecondOrderActionFourthToSecondOrderBackground (I := I) (M := M)
                  g gB hr0 hδ0 hδ_le hreal' v) =
              (lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
                  g gB hr0 hδ0 hδ_le hreal' v).comp
                (tensorHsInclusion (I := I) (M := M) (g := g)
                  (r := 0) (s := 2)
                  (show (3 : ℝ) ≤ 4 by norm_num)) := by
  obtain ⟨ρp, C, hρp, hC, hpair⟩ :=
    secondOrderAction_pairing_lipschitz_bound (I := I) (M := M) hDim g gB
  let ρ : ℝ := min ρ₀ ρp
  have hρ : 0 < ρ := lt_min hρ₀ hρp
  have hρ_le : ρ ≤ ρ₀ := min_le_left _ _
  have hρp_le : ρ ≤ ρp := min_le_right _ _
  refine ⟨ρ, ⟨C, hC⟩, hρ, hρ_le, ?_⟩
  intro r hr0 hr_le
  dsimp only
  let hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ r →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans (hr_le.trans hρ_le))
  have hδlt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hZδ :
      gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ :=
    zero_fibre_bound (I := I) (M := M) g hδ0
  have hBoth : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionFourthToSecondOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' U).secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ ∧
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionThirdToFirstOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' U).secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ := by
    intro T U
    let S := lowRadial (I := I) (M := M) g r T
    let V := lowRadial (I := I) (M := M) g r U
    have hSρ :
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ r :=
      lowRadial_norm (I := I) (M := M) g hr0 T
    have hVρ :
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) V‖ ≤ r :=
      lowRadial_norm (I := I) (M := M) g hr0 U
    have hSδ :
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ := hreal' S hSρ
    have hVδ :
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g V) δ := hreal' V hVρ
    obtain ⟨hHi, hLo⟩ :=
      hpair S V hδlt hSδ hVδ hZδ
        (hSρ.trans (hr_le.trans hρp_le))
        (hVρ.trans (hr_le.trans hρp_le))
    have hSV :
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (S - V)‖ ≤
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ := by
      have hrad := lowRadial_lip (I := I) (M := M) g hr0 T U
      have hmapSV :
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (S - V) =
            ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S -
              ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) V := by
        simpa only [ccToHsLin_apply] using
          map_sub (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) S V
      have hmapTU :
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U) =
            ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
              ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U := by
        simpa only [ccToHsLin_apply] using
          map_sub (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) T U
      rw [hmapSV, hmapTU]
      simpa only [S, V] using hrad
    have hbound :
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (S - V)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ :=
      mul_le_mul_of_nonneg_left hSV hC
    refine ⟨?_, ?_⟩
    · have hHi' :
          ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
              g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionFourthToSecondOrder (I := I) (M := M) -
            (lowCoreActionCoefficientsBackground (I := I) (M := M)
              g gB hr0 hδ0 hδ_le hreal' U).secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤
            C * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (S - V)‖ := by
        simpa only [lowCoreActionCoefficientsBackground, S, V] using hHi
      exact hHi'.trans hbound
    · have hLo' :
          ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
              g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionThirdToFirstOrder (I := I) (M := M) -
            (lowCoreActionCoefficientsBackground (I := I) (M := M)
              g gB hr0 hδ0 hδ_le hreal' U).secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤
            C * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (S - V)‖ := by
        simpa only [lowCoreActionCoefficientsBackground, S, V] using hLo
      exact hLo'.trans hbound
  have hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionFourthToSecondOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' U).secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ := fun T U => (hBoth T U).1
  have hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionThirdToFirstOrder (I := I) (M := M) -
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' U).secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M)
          g 2 (2 : ℝ) (T - U)‖ := fun T U => (hBoth T U).2
  have hHiLip : LipschitzWith ⟨C, hC⟩
      (lowerScaleSecondOrderActionFourthToSecondOrderBackground (I := I) (M := M)
        g gB hr0 hδ0 hδ_le hreal') := by
    simpa only [lowerScaleSecondOrderActionFourthToSecondOrderBackground] using
      lowBackground_ext_lip (I := I) (M := M)
        g gB hr0 hδ0 hδ_le hreal'
          (fun A => A.secondOrderActionFourthToSecondOrder (I := I) (M := M)) hC hHiPair
  have hLoLip : LipschitzWith ⟨C, hC⟩
      (lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
        g gB hr0 hδ0 hδ_le hreal') := by
    simpa only [lowerScaleSecondOrderActionThirdToFirstOrderBackground] using
      lowBackground_ext_lip (I := I) (M := M)
        g gB hr0 hδ0 hδ_le hreal'
          (fun A => A.secondOrderActionThirdToFirstOrder (I := I) (M := M)) hC hLoPair
  have hHiCore : ∀ T : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionFourthToSecondOrderBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) =
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionFourthToSecondOrder (I := I) (M := M) := by
    intro T
    simpa only [lowerScaleSecondOrderActionFourthToSecondOrderBackground] using
      lowBackground_ext_core (I := I) (M := M)
        g gB hr0 hδ0 hδ_le hreal'
          (fun A => A.secondOrderActionFourthToSecondOrder (I := I) (M := M)) hC hHiPair T
  have hLoCore : ∀ T : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) T) =
        (lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hr0 hδ0 hδ_le hreal' T).secondOrderActionThirdToFirstOrder (I := I) (M := M) := by
    intro T
    simpa only [lowerScaleSecondOrderActionThirdToFirstOrderBackground] using
      lowBackground_ext_core (I := I) (M := M)
        g gB hr0 hδ0 hδ_le hreal'
          (fun A => A.secondOrderActionThirdToFirstOrder (I := I) (M := M)) hC hLoPair T
  refine ⟨hHiLip, hLoLip, hHiCore, hLoCore, ?_⟩
  let J12 :=
    tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)
  let J34 :=
    tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num)
  let AHi := lowerScaleSecondOrderActionFourthToSecondOrderBackground (I := I) (M := M)
    g gB hr0 hδ0 hδ_le hreal'
  let ALo := lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
    g gB hr0 hδ0 hδ_le hreal'
  have hleft : Continuous (fun v => J12.comp (AHi v)) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (4 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk hHiLip.continuous)
  have hright : Continuous (fun v => (ALo v).comp J34) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (4 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (hLoLip.continuous.prodMk continuous_const)
  intro v
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  refine hdense.induction_on v (isClosed_eq hleft hright) ?_
  intro T
  rw [hHiCore T, hLoCore T]
  exact secondOrderAction_sobolev_extensions_commute (I := I) (M := M) hDim g
    (lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hr0 hδ0 hδ_le hreal' T)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Background/Time/Basic.lean ======
