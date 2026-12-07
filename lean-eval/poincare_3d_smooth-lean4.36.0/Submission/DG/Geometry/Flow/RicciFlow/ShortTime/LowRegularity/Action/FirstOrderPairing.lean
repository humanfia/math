-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/RicciTerms.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/LowerOrderTerms.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/RemainderDifferenceBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderPairing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.MetricDifference
import Submission.DG.Analysis.Estimates.ProductBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScaleSobolevExtensions
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.LinearTerms

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/RicciTerms.lean ======
section


noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis (sq_add_sq_le_sq_add_of_nonneg)
open DifferentialGeometry.Analysis.Spectral (ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccInputSlotSymm
  ccInputSlotSymm_sub ccSlotSwapField ccTensorToHs ccTensorToHs_smul covGrad_sub metricComparisonEndomorphismField permCoeff
  pureTrace pureTrace_toSection ricciConnectionDifferenceQuadraticTerm ricciConnectionDifferenceQuadraticKernel rsDomDomCongr slotExtend slotExtendIter slotExtend_sub)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_connectionDifferenceSection_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hpair⟩ :=
    connSec_sub_tame (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let B : ℝ → ℝ := fun R => C0 0 + C1 0 * R
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact add_nonneg (hC0 0 (by norm_num))
      (mul_nonneg (hC1 0 (by norm_num)) hR)
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  have hzeroSymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have h02 :
      covariantJetNormSq (I := I) (M := M) g 2
          (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • T by simp, covariantJetNormSq_smul]
    norm_num
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g -
            connectionDifferenceSection (I := I) g g) ≤
        (C0 0 * A + C1 0 * R + C1 0 * A * R) ^ 2 :=
    hpair gm g T (0 : SmoothCcTensor g 0 2) hT hzeroSymm
      htie hzeroTie hδ_le hδ0 hδT hδ_le hδ0 hδZ
      0 A R A (by norm_num) hA hR hA h02 hT3
      (by simpa only [sub_zero] using hT2)
      (by simpa only [sub_zero] using hT3)
  rw [connectionDifferenceSection_self (I := I) (M := M) g, sub_zero] at hraw
  have hc0 : 0 ≤ C0 0 := hC0 0 (by norm_num)
  have hc1 : 0 ≤ C1 0 := hC1 0 (by norm_num)
  have hold : 0 ≤ C0 0 * A + C1 0 * R + C1 0 * A * R :=
    add_nonneg (add_nonneg (mul_nonneg hc0 hA) (mul_nonneg hc1 hR))
      (mul_nonneg (mul_nonneg hc1 hA) hR)
  have hlin :
      C0 0 * A + C1 0 * R + C1 0 * A * R ≤
        B R * (1 + A) := by
    dsimp only [B]
    nlinarith only [mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 1),
      mul_nonneg hc1 hR]
  exact hraw.trans (pow_le_pow_left₀ hold hlin 2)

private theorem exists_connectionDifferenceSection_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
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
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hpair⟩ :=
    connSec_sub_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B : ℝ → ℝ := fun R => C0 R + C1 R
  refine ⟨B, fun R hR => add_nonneg (hC0 R hR) (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hraw := hpair gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hc0 := hC0 R hR
  have hc1 := hC1 R hR
  have hold : 0 ≤ C0 R * D3 + C1 R * D2 + C1 R * A * D2 :=
    add_nonneg (add_nonneg (mul_nonneg hc0 hD3) (mul_nonneg hc1 hD2))
      (mul_nonneg (mul_nonneg hc1 hA) hD2)
  have hlin :
      C0 R * D3 + C1 R * D2 + C1 R * A * D2 ≤
        B R * (D3 + D2 + A * D2) := by
    dsimp only [B]
    nlinarith only [mul_nonneg hc0 hD2,
      mul_nonneg hc0 (mul_nonneg hA hD2),
      mul_nonneg hc1 hD3]
  exact hraw.trans (pow_le_pow_left₀ hold hlin 2)

private theorem exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ := exists_connectionDifferenceSection_covariantJetNormSq_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  have hs := hsec gm T hT htie hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gm,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (connectionDifferenceSection (I := I) gm g)) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _
    _ = 3 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) := by rw [hDim]; norm_num
    _ ≤ 3 * (C R * (1 + A)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ (B R * (1 + A)) ^ 2 := by
      simp only [B]
      nlinarith only [sq_nonneg (C R * (1 + A))]

private theorem exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gm) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ := exists_connectionDifferenceSection_covariantJetNormSq_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  have hs := hsec gm T hT htie hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gm,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 2 3
          (slotExtend (I := I) (M := M) g 1 2
            (connectionDifferenceSection (I := I) gm g))) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 2
            (connectionDifferenceSection (I := I) gm g)) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 3 _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceSection (I := I) gm g)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (Nat.cast_nonneg _)
    _ = 9 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) := by
      rw [hDim]
      ring
    _ ≤ 9 * (C R * (1 + A)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (B R * (1 + A)) ^ 2 := by simp only [B]; ring

private theorem exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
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
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT -
            connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ :=
    exists_connectionDifferenceSection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hs := hsec gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gT,
    connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gU,
    ← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g,
    ← slotExtend_sub]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g)) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _
    _ = 3 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) := by rw [hDim]; norm_num
    _ ≤ 3 * (C R * (D3 + D2 + A * D2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ (B R * (D3 + D2 + A * D2)) ^ 2 := by
      simp only [B]
      nlinarith only [sq_nonneg (C R * (D3 + D2 + A * D2))]

private theorem exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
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
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gT -
            connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ :=
    exists_connectionDifferenceSection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hs := hsec gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gT,
    connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gU,
    ← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g,
    ← slotExtend_sub, ← slotExtend_sub]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 2 3
          (slotExtend (I := I) (M := M) g 1 2
            (connectionDifferenceSection (I := I) gT g -
              connectionDifferenceSection (I := I) gU g))) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 2
            (connectionDifferenceSection (I := I) gT g -
              connectionDifferenceSection (I := I) gU g)) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 3 _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceSection (I := I) gT g -
              connectionDifferenceSection (I := I) gU g)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (Nat.cast_nonneg _)
    _ = 9 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) := by
      rw [hDim]
      ring
    _ ≤ 9 * (C R * (D3 + D2 + A * D2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (B R * (D3 + D2 + A * D2)) ^ 2 := by
      simp only [B]
      ring

private def ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_swapBlocks : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_cycleZeroThreeTwo : Equiv.Perm (Fin 4) :=
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_cycleZeroOneTwo : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_swapZeroTwo : Equiv.Perm (Fin 4) :=
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_swapZeroOne : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_rotateInputs : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

private noncomputable def ricciQuadraticConnectionInner
    (g gm : SmoothRiemannianMetric I M) (ρ : Equiv.Perm (Fin 3)) :
    SmoothCcTensor g 2 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 3 3
    (permCoeff (I := I) (M := M) g ρ)
    (connectionDifferenceContrInsertionInnerField (I := I) g gm)

private noncomputable def ricciQuadraticConnectionBlock
    (g gm : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
    (Z : SmoothCcTensor g 2 3) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 4
    (permCoeff (I := I) (M := M) g pm)
    (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (connectionDifferenceContravariantInsertionField (I := I) g gm) Z)

private noncomputable def ricciQuadraticConnectionBlockSum
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
          (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne) +
        reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapBlocks
            (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne))
          innerCoreInPerm10 +
        ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
          (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs) +
        reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
            (connectionDifferenceContrInsertionInnerField (I := I) g gm))
          innerCoreInPerm10 +
        ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneTwo
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) +
        reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroTwo
            (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs))
          innerCoreInPerm10

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ricciQuadraticConnectionKernel_eq_block_sum (g gm : SmoothRiemannianMetric I M) :
    ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm =
      ricciQuadraticConnectionBlockSum (I := I) (M := M) g gm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  unfold ricciConnectionDifferenceQuadraticKernel ricciQuadraticConnectionBlockSum
  rfl

private noncomputable def ricciQuadraticConnectionJetCap
    (g : SmoothRiemannianMetric I M) : ℝ :=
  covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciQuadraticConnectionJetCap_nonneg (g : SmoothRiemannianMetric I M) :
    0 ≤ ricciQuadraticConnectionJetCap (I := I) (M := M) g := by
  unfold ricciQuadraticConnectionJetCap
  have h1 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo)
  have h2 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks)
  have h3 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo)
  have h4 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo)
  have h5 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo)
  have h6 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo)
  have h7 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne)
  have h8 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)
  linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_permCoeff_four_le_ricciQuadraticConnectionJetCap
    (g : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
    (hpm : pm = ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapBlocks ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroThreeTwo ∨
      pm = ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapZeroTwo) :
    covariantJetNormSq (I := I) (M := M) g 2
        (permCoeff (I := I) (M := M) g pm) ≤
      ricciQuadraticConnectionJetCap (I := I) (M := M) g := by
  have h1 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo)
  have h2 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks)
  have h3 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo)
  have h4 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo)
  have h5 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo)
  have h6 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo)
  have h7 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne)
  have h8 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)
  unfold ricciQuadraticConnectionJetCap
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap
    (g : SmoothRiemannianMetric I M) (ρ : Equiv.Perm (Fin 3))
    (hρ : ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) :
    covariantJetNormSq (I := I) (M := M) g 2
        (permCoeff (I := I) (M := M) g ρ) ≤
      ricciQuadraticConnectionJetCap (I := I) (M := M) g := by
  have h1 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo)
  have h2 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks)
  have h3 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo)
  have h4 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo)
  have h5 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo)
  have h6 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo)
  have h7 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne)
  have h8 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)
  unfold ricciQuadraticConnectionJetCap
  rcases hρ with rfl | rfl <;> linarith

private theorem exists_ricciQuadraticConnectionBlock_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
        (Z : SmoothCcTensor g 2 3),
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciQuadraticConnectionBlock (I := I) (M := M) g gm pm Z) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceContravariantInsertionField (I := I) g gm) *
              covariantJetNormSq (I := I) (M := M) g 2 Z)) := by
  obtain ⟨C₄, hC₄, h₄⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 4
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 4
  refine ⟨C₄ * C₃, mul_nonneg hC₄ hC₃, ?_⟩
  intro gm pm Z
  change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
        (permCoeff (I := I) (M := M) g pm)
        (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
          (connectionDifferenceContravariantInsertionField (I := I) g gm) Z)) ≤ _
  refine (h₄ _ _).trans ?_
  have hz := h₃ (connectionDifferenceContravariantInsertionField (I := I) g gm) Z
  exact (mul_le_mul_of_nonneg_left hz
    (mul_nonneg hC₄
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (permCoeff (I := I) (M := M) g pm)))).trans_eq (by ring)

private theorem exists_ricciQuadraticConnectionBlock_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
        (ZT ZU : SmoothCcTensor g 2 3),
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciQuadraticConnectionBlock (I := I) (M := M) g gT pm ZT -
              ricciQuadraticConnectionBlock (I := I) (M := M) g gU pm ZU) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceContravariantInsertionField (I := I) g gT -
                  connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 ZT +
              covariantJetNormSq (I := I) (M := M) g 2
                  (connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU))) := by
  obtain ⟨C₄, hC₄, h₄⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 4
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 4
  refine ⟨2 * C₄ * C₃, by positivity, ?_⟩
  intro gT gU pm ZT ZU
  let OT := connectionDifferenceContravariantInsertionField (I := I) g gT
  let OU := connectionDifferenceContravariantInsertionField (I := I) g gU
  let X := ccOperatorFieldComp (I := I) (M := M) g 2 3 4 (OT - OU) ZT
  let Y := ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OU (ZT - ZU)
  have hinner :
      ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OT ZT -
          ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OU ZU =
        X + Y := by
    simp only [X, Y, OT, OU, operatorFieldComposition_sub_left, operatorFieldComposition_sub_right]
    module
  have hsub :
      ricciQuadraticConnectionBlock (I := I) (M := M) g gT pm ZT -
          ricciQuadraticConnectionBlock (I := I) (M := M) g gU pm ZU =
        ccOperatorFieldComp (I := I) (M := M) g 2 4 4
          (permCoeff (I := I) (M := M) g pm) (X + Y) := by
    change
      ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g pm)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OT ZT) -
          ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g pm)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OU ZU) =
        _
    rw [← operatorFieldComposition_sub_right, hinner]
  have hx :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        C₃ * (covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) *
          covariantJetNormSq (I := I) (M := M) g 2 ZT) := by
    simpa only [X, mul_assoc] using h₃ (OT - OU) ZT
  have hy :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        C₃ * (covariantJetNormSq (I := I) (M := M) g 2 OU *
          covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU)) := by
    simpa only [Y, mul_assoc] using h₃ OU (ZT - ZU)
  have hxy :
      covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * C₃ *
          (covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) *
              covariantJetNormSq (I := I) (M := M) g 2 ZT +
            covariantJetNormSq (I := I) (M := M) g 2 OU *
              covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU)) := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y).trans ?_
    linarith
  rw [hsub]
  refine (h₄ _ _).trans ?_
  have hp0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g pm)
  exact (mul_le_mul_of_nonneg_left hxy (mul_nonneg hC₄ hp0)).trans_eq
    (by simp only [OT, OU]; ring)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem covariantJetNormSq_ricciQuadraticConnectionKernel_sum_le
    (g : SmoothRiemannianMetric I M)
    (Y0 Y1 Y2 Y3 Y4 Y5 : SmoothCcTensor g 2 4)
    (Q : ℝ)
    (h0 : covariantJetNormSq (I := I) (M := M) g 2 Y0 ≤ Q)
    (h1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Q)
    (h2 : covariantJetNormSq (I := I) (M := M) g 2 Y2 ≤ Q)
    (h3 : covariantJetNormSq (I := I) (M := M) g 2 Y3 ≤ Q)
    (h4 : covariantJetNormSq (I := I) (M := M) g 2 Y4 ≤ Q)
    (h5 : covariantJetNormSq (I := I) (M := M) g 2 Y5 ≤ Q) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Y0 + Y1 + Y2 + Y3 + Y4 + Y5) ≤ 94 * Q := by
  have h01 :
      covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1) ≤ 4 * Q :=
    (covariantJetNormSq_add_le (I := I) (M := M) g 2 Y0 Y1).trans (by linarith)
  have h012 :
      covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1 + Y2) ≤ 10 * Q :=
    (covariantJetNormSq_add_le (I := I) (M := M) g 2 (Y0 + Y1) Y2).trans
      (by linarith)
  have h0123 :
      covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1 + Y2 + Y3) ≤ 22 * Q :=
    (covariantJetNormSq_add_le (I := I) (M := M) g 2 (Y0 + Y1 + Y2) Y3).trans
      (by linarith)
  have h01234 :
      covariantJetNormSq (I := I) (M := M) g 2
          (Y0 + Y1 + Y2 + Y3 + Y4) ≤ 46 * Q :=
    (covariantJetNormSq_add_le (I := I) (M := M) g 2 (Y0 + Y1 + Y2 + Y3) Y4).trans
      (by linarith)
  exact
    (covariantJetNormSq_add_le (I := I) (M := M) g 2
      (Y0 + Y1 + Y2 + Y3 + Y4) Y5).trans (by linarith)

private theorem exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm) ≤
        (B R * (1 + A) ^ 2) ^ 2 := by
  obtain ⟨Cb, hCb, hblk⟩ :=
    exists_ricciQuadraticConnectionBlock_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Ci, hCi, hinnApp⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 3
  obtain ⟨Bo, hBo, hout⟩ :=
    exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bi, hBi, hinn⟩ :=
    exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  let P : ℝ := ricciQuadraticConnectionJetCap (I := I) (M := M) g
  let KZ : ℝ → ℝ := fun R => (1 + Ci * P) * Bi R ^ 2
  let L : ℝ → ℝ := fun R => 94 * Cb * P * (Bo R ^ 2 * KZ R)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hP : 0 ≤ P := ricciQuadraticConnectionJetCap_nonneg (I := I) (M := M) g
  have hKZ : ∀ R : ℝ, 0 ≤ R → 0 ≤ KZ R := by
    intro R hR
    exact mul_nonneg
      (add_nonneg (by norm_num) (mul_nonneg hCi hP))
      (sq_nonneg (Bi R))
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCb) hP)
      (mul_nonneg (sq_nonneg (Bo R)) (hKZ R hR))
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  let S : ℝ := (1 + A) ^ 2
  let Q : ℝ := Cb * (P * ((Bo R ^ 2 * S) * (KZ R * S)))
  have hS : 0 ≤ S := sq_nonneg _
  have hO :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gm) ≤
        Bo R ^ 2 * S := by
    calc
      _ ≤ (Bo R * (1 + A)) ^ 2 :=
        hout gm T hT htie hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3
      _ = Bo R ^ 2 * S := by simp only [S]; ring
  have hI :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
        Bi R ^ 2 * S := by
    calc
      _ ≤ (Bi R * (1 + A)) ^ 2 :=
        hinn gm T hT htie hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3
      _ = Bi R ^ 2 * S := by simp only [S]; ring
  have hZdir :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
        KZ R * S := by
    refine hI.trans ?_
    simp only [KZ]
    have hcp : 0 ≤ Ci * P := mul_nonneg hCi hP
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    nlinarith only [hcp, hz]
  have hZinn : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionInner (I := I) (M := M) g gm ρ) ≤
        KZ R * S := by
    intro ρ hρ
    have hpρ := covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g ρ hρ
    have hraw := hinnApp
      (permCoeff (I := I) (M := M) g ρ)
      (connectionDifferenceContrInsertionInnerField (I := I) g gm)
    change covariantJetNormSq (I := I) (M := M) g 2
        (ricciQuadraticConnectionInner (I := I) (M := M) g gm ρ) ≤ _ at hraw ⊢
    refine hraw.trans ?_
    have hmul :
        Ci * covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g ρ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
          Ci * P * (Bi R ^ 2 * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpρ hCi) hI
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCi hP)
    refine hmul.trans ?_
    simp only [KZ]
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    nlinarith only [mul_nonneg hCi hP, hz]
  have hQ : 0 ≤ Q := by
    exact mul_nonneg hCb
      (mul_nonneg hP
        (mul_nonneg
          (mul_nonneg (sq_nonneg _) hS)
          (mul_nonneg (hKZ R hR) hS)))
  have hblkQ : ∀ (pm : Equiv.Perm (Fin 4)),
      (pm = ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapBlocks ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroThreeTwo ∨
        pm = ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapZeroTwo) →
      ∀ Z : SmoothCcTensor g 2 3,
      covariantJetNormSq (I := I) (M := M) g 2 Z ≤ KZ R * S →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm pm Z) ≤ Q := by
    intro pm hpm Z hZ
    have hp := covariantJetNormSq_permCoeff_four_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g pm hpm
    refine (hblk gm pm Z).trans ?_
    have hprod :
        covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContravariantInsertionField (I := I) g gm) *
            covariantJetNormSq (I := I) (M := M) g 2 Z ≤
          (Bo R ^ 2 * S) * (KZ R * S) :=
      mul_le_mul hO hZ
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g Z)
        (mul_nonneg (sq_nonneg _) hS)
    have hmid :
        covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceContravariantInsertionField (I := I) g gm) *
              covariantJetNormSq (I := I) (M := M) g 2 Z) ≤
          P * ((Bo R ^ 2 * S) * (KZ R * S)) :=
      mul_le_mul hp hprod
        (mul_nonneg
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g Z))
        hP
    simpa only [Q] using mul_le_mul_of_nonneg_left hmid hCb
  have hx0 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo (Or.inl rfl) _
    (hZinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx1 := hblkQ ricciQuadraticConnectionPermutation_swapBlocks (Or.inr (Or.inl rfl)) _
    (hZinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx2 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeTwo (Or.inr (Or.inr (Or.inl rfl))) _
    (hZinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  have hx3 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ hZdir
  have hx4 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ hZdir
  have hx5 := hblkQ ricciQuadraticConnectionPermutation_swapZeroTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _
    (hZinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  rw [ricciQuadraticConnectionKernel_eq_block_sum (I := I) (M := M) g gm]
  unfold ricciQuadraticConnectionBlockSum
  set Y0 := ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne)
  set Y1 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapBlocks
      (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne))
    innerCoreInPerm10
  set Y2 := ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs)
  set Y3 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
      (connectionDifferenceContrInsertionInnerField (I := I) g gm))
    innerCoreInPerm10
  set Y4 := ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (connectionDifferenceContrInsertionInnerField (I := I) g gm)
  set Y5 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroTwo
      (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs))
    innerCoreInPerm10
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Q := by
    rw [show Y1 = reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapBlocks
        (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne))
      innerCoreInPerm10 by rfl,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx1
  have hY3 : covariantJetNormSq (I := I) (M := M) g 2 Y3 ≤ Q := by
    rw [show Y3 = reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
        (connectionDifferenceContrInsertionInnerField (I := I) g gm))
      innerCoreInPerm10 by rfl,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx3
  have hY5 : covariantJetNormSq (I := I) (M := M) g 2 Y5 ≤ Q := by
    rw [show Y5 = reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroTwo
        (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs))
      innerCoreInPerm10 by rfl,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx5
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2
          (Y0 + Y1 + Y2 + Y3 + Y4 + Y5) ≤ 94 * Q :=
    covariantJetNormSq_ricciQuadraticConnectionKernel_sum_le (I := I) (M := M) g Y0 Y1 Y2 Y3 Y4 Y5
      Q hx0 hY1 hx2 hY3 hx4 hY5
  refine hsum.trans (le_of_eq ?_)
  have hBsq : B R ^ 2 = L R := by
    simpa only [B] using Real.sq_sqrt (hL R hR)
  simp only [Q, S]
  rw [mul_pow, hBsq]
  ring

private theorem exists_ricciQuadraticConnectionKernel_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gT -
            ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gU) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨Cb, hCb, hblk⟩ :=
    exists_ricciQuadraticConnectionBlock_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Ci, hCi, hinnApp⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 3
  obtain ⟨Bo, hBo, houtB⟩ :=
    exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bi, hBi, hinnB⟩ :=
    exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bod, hBod, houtD⟩ :=
    exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bid, hBid, hinnD⟩ :=
    exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let P : ℝ := ricciQuadraticConnectionJetCap (I := I) (M := M) g
  let KZ : ℝ → ℝ := fun R => (1 + Ci * P) * Bi R ^ 2
  let KD : ℝ → ℝ := fun R => (1 + Ci * P) * Bid R ^ 2
  let L : ℝ → ℝ := fun R =>
    94 * Cb * P * (Bod R ^ 2 * KZ R + Bo R ^ 2 * KD R)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hP : 0 ≤ P := ricciQuadraticConnectionJetCap_nonneg (I := I) (M := M) g
  have hfac : 0 ≤ 1 + Ci * P :=
    add_nonneg (by norm_num) (mul_nonneg hCi hP)
  have hKZ : ∀ R : ℝ, 0 ≤ KZ R :=
    fun R => mul_nonneg hfac (sq_nonneg _)
  have hKD : ∀ R : ℝ, 0 ≤ KD R :=
    fun R => mul_nonneg hfac (sq_nonneg _)
  have hL : ∀ R : ℝ, 0 ≤ L R := by
    intro R
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCb) hP)
      (add_nonneg
        (mul_nonneg (sq_nonneg _) (hKZ R))
        (mul_nonneg (sq_nonneg _) (hKD R)))
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  let S : ℝ := (1 + A) ^ 2
  let D : ℝ := (D3 + D2 + A * D2) ^ 2
  let Q : ℝ := Cb * (P *
    ((Bod R ^ 2 * D) * (KZ R * S) +
      (Bo R ^ 2 * S) * (KD R * D)))
  have hS : 0 ≤ S := sq_nonneg _
  have hD : 0 ≤ D := sq_nonneg _
  have hOTU :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gT -
            connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        Bod R ^ 2 * D := by
    calc
      _ ≤ (Bod R * (D3 + D2 + A * D2)) ^ 2 :=
        houtD gT gU T U hT hU hTtie hUtie
          hδ_le hδ0 hδT hδ_le hδ0 hδU
          R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
      _ = Bod R ^ 2 * D := by simp only [D]; ring
  have hOU :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        Bo R ^ 2 * S := by
    calc
      _ ≤ (Bo R * (1 + A)) ^ 2 :=
        houtB gU U hU hUtie hδ_le hδ0 hδU hδZ
          R A hR hA hU2 hU3
      _ = Bo R ^ 2 * S := by simp only [S]; ring
  have hIT :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT) ≤
        Bi R ^ 2 * S := by
    calc
      _ ≤ (Bi R * (1 + A)) ^ 2 :=
        hinnB gT T hT hTtie hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3
      _ = Bi R ^ 2 * S := by simp only [S]; ring
  have hITU :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT -
            connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
        Bid R ^ 2 * D := by
    calc
      _ ≤ (Bid R * (D3 + D2 + A * D2)) ^ 2 :=
        hinnD gT gU T U hT hU hTtie hUtie
          hδ_le hδ0 hδT hδ_le hδ0 hδU
          R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
      _ = Bid R ^ 2 * D := by simp only [D]; ring
  have hZTdir :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT) ≤
        KZ R * S := by
    refine hIT.trans ?_
    simp only [KZ]
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    calc
      Bi R ^ 2 * S = 1 * (Bi R ^ 2 * S) := (one_mul _).symm
      _ ≤ (1 + Ci * P) * (Bi R ^ 2 * S) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hCi hP)) hz
      _ = (1 + Ci * P) * Bi R ^ 2 * S := by ring
  have hZDdir :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT -
            connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
        KD R * D := by
    refine hITU.trans ?_
    simp only [KD]
    have hz : 0 ≤ Bid R ^ 2 * D :=
      mul_nonneg (sq_nonneg _) hD
    calc
      Bid R ^ 2 * D = 1 * (Bid R ^ 2 * D) := (one_mul _).symm
      _ ≤ (1 + Ci * P) * (Bid R ^ 2 * D) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hCi hP)) hz
      _ = (1 + Ci * P) * Bid R ^ 2 * D := by ring
  have hZTinn : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ) ≤
        KZ R * S := by
    intro ρ hρ
    have hpρ := covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g ρ hρ
    have hraw := hinnApp
      (permCoeff (I := I) (M := M) g ρ)
      (connectionDifferenceContrInsertionInnerField (I := I) g gT)
    change covariantJetNormSq (I := I) (M := M) g 2
        (ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ) ≤ _ at hraw ⊢
    refine hraw.trans ?_
    have hmul :
        Ci * covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g ρ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContrInsertionInnerField (I := I) g gT) ≤
          Ci * P * (Bi R ^ 2 * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpρ hCi) hIT
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCi hP)
    refine hmul.trans ?_
    simp only [KZ]
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    calc
      Ci * P * (Bi R ^ 2 * S) ≤ (1 + Ci * P) * (Bi R ^ 2 * S) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) hz
      _ = (1 + Ci * P) * Bi R ^ 2 * S := by ring
  have hZDinn : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ -
            ricciQuadraticConnectionInner (I := I) (M := M) g gU ρ) ≤
        KD R * D := by
    intro ρ hρ
    have hpρ := covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g ρ hρ
    have heq :
        ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ -
            ricciQuadraticConnectionInner (I := I) (M := M) g gU ρ =
          ccOperatorFieldComp (I := I) (M := M) g 2 3 3
            (permCoeff (I := I) (M := M) g ρ)
            (connectionDifferenceContrInsertionInnerField (I := I) g gT -
              connectionDifferenceContrInsertionInnerField (I := I) g gU) := by
      simp only [ricciQuadraticConnectionInner]
      rw [operatorFieldComposition_sub_right]
    rw [heq]
    refine (hinnApp _ _).trans ?_
    have hmul :
        Ci * covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g ρ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContrInsertionInnerField (I := I) g gT -
                connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
          Ci * P * (Bid R ^ 2 * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpρ hCi) hITU
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCi hP)
    refine hmul.trans ?_
    simp only [KD]
    have hz : 0 ≤ Bid R ^ 2 * D :=
      mul_nonneg (sq_nonneg _) hD
    calc
      Ci * P * (Bid R ^ 2 * D) ≤ (1 + Ci * P) * (Bid R ^ 2 * D) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) hz
      _ = (1 + Ci * P) * Bid R ^ 2 * D := by ring
  have hQ : 0 ≤ Q := by
    exact mul_nonneg hCb
      (mul_nonneg hP
        (add_nonneg
          (mul_nonneg
            (mul_nonneg (sq_nonneg _) hD)
            (mul_nonneg (hKZ R) hS))
          (mul_nonneg
            (mul_nonneg (sq_nonneg _) hS)
            (mul_nonneg (hKD R) hD))))
  have hblkQ : ∀ (pm : Equiv.Perm (Fin 4)),
      (pm = ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapBlocks ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroThreeTwo ∨
        pm = ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapZeroTwo) →
      ∀ ZT ZU : SmoothCcTensor g 2 3,
      covariantJetNormSq (I := I) (M := M) g 2 ZT ≤ KZ R * S →
      covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU) ≤ KD R * D →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT pm ZT -
            ricciQuadraticConnectionBlock (I := I) (M := M) g gU pm ZU) ≤ Q := by
    intro pm hpm ZT ZU hZT hZD
    have hp := covariantJetNormSq_permCoeff_four_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g pm hpm
    refine (hblk gT gU pm ZT ZU).trans ?_
    have hprod1 :
        covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContravariantInsertionField (I := I) g gT -
                connectionDifferenceContravariantInsertionField (I := I) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2 ZT ≤
          (Bod R ^ 2 * D) * (KZ R * S) :=
      mul_le_mul hOTU hZT
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ZT)
        (mul_nonneg (sq_nonneg _) hD)
    have hprod2 :
        covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContravariantInsertionField (I := I) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU) ≤
          (Bo R ^ 2 * S) * (KD R * D) :=
      mul_le_mul hOU hZD
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ZT - ZU))
        (mul_nonneg (sq_nonneg _) hS)
    have hsum :
        covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceContravariantInsertionField (I := I) g gT -
                  connectionDifferenceContravariantInsertionField (I := I) g gU) *
              covariantJetNormSq (I := I) (M := M) g 2 ZT +
            covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceContravariantInsertionField (I := I) g gU) *
              covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU) ≤
          (Bod R ^ 2 * D) * (KZ R * S) +
            (Bo R ^ 2 * S) * (KD R * D) :=
      add_le_add hprod1 hprod2
    have hmid :
        covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceContravariantInsertionField (I := I) g gT -
                  connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 ZT +
              covariantJetNormSq (I := I) (M := M) g 2
                  (connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU)) ≤
          P * ((Bod R ^ 2 * D) * (KZ R * S) +
            (Bo R ^ 2 * S) * (KD R * D)) :=
      mul_le_mul hp hsum
        (add_nonneg
          (mul_nonneg
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ZT))
          (mul_nonneg
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ZT - ZU))))
        hP
    simpa only [Q] using mul_le_mul_of_nonneg_left hmid hCb
  have hx0 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo (Or.inl rfl) _ _
    (hZTinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
    (hZDinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx1 := hblkQ ricciQuadraticConnectionPermutation_swapBlocks (Or.inr (Or.inl rfl)) _ _
    (hZTinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
    (hZDinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx2 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeTwo (Or.inr (Or.inr (Or.inl rfl))) _ _
    (hZTinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
    (hZDinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  have hx3 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ _
    hZTdir hZDdir
  have hx4 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ _
    hZTdir hZDdir
  have hx5 := hblkQ ricciQuadraticConnectionPermutation_swapZeroTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _ _
    (hZTinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
    (hZDinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  rw [ricciQuadraticConnectionKernel_eq_block_sum (I := I) (M := M) g gT,
    ricciQuadraticConnectionKernel_eq_block_sum (I := I) (M := M) g gU]
  unfold ricciQuadraticConnectionBlockSum
  let Y0 := ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroOne)
  let Y1 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapBlocks
      (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroOne))
    innerCoreInPerm10
  let Y2 := ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_rotateInputs)
  let Y3 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
      (connectionDifferenceContrInsertionInnerField (I := I) g gT))
    innerCoreInPerm10
  let Y4 := ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (connectionDifferenceContrInsertionInnerField (I := I) g gT)
  let Y5 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroTwo
      (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_rotateInputs))
    innerCoreInPerm10
  let Z0 := ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroOne)
  let Z1 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapBlocks
      (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroOne))
    innerCoreInPerm10
  let Z2 := ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_rotateInputs)
  let Z3 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
      (connectionDifferenceContrInsertionInnerField (I := I) g gU))
    innerCoreInPerm10
  let Z4 := ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (connectionDifferenceContrInsertionInnerField (I := I) g gU)
  let Z5 := reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroTwo
      (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_rotateInputs))
    innerCoreInPerm10
  change covariantJetNormSq (I := I) (M := M) g 2
      ((Y0 + Y1 + Y2 + Y3 + Y4 + Y5) -
        (Z0 + Z1 + Z2 + Z3 + Z4 + Z5)) ≤ _
  have hsplit :
      (Y0 + Y1 + Y2 + Y3 + Y4 + Y5) -
          (Z0 + Z1 + Z2 + Z3 + Z4 + Z5) =
        (Y0 - Z0) + (Y1 - Z1) + (Y2 - Z2) +
          (Y3 - Z3) + (Y4 - Z4) + (Y5 - Z5) := by
    module
  rw [hsplit]
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2 (Y1 - Z1) ≤ Q := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapBlocks
            (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroOne))
          innerCoreInPerm10 -
        reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapBlocks
            (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroOne))
          innerCoreInPerm10) ≤ Q
    rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx1
  have hY3 : covariantJetNormSq (I := I) (M := M) g 2 (Y3 - Z3) ≤ Q := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
            (connectionDifferenceContrInsertionInnerField (I := I) g gT))
          innerCoreInPerm10 -
        reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
            (connectionDifferenceContrInsertionInnerField (I := I) g gU))
          innerCoreInPerm10) ≤ Q
    rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx3
  have hY5 : covariantJetNormSq (I := I) (M := M) g 2 (Y5 - Z5) ≤ Q := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroTwo
            (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_rotateInputs))
          innerCoreInPerm10 -
        reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroTwo
            (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_rotateInputs))
          innerCoreInPerm10) ≤ Q
    rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx5
  have hsum :=
    covariantJetNormSq_ricciQuadraticConnectionKernel_sum_le (I := I) (M := M) g
      (Y0 - Z0) (Y1 - Z1) (Y2 - Z2)
      (Y3 - Z3) (Y4 - Z4) (Y5 - Z5)
      Q hx0 hY1 hx2 hY3 hx4 hY5
  refine hsum.trans (le_of_eq ?_)
  have hBsq : B R ^ 2 = L R := by
    simpa only [B] using Real.sq_sqrt (hL R)
  simp only [Q, S, D]
  rw [mul_pow, mul_pow, hBsq]
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
private theorem cometricDoubleTraceCoefficient_eq_pureTrace
    (g gm : SmoothRiemannianMetric I M) :
    cometricDoubleTraceCoefficient (I := I) (M := M) g gm =
      pureTrace (I := I) (M := M) g gm 2 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [cometricDoubleTraceCoefficient_toSection, pureTrace_toSection]

omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_ricciFourTrace_reindexCombination_le
    (g : SmoothRiemannianMetric I M) (F : SmoothCcTensor g 4 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (((1 : ℝ) / 2) •
          (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F
                fourTraceArgPerm0231 +
            reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F
                fourTraceArgPerm0321 -
            F -
            reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F
                fourTraceArgPerm2301)) ≤
      22 * covariantJetNormSq (I := I) (M := M) g 2 F := by
  have h0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have h1 := covariantJetNormSq_add_le (I := I) (M := M) g 2
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm0231)
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm0321)
  have h2 := covariantJetNormSq_sub_le (I := I) (M := M) g 2
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm0231 +
      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm0321) F
  have h3 := covariantJetNormSq_sub_le (I := I) (M := M) g 2
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm0231 +
        reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm0321 - F)
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 F fourTraceArgPerm2301)
  rw [covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_reindexCoefficientInputSlots] at h1
  rw [covariantJetNormSq_reindexCoefficientInputSlots] at h3
  rw [covariantJetNormSq_smul]
  norm_num at h1 h2 h3 ⊢
  linarith

private theorem exists_ricciCometricFourTraceCastG0_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciCometricFourTraceCastG0 (I := I) g gT) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hbdd⟩ :=
    RicciDeTurckLowOrder.trace_two_sobolev_two_bound (I := I) (M := M) hDim g
  let L : ℝ := 22 * C ^ 2
  let B : ℝ := Real.sqrt L
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (sq_nonneg C)
  refine ⟨ρ, B, hρ, Real.sqrt_nonneg _, ?_⟩
  intro T gT htie hTn
  have hF : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoubleTraceCoefficient (I := I) (M := M) g gT) ≤ C ^ 2 := by
    rw [cometricDoubleTraceCoefficient_eq_pureTrace]
    exact hbdd T gT htie hTn
  rw [ricciCometricFourTraceCastG0_eq_reindex_combination
    (I := I) (M := M) g gT]
  refine (covariantJetNormSq_ricciFourTrace_reindexCombination_le (I := I) (M := M) g _).trans ?_
  rw [show B ^ 2 = L by simpa only [B] using Real.sq_sqrt hL]
  simp only [L]
  exact mul_le_mul_of_nonneg_left hF (by norm_num)

private theorem exists_ricciCometricFourTraceCastG0_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g U y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciCometricFourTraceCastG0 (I := I) g gT -
              ricciCometricFourTraceCastG0 (I := I) g gU) ≤
          (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C0, hρ, hC0, hlip⟩ :=
    RicciDeTurckLowOrder.trace2_pair_h2 (I := I) (M := M) hDim g
  let L : ℝ := 22 * C0 ^ 2
  let C : ℝ := Real.sqrt L
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (sq_nonneg C0)
  refine ⟨ρ, C, hρ, Real.sqrt_nonneg _, ?_⟩
  intro T U gT gU hTtie hUtie hTn hUn
  have hF : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoubleTraceCoefficient (I := I) (M := M) g gT -
        cometricDoubleTraceCoefficient (I := I) (M := M) g gU) ≤
      (C0 * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (T - U)‖) ^ 2 := by
    rw [cometricDoubleTraceCoefficient_eq_pureTrace, cometricDoubleTraceCoefficient_eq_pureTrace]
    exact hlip T U gT gU hTtie hUtie hTn hUn
  have heq :
      ricciCometricFourTraceCastG0 (I := I) g gT -
          ricciCometricFourTraceCastG0 (I := I) g gU =
        ((1 : ℝ) / 2) •
          (reindexCoefficientInputSlots (I := I) (M := M) g 4 2
                (cometricDoubleTraceCoefficient (I := I) (M := M) g gT -
                  cometricDoubleTraceCoefficient (I := I) (M := M) g gU)
                fourTraceArgPerm0231 +
            reindexCoefficientInputSlots (I := I) (M := M) g 4 2
                (cometricDoubleTraceCoefficient (I := I) (M := M) g gT -
                  cometricDoubleTraceCoefficient (I := I) (M := M) g gU)
                fourTraceArgPerm0321 -
            (cometricDoubleTraceCoefficient (I := I) (M := M) g gT -
              cometricDoubleTraceCoefficient (I := I) (M := M) g gU) -
            reindexCoefficientInputSlots (I := I) (M := M) g 4 2
                (cometricDoubleTraceCoefficient (I := I) (M := M) g gT -
                  cometricDoubleTraceCoefficient (I := I) (M := M) g gU)
                fourTraceArgPerm2301) := by
    rw [ricciCometricFourTraceCastG0_eq_reindex_combination
        (I := I) (M := M) g gT,
      ricciCometricFourTraceCastG0_eq_reindex_combination
        (I := I) (M := M) g gU,
      reindexCoefficientInputSlots_sub, reindexCoefficientInputSlots_sub, reindexCoefficientInputSlots_sub]
    module
  rw [heq]
  refine (covariantJetNormSq_ricciFourTrace_reindexCombination_le (I := I) (M := M) g _).trans ?_
  calc
    22 * covariantJetNormSq (I := I) (M := M) g 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g gT -
          cometricDoubleTraceCoefficient (I := I) (M := M) g gU) ≤
      22 * (C0 * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (T - U)‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hF (by norm_num)
    _ = (C *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
      simp only [C, mul_pow]
      rw [Real.sq_sqrt hL]
      simp only [L]
      ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem kernelContractionMonomialField_sub
    (g : SmoothRiemannianMetric I M)
    (G H : SmoothCcTensor g 0 4) (σ : Equiv.Perm (Fin 4)) :
    decompositionKernelContractionMonomialField (I := I) (M := M) g g (G - H) σ =
      decompositionKernelContractionMonomialField (I := I) (M := M) g g G σ -
        decompositionKernelContractionMonomialField (I := I) (M := M) g g H σ := by
  classical
  have hiter : ∀ D : SmoothCcTensor g 0 4,
      slotExtendIter (I := I) (M := M) g 0 4 2 D =
        slotExtend (I := I) (M := M) g 1 5
          (slotExtend (I := I) (M := M) g 0 4 D) := fun _ => rfl
  simp only [decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp, hiter]
  rw [domDomCongrSection_sub, slotExtend_sub, slotExtend_sub, rsDomDomCongrSection_sub,
    operatorFieldComposition_sub_right]

private theorem exists_kernelContractionMonomialField_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : SmoothCcTensor g 0 4) (σ : Equiv.Perm (Fin 4)),
        covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g G σ) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 G := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  let P : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (movingMetricPairTraceOperator (I := I) (M := M) g g)
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := C * P * (fr * fr)
  have hP : 0 ≤ P := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨K, mul_nonneg (mul_nonneg hC hP)
    (mul_nonneg hfr hfr), ?_⟩
  intro G σ
  have hiter : ∀ D : SmoothCcTensor g 0 4,
      slotExtendIter (I := I) (M := M) g 0 4 2 D =
        slotExtend (I := I) (M := M) g 1 5
          (slotExtend (I := I) (M := M) g 0 4 D) := fun _ => rfl
  rw [decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp,
    hiter (domDomCongrSection (I := I) g
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ) G)]
  refine (happ _ _).trans ?_
  have hjet :
      covariantJetNormSq (I := I) (M := M) g 2
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 movingMetricPairTracePermutation
            (slotExtend (I := I) (M := M) g 1 5
              (slotExtend (I := I) (M := M) g 0 4
                (domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 4) 2 *
                    Equiv.swap (1 : Fin 4) 3 * σ) G)))) ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 G) := by
    rw [covariantJetNormSq_rsDomDomCongrSection]
    calc
      _ ≤ fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 4
            (domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 4) 2 *
                Equiv.swap (1 : Fin 4) 3 * σ) G)) := by
        simpa only [fr] using
          covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 4) 2 *
              Equiv.swap (1 : Fin 4) 3 * σ) G)) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [fr] using
            covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 4 _) hfr
      _ = fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 G) := by
        rw [covariantJetNormSq_domDomCongrSection]
  have hstep := mul_le_mul_of_nonneg_left hjet
    (mul_nonneg hC hP)
  calc
    C * covariantJetNormSq (I := I) (M := M) g 2
          (movingMetricPairTraceOperator (I := I) (M := M) g g) *
        covariantJetNormSq (I := I) (M := M) g 2
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 movingMetricPairTracePermutation
            (slotExtend (I := I) (M := M) g 1 5
              (slotExtend (I := I) (M := M) g 0 4
                (domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 4) 2 *
                    Equiv.swap (1 : Fin 4) 3 * σ) G)))) ≤
      C * P * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 G)) := hstep
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 G := by
      simp only [K, P]
      ring

private theorem exists_ccInputSlotSymm_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ C : SmoothCcTensor g 2 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (ccInputSlotSymm (I := I) (M := M) g C) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 C := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Ks : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (ccSlotSwapField (I := I) (M := M) g)
  let K : ℝ := 2 * (1 + Ca * Ks)
  have hKs : 0 ≤ Ks := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num)
      (add_nonneg (by norm_num) (mul_nonneg hCa hKs))
  refine ⟨K, hK, ?_⟩
  intro C
  have ha :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by
    calc
      _ ≤ Ca * covariantJetNormSq (I := I) (M := M) g 2 C * Ks :=
        happ C (ccSlotSwapField (I := I) (M := M) g)
      _ = (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by ring
  simp only [ccInputSlotSymm, ccInputSlotSymm]
  rw [covariantJetNormSq_smul]
  have hsum := covariantJetNormSq_add_le (I := I) (M := M) g 2 C
    (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
      (ccSlotSwapField (I := I) (M := M) g))
  have hC0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C
  have hsum0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
      (ccSlotSwapField (I := I) (M := M) g))
  simp only [K]
  norm_num
  nlinarith only [ha, hsum, hC0, hsum0]

private theorem exists_ricciQuadraticConnectionTerm_fourthOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU) ≤
        (B0 R * (1 + A) * (D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨ρb, Fb, hρb, hFb, htraceB⟩ :=
    exists_ricciCometricFourTraceCastG0_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨ρd, Fd, hρd, hFd, htraceD⟩ :=
    exists_ricciCometricFourTraceCastG0_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Bk, hBk, hkerB⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bd, hBd, hkerD⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Cj, hCj, hinterp⟩ :=
    covariantJetNormSq_three_interpolation (I := I) (M := M) g 2
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let Cs : ℝ := Real.sqrt (2 * Ca)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ca := by
    simpa only [Cs] using
      Real.sq_sqrt (mul_nonneg (by norm_num) hCa)
  let α : ℝ → ℝ := fun R => Cs * Fd * Bk R
  let β : ℝ → ℝ := fun R => Cs * Fb * Bd R
  let B0 : ℝ → ℝ := fun R => 2 * α R + 4 * β R
  let B1 : ℝ → ℝ := fun R =>
    2 * α R * Cj * R + 4 * β R * Cj * R
  have hα : ∀ R : ℝ, 0 ≤ R → 0 ≤ α R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCs hFd) (hBk R hR)
  have hβ : ∀ R : ℝ, 0 ≤ R → 0 ≤ β R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCs hFb) (hBd R hR)
  refine ⟨min ρb ρd, B0, B1, lt_min hρb hρd, ?_, ?_, ?_⟩
  · intro R hR
    exact add_nonneg
      (mul_nonneg (by norm_num) (hα R hR))
      (mul_nonneg (by norm_num) (hβ R hR))
  · intro R hR
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hα R hR)) hCj) hR)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hβ R hR)) hCj) hR)
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 N hR hA hA4 hD2 hD3 hN
    hT2 hU2 hT4 hU4 hTU3 hTn hUn hTUn
  let X : ℝ := Cj * (R * A4)
  let Ap : ℝ := Real.sqrt X
  have hX : 0 ≤ X :=
    mul_nonneg hCj (mul_nonneg hR hA4)
  have hAp : 0 ≤ Ap := Real.sqrt_nonneg _
  have hApSq : Ap ^ 2 = X := by
    simpa only [Ap] using Real.sq_sqrt hX
  have hT3i :
      covariantJetNormSq (I := I) (M := M) g 3 T ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp T R A4 hR hA4 hT2 hT4
  have hU3i :
      covariantJetNormSq (I := I) (M := M) g 3 U ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp U R A4 hR hA4 hU2 hU4
  have hTU2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)).trans hTU3
  have hTb :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρb :=
    hTn.trans (min_le_left _ _)
  have hUb :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρb :=
    hUn.trans (min_le_left _ _)
  have hTd :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρd :=
    hTn.trans (min_le_right _ _)
  have hUd :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρd :=
    hUn.trans (min_le_right _ _)
  let FT := ricciCometricFourTraceCastG0 (I := I) g gT
  let FU := ricciCometricFourTraceCastG0 (I := I) g gU
  let KT := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gT
  let KU := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gU
  have hFU :
      covariantJetNormSq (I := I) (M := M) g 2 FU ≤ Fb ^ 2 :=
    htraceB U gU hUtie hUb
  have hFTU :
      covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
        (Fd * N) ^ 2 := by
    refine (htraceD T U gT gU hTtie hUtie hTd hUd).trans ?_
    have hn0 := norm_nonneg
      (ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U))
    have hmul : Fd *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤
        Fd * N := mul_le_mul_of_nonneg_left hTUn hFd
    exact pow_le_pow_left₀ (mul_nonneg hFd hn0) hmul 2
  have hKT :
      covariantJetNormSq (I := I) (M := M) g 2 KT ≤
        (Bk R * (1 + Ap) ^ 2) ^ 2 :=
    hkerB gT T hT hTtie hδ_le hδ0 hδT hδZ
      R Ap hR hAp hT2 hT3i
  have hKTU :
      covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤
        (Bd R * (1 + Ap) * (D3 + D3 + Ap * D3)) ^ 2 :=
    hkerD gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
      R Ap D3 D3 hR hAp hD3 hD3 hT2 hU2 hT3i hU3i hTU2 hTU3
  have heq :
      ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
          ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
          ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU) := by
    simp only [ricciConnectionDifferenceQuadraticTerm, FT, FU, KT, KU, operatorFieldComposition_sub_left,
      operatorFieldComposition_sub_right]
    module
  let x : ℝ := α R * N * (1 + Ap) ^ 2
  let y : ℝ := β R * (1 + Ap) * (D3 + D3 + Ap * D3)
  have hx0 : 0 ≤ x :=
    mul_nonneg
      (mul_nonneg (hα R hR) hN)
      (sq_nonneg _)
  have hy0 : 0 ≤ y :=
    mul_nonneg
      (mul_nonneg (hβ R hR) (add_nonneg zero_le_one hAp))
      (add_nonneg (add_nonneg hD3 hD3) (mul_nonneg hAp hD3))
  have hterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT) ≤
        Ca * (Fd * N) ^ 2 * (Bk R * (1 + Ap) ^ 2) ^ 2 := by
    refine (happ (FT - FU) KT).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFTU hCa) hKT
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g KT)
      (mul_nonneg hCa (sq_nonneg _))
  have hterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        Ca * Fb ^ 2 *
          (Bd R * (1 + Ap) * (D3 + D3 + Ap * D3)) ^ 2 := by
    refine (happ FU (KT - KU)).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFU hCa) hKTU
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (KT - KU))
      (mul_nonneg hCa (sq_nonneg Fb))
  rw [heq]
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
            ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        x ^ 2 + y ^ 2 := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    have hx :
        2 * (Ca * (Fd * N) ^ 2 *
          (Bk R * (1 + Ap) ^ 2) ^ 2) = x ^ 2 := by
      simp only [x, α, mul_pow, hCsSq]
      ring
    have hy :
        2 * (Ca * Fb ^ 2 *
          (Bd R * (1 + Ap) * (D3 + D3 + Ap * D3)) ^ 2) =
          y ^ 2 := by
      simp only [y, β, mul_pow, hCsSq]
      ring
    rw [← hx, ← hy]
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
      (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
  refine hsum.trans ?_
  have hxy : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 :=
    sq_add_sq_le_sq_add_of_nonneg (a := x) (b := y) hx0 hy0
  refine hxy.trans ?_
  have hApLe : Ap ≤ (1 + X) / 2 := by
    rw [← hApSq]
    nlinarith only [sq_nonneg (Ap - 1)]
  have hfac1 : (1 + Ap) ^ 2 ≤ 2 * (1 + X) := by
    calc
      (1 + Ap) ^ 2 = 1 + 2 * Ap + Ap ^ 2 := by ring
      _ = 1 + 2 * Ap + X := by rw [hApSq]
      _ ≤ 2 * (1 + X) := by linarith only [hApLe]
  have hfac2 : (1 + Ap) * (2 + Ap) ≤ 4 * (1 + X) := by
    calc
      (1 + Ap) * (2 + Ap) = 2 + 3 * Ap + Ap ^ 2 := by ring
      _ = 2 + 3 * Ap + X := by rw [hApSq]
      _ ≤ 4 * (1 + X) := by linarith only [hApLe, hX]
  have hxlin :
      x ≤ 2 * α R * N + 2 * α R * Cj * R * A4 * N := by
    calc
      x ≤ α R * N * (2 * (1 + X)) :=
        mul_le_mul_of_nonneg_left hfac1
          (mul_nonneg (hα R hR) hN)
      _ = 2 * α R * N + 2 * α R * Cj * R * A4 * N := by
        simp only [X]
        ring
  have hylin :
      y ≤ 4 * β R * D3 + 4 * β R * Cj * R * A4 * D3 := by
    calc
      y = β R * ((1 + Ap) * (2 + Ap)) * D3 := by
        simp only [y]
        ring
      _ ≤ β R * (4 * (1 + X)) * D3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac2 (hβ R hR)) hD3
      _ = 4 * β R * D3 + 4 * β R * Cj * R * A4 * D3 := by
        simp only [X]
        ring
  let Z : ℝ := B0 R * (1 + A) * (D3 + D2 + N) +
    B1 R * A4 * (D3 + N)
  have hZ : 0 ≤ Z := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg
          (add_nonneg
            (mul_nonneg (by norm_num) (hα R hR))
            (mul_nonneg (by norm_num) (hβ R hR)))
          (add_nonneg zero_le_one hA))
        (add_nonneg (add_nonneg hD3 hD2) hN))
      (mul_nonneg
        (mul_nonneg
          (add_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hα R hR)) hCj) hR)
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hβ R hR)) hCj) hR))
          hA4)
        (add_nonneg hD3 hN))
  have hlin : x + y ≤ Z := by
    have hlo :
        2 * α R * N + 4 * β R * D3 ≤
          B0 R * (1 + A) * (D3 + D2 + N) := by
      have hbase : D3 ≤ D3 + D2 + N := by
        calc
          D3 ≤ D3 + (D2 + N) :=
            le_add_of_nonneg_right (add_nonneg hD2 hN)
          _ = D3 + D2 + N := by ring
      have hbaseN : N ≤ D3 + D2 + N := by
        calc
          N ≤ D2 + N := le_add_of_nonneg_left hD2
          _ ≤ D3 + (D2 + N) := le_add_of_nonneg_left hD3
          _ = D3 + D2 + N := by ring
      have hfac :
          D3 + D2 + N ≤ (1 + A) * (D3 + D2 + N) := by
        calc
          D3 + D2 + N = 1 * (D3 + D2 + N) := (one_mul _).symm
          _ ≤ (1 + A) * (D3 + D2 + N) :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right hA) (add_nonneg (add_nonneg hD3 hD2) hN)
      have hN :
          2 * α R * N ≤
            2 * α R * ((1 + A) * (D3 + D2 + N)) := by
        exact mul_le_mul_of_nonneg_left (hbaseN.trans hfac)
          (mul_nonneg (by norm_num) (hα R hR))
      have hD :
          4 * β R * D3 ≤
            4 * β R * ((1 + A) * (D3 + D2 + N)) := by
        exact mul_le_mul_of_nonneg_left (hbase.trans hfac)
          (mul_nonneg (by norm_num) (hβ R hR))
      simp only [B0]
      calc
        2 * α R * N + 4 * β R * D3 ≤
            2 * α R * ((1 + A) * (D3 + D2 + N)) +
              4 * β R * ((1 + A) * (D3 + D2 + N)) :=
          add_le_add hN hD
        _ = (2 * α R + 4 * β R) * (1 + A) *
              (D3 + D2 + N) := by ring
    have hhi :
        2 * α R * Cj * R * A4 * N +
            4 * β R * Cj * R * A4 * D3 ≤
          B1 R * A4 * (D3 + N) := by
      have hc1 :
          0 ≤ 2 * α R * Cj * R * A4 * D3 := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hα R hR)) hCj) hR)
              hA4)
          hD3
      have hc2 :
          0 ≤ 4 * β R * Cj * R * A4 * N := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hβ R hR)) hCj) hR)
              hA4)
          hN
      simp only [B1]
      calc
        2 * α R * Cj * R * A4 * N +
            4 * β R * Cj * R * A4 * D3 ≤
          2 * α R * Cj * R * A4 * N +
              4 * β R * Cj * R * A4 * D3 +
            (2 * α R * Cj * R * A4 * D3 +
              4 * β R * Cj * R * A4 * N) :=
          le_add_of_nonneg_right (add_nonneg hc1 hc2)
        _ = (2 * α R * Cj * R + 4 * β R * Cj * R) * A4 * (D3 + N) := by
          ring
    calc
      x + y ≤
          (2 * α R * N + 2 * α R * Cj * R * A4 * N) +
            (4 * β R * D3 + 4 * β R * Cj * R * A4 * D3) :=
        add_le_add hxlin hylin
      _ =
          (2 * α R * N + 4 * β R * D3) +
            (2 * α R * Cj * R * A4 * N +
              4 * β R * Cj * R * A4 * D3) := by ring
      _ ≤
          B0 R * (1 + A) * (D3 + D2 + N) +
            B1 R * A4 * (D3 + N) :=
        add_le_add hlo hhi
      _ = Z := rfl
  exact pow_le_pow_left₀ (add_nonneg hx0 hy0) hlin 2

private theorem exists_ricciConnectionDerivativeTerm_fourthOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A A4 D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (B0 R * (1 + A) * (D3 + D2) +
          B1 R * A4 * D3) ^ 2 := by
  obtain ⟨Kd, hKd, hdagB⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bd, hBd, hdagD⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Be, hBe, hslotB⟩ :=
    RicciDeTurckLowOrder.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bed, hBed, hslotD⟩ :=
    exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cg, hCg, happG⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨Kr, hKr, hdecomposition⟩ :=
    exists_kernelContractionMonomialField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  obtain ⟨Cj, hCj, hinterp⟩ :=
    covariantJetNormSq_three_interpolation (I := I) (M := M) g 2
  let Sd : ℝ := Real.sqrt Kd
  let Sg : ℝ := Real.sqrt (2 * Cg)
  let Su : ℝ := Real.sqrt (Cg * Kd)
  let Sm : ℝ := Real.sqrt (2 * Ca * Kr)
  have hSd : 0 ≤ Sd := Real.sqrt_nonneg _
  have hSg : 0 ≤ Sg := Real.sqrt_nonneg _
  have hSu : 0 ≤ Su := Real.sqrt_nonneg _
  have hSm : 0 ≤ Sm := Real.sqrt_nonneg _
  have hSdSq : Sd ^ 2 = Kd := by
    simpa only [Sd] using Real.sq_sqrt hKd
  have hSgSq : Sg ^ 2 = 2 * Cg := by
    simpa only [Sg] using Real.sq_sqrt (mul_nonneg (by norm_num) hCg)
  have hSuSq : Su ^ 2 = Cg * Kd := by
    simpa only [Su] using Real.sq_sqrt (mul_nonneg hCg hKd)
  have hSmSq : Sm ^ 2 = 2 * Ca * Kr := by
    simpa only [Sm] using
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hCa) hKr)
  let K : ℝ → ℝ := fun R =>
    4 * Sm *
      (Sg * (Bd R + Sd) * Be R + Su * Bed R)
  let B0 : ℝ → ℝ := K
  let B1 : ℝ → ℝ := fun R => K R * Cj * R
  have hK : ∀ R : ℝ, 0 ≤ R → 0 ≤ K R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (by norm_num) hSm)
      (add_nonneg
        (mul_nonneg
          (mul_nonneg hSg (add_nonneg (hBd R hR) hSd))
          (hBe R hR))
        (mul_nonneg hSu (hBed R hR)))
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact hK R hR
  · intro R hR
    exact mul_nonneg
      (mul_nonneg (hK R hR) hCj) hR
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU
    R A A4 D2 D3 hR hA hA4 hD2 hD3
    hT2 hU2 hT4 hU4 hTU3
  let X : ℝ := Cj * (R * A4)
  let Ap : ℝ := Real.sqrt X
  have hX : 0 ≤ X :=
    mul_nonneg hCj (mul_nonneg hR hA4)
  have hAp : 0 ≤ Ap := Real.sqrt_nonneg _
  have hApSq : Ap ^ 2 = X := by
    simpa only [Ap] using Real.sq_sqrt hX
  have hT3i :
      covariantJetNormSq (I := I) (M := M) g 3 T ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp T R A4 hR hA4 hT2 hT4
  have hU3i :
      covariantJetNormSq (I := I) (M := M) g 3 U ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp U R A4 hR hA4 hU2 hU4
  have hTU2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)).trans hTU3
  have hdagU0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        Kd * (1 + Ap ^ 2) :=
    hdagB gU U hU hUtie hδ_le hδ0 hδU
      |>.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hU3i) hKd)
  have hdagU :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Sd * (1 + Ap)) ^ 2 := by
    refine hdagU0.trans ?_
    rw [mul_pow, hSdSq]
    apply mul_le_mul_of_nonneg_left _ hKd
    calc
      1 + Ap ^ 2 ≤ 1 + Ap ^ 2 + 2 * Ap :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hAp)
      _ = (1 + Ap) ^ 2 := by ring
  have hdagD0 :=
    hdagD gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R Ap D3 D3 hR hAp hD3 hD3
      hT2 hU2 hT3i hU3i hTU2 hTU3
  have hdagDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Bd R * (2 + Ap) * D3) ^ 2 := by
    simpa only [
      show D3 + D3 + Ap * D3 = (2 + Ap) * D3 by ring,
      mul_assoc] using hdagD0
  have hgradT :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 T) ≤ Ap ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g T).trans hT3i
  have hgradU :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 U) ≤ Ap ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g U).trans hU3i
  have hgradDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 (T - U)) ≤ D3 ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g (T - U)).trans hTU3
  let GT : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT)
      (covGrad (I := I) (M := M) g 0 2 T)
  let GU : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
      (covGrad (I := I) (M := M) g 0 2 U)
  let x : ℝ := Sg * Bd R * Ap * (2 + Ap) * D3
  let y : ℝ := Sg * Sd * (1 + Ap) * D3
  let z : ℝ := Su * (1 + Ap) * Ap
  have hx0 : 0 ≤ x :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hSg (hBd R hR)) hAp)
          (add_nonneg (by norm_num) hAp))
      hD3
  have hy0 : 0 ≤ y :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg hSg hSd)
        (add_nonneg zero_le_one hAp))
      hD3
  have hz0 : 0 ≤ z :=
    mul_nonneg (mul_nonneg hSu (add_nonneg zero_le_one hAp)) hAp
  have hGcomb :
      ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 T) +
        ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 (T - U)) =
        GT - GU := by
    simp only [GT, GU]
    rw [operatorFieldComposition_sub_left, covGrad_sub, operatorFieldComposition_sub_right]
    module
  have hGterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
              RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (covGrad (I := I) (M := M) g 0 2 T)) ≤
        Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagDiff hCg) hgradT
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (covGrad (I := I) (M := M) g 0 2 T))
      (mul_nonneg hCg (sq_nonneg _))
  have hGterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (covGrad (I := I) (M := M) g 0 2 (T - U))) ≤
        Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagU hCg) hgradDiff
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (covGrad (I := I) (M := M) g 0 2 (T - U)))
      (mul_nonneg hCg (sq_nonneg _))
  have hxSq :
      2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2) = x ^ 2 := by
    simp only [x, mul_pow, hSgSq]
    ring
  have hySq :
      2 * (Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) = y ^ 2 := by
    simp only [y, mul_pow, hSgSq, hSdSq]
    ring
  have hGdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (GT - GU) ≤ (x + y) ^ 2 := by
    rw [← hGcomb]
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
                  RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (covGrad (I := I) (M := M) g 0 2 T)) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (covGrad (I := I) (M := M) g 0 2 (T - U)))) ≤
          2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 +
            Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hGterm1 hGterm2) (by norm_num)
      _ = x ^ 2 + y ^ 2 := by rw [← hxSq, ← hySq]; ring
      _ ≤ (x + y) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hx0 hy0
  have hGU :
      covariantJetNormSq (I := I) (M := M) g 2 GU ≤ z ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 GU ≤
          Cg * covariantJetNormSq (I := I) (M := M) g 2
              (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2
              (covGrad (I := I) (M := M) g 0 2 U) := by
        simpa only [GU] using happG
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 U)
      _ ≤ Cg * (Sd * (1 + Ap)) ^ 2 * Ap ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hdagU hCg) hgradU
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
            (covGrad (I := I) (M := M) g 0 2 U))
          (mul_nonneg hCg (sq_nonneg _))
      _ = z ^ 2 := by
        simp only [z, mul_pow, hSdSq, hSuSq]
        ring
  let ET : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let EU : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  have hET :
      covariantJetNormSq (I := I) (M := M) g 2 ET ≤ (Be R) ^ 2 := by
    simpa only [ET] using
      hslotB gT T hT hTtie hδ_le hδ0 hδT R hR hT2
  have hEdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (ET - EU) ≤
        (Bed R * D3) ^ 2 := by
    simpa only [ET, EU] using
      hslotD gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R D3 hR hD3 hT2 hU2 hTU2
  let u : ℝ := Sm * (x + y) * Be R
  let v : ℝ := Sm * z * Bed R * D3
  have hu0 : 0 ≤ u :=
    mul_nonneg (mul_nonneg hSm (add_nonneg hx0 hy0)) (hBe R hR)
  have hv0 : 0 ≤ v :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hSm hz0) (hBed R hR)) hD3
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ) ≤
        (u + v) ^ 2 := by
    intro σ
    have hfT :
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GT σ) ET := by
      rfl
    have hfU :
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) EU := by
      rfl
    have hsplit :
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET +
            ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU) := by
      rw [hfT, hfU, kernelContractionMonomialField_sub]
      rw [operatorFieldComposition_sub_left, operatorFieldComposition_sub_right]
      module
    have hrDiff :
        covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g (GT - GU) σ) ≤
          Kr * (x + y) ^ 2 :=
      (hdecomposition (GT - GU) σ).trans
        (mul_le_mul_of_nonneg_left hGdiff hKr)
    have hrU :
        covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) ≤
          Kr * z ^ 2 :=
      (hdecomposition GU σ).trans
        (mul_le_mul_of_nonneg_left hGU hKr)
    have hterm1 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET) ≤
          Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrDiff hCa) hET
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ET)
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg _)))
    have hterm2 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU)) ≤
          Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrU hCa) hEdiff
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ET - EU))
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg z)))
    have huSq :
        2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2) = u ^ 2 := by
      simp only [u, mul_pow, hSmSq]
      ring
    have hvSq :
        2 * (Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) = v ^ 2 := by
      simp only [v, mul_pow, hSmSq]
      ring
    rw [hsplit]
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g (GT - GU) σ) ET) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g GU σ) (ET - EU))) ≤
          2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 +
            Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
      _ = u ^ 2 + v ^ 2 := by rw [← huSq, ← hvSq]; ring
      _ ≤ (u + v) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hu0 hv0
  have hDAT :
      RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T =
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rfl
  have hDAU :
      RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rfl
  have hsplit :
      RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) -
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap) := by
    rw [hDAT, hDAU]
    abel
  have hDAraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (2 * (u + v)) ^ 2 := by
    rw [hsplit]
    refine (covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _).trans ?_
    have hpa := hmono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation
    have hpb := hmono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
                RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) +
            covariantJetNormSq (I := I) (M := M) g 2
              (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
                RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) ≤
          2 * ((u + v) ^ 2 + (u + v) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hpa hpb) (by norm_num)
      _ = (2 * (u + v)) ^ 2 := by ring
  have hApLe : Ap ≤ (1 + X) / 2 := by
    rw [← hApSq]
    nlinarith only [sq_nonneg (Ap - 1)]
  have hfac1 : Ap * (2 + Ap) ≤ 2 * (1 + X) := by
    rw [show Ap * (2 + Ap) = 2 * Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe]
  have hfac2 : 1 + Ap ≤ 2 * (1 + X) := by
    linarith only [hApLe, hX]
  have hfac3 : (1 + Ap) * Ap ≤ 2 * (1 + X) := by
    rw [show (1 + Ap) * Ap = Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe, hX]
  have hxlin :
      x ≤ 2 * Sg * Bd R * (1 + X) * D3 := by
    calc
      x = Sg * Bd R * (Ap * (2 + Ap)) * D3 := by
        simp only [x]
        ring
      _ ≤ Sg * Bd R * (2 * (1 + X)) * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac1
            (mul_nonneg hSg (hBd R hR))) hD3
      _ = 2 * Sg * Bd R * (1 + X) * D3 := by ring
  have hylin :
      y ≤ 2 * Sg * Sd * (1 + X) * D3 := by
    calc
      y ≤ Sg * Sd * (2 * (1 + X)) * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac2
            (mul_nonneg hSg hSd)) hD3
      _ = 2 * Sg * Sd * (1 + X) * D3 := by ring
  have hzlin :
      z ≤ 2 * Su * (1 + X) := by
    calc
      z = Su * ((1 + Ap) * Ap) := by
        simp only [z]
        ring
      _ ≤ Su * (2 * (1 + X)) :=
        mul_le_mul_of_nonneg_left hfac3 hSu
      _ = 2 * Su * (1 + X) := by ring
  have hxy :
      x + y ≤
        2 * Sg * (Bd R + Sd) * (1 + X) * D3 := by
    calc
      x + y ≤
          2 * Sg * Bd R * (1 + X) * D3 +
            2 * Sg * Sd * (1 + X) * D3 :=
        add_le_add hxlin hylin
      _ = 2 * Sg * (Bd R + Sd) * (1 + X) * D3 := by ring
  have huLin :
      u ≤
        2 * Sm * (Sg * (Bd R + Sd) * Be R) *
          (1 + X) * D3 := by
    calc
      u ≤ Sm *
          (2 * Sg * (Bd R + Sd) * (1 + X) * D3) * Be R := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxy hSm) (hBe R hR)
      _ =
          2 * Sm * (Sg * (Bd R + Sd) * Be R) *
            (1 + X) * D3 := by ring
  have hvLin :
      v ≤
        2 * Sm * (Su * Bed R) * (1 + X) * D3 := by
    calc
      v ≤ Sm * (2 * Su * (1 + X)) * Bed R * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzlin hSm)
            (hBed R hR)) hD3
      _ = 2 * Sm * (Su * Bed R) * (1 + X) * D3 := by ring
  have huv :
      u + v ≤
        2 * Sm *
          (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
          (1 + X) * D3 := by
    calc
      u + v ≤
          2 * Sm * (Sg * (Bd R + Sd) * Be R) *
              (1 + X) * D3 +
            2 * Sm * (Su * Bed R) * (1 + X) * D3 :=
        add_le_add huLin hvLin
      _ =
          2 * Sm *
            (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
            (1 + X) * D3 := by ring
  let Z : ℝ :=
    B0 R * (1 + A) * (D3 + D2) + B1 R * A4 * D3
  have hZ : 0 ≤ Z := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (hK R hR) (add_nonneg zero_le_one hA))
        (add_nonneg hD3 hD2))
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (hK R hR) hCj) hR) hA4)
        hD3)
  have hlo :
      K R * D3 ≤ K R * (1 + A) * (D3 + D2) := by
    have hs : D3 ≤ (1 + A) * (D3 + D2) := by
      calc
        D3 ≤ D3 + D2 := le_add_of_nonneg_right hD2
        _ ≤ (1 + A) * (D3 + D2) := by
          calc
            D3 + D2 = 1 * (D3 + D2) := (one_mul _).symm
            _ ≤ (1 + A) * (D3 + D2) :=
              mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right hA) (add_nonneg hD3 hD2)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hs (hK R hR)
  have hscale : 2 * (u + v) ≤ Z := by
    calc
      2 * (u + v) ≤
          4 * Sm *
            (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
            (1 + X) * D3 :=
        calc
          2 * (u + v) ≤
              2 * (2 * Sm *
                (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
                (1 + X) * D3) :=
            mul_le_mul_of_nonneg_left huv (by norm_num : (0 : ℝ) ≤ 2)
          _ =
              4 * Sm *
                (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
                (1 + X) * D3 := by ring
      _ = K R * D3 + (K R * Cj * R) * A4 * D3 := by
        simp only [K, X]
        ring
      _ ≤ K R * (1 + A) * (D3 + D2) +
            (K R * Cj * R) * A4 * D3 :=
        add_le_add hlo
          (le_refl ((K R * Cj * R) * A4 * D3))
      _ = Z := by rfl
  exact hDAraw.trans
    (pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hu0 hv0))
      hscale 2)

theorem RicciDeTurckLowOrder.exists_symmetricRicciTerm_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
            RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 :=
by
  obtain ⟨Ks, hKs, hsymm⟩ :=
    exists_ccInputSlotSymm_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨ρA, BA0, BA1, hρA, hBA0, hBA1, haa⟩ :=
    exists_ricciQuadraticConnectionTerm_fourthOrder_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨BD0, BD1, hBD0, hBD1, hda⟩ :=
    exists_ricciConnectionDerivativeTerm_fourthOrder_tame_difference_bound (I := I) (M := M) hDim g
  let Cs : ℝ := Real.sqrt (2 * Ks)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ks := by
    simpa only [Cs] using
      Real.sq_sqrt (mul_nonneg (by norm_num) hKs)
  let B0 : ℝ → ℝ := fun R => Cs * (BA0 R + BD0 R)
  let B1 : ℝ → ℝ := fun R => Cs * (BA1 R + BD1 R)
  refine ⟨ρA, B0, B1, hρA, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg (hBA0 R hR) (hBD0 R hR))
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg (hBA1 R hR) (hBD1 R hR))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn
    s hs
  have hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    nlinarith only [hs.1, hs.2]
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [hcQ, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP4 : covariantJetNormSq (I := I) (M := M) g 4 P ≤ A4 ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 4) g T) hs2).trans hT4
  have hQ4 : covariantJetNormSq (I := I) (M := M) g 4 Q ≤ A4 ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 4) g U) hs2).trans hU4
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPn :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρA := by
    rw [hcP, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn)
  have hQn :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρA := by
    rw [hcQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn)
  have hPQn :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  let SA : ℝ :=
    BA0 R * (1 + A) * (D3 + D2 + N) +
      BA1 R * A4 * (D3 + N)
  let SD : ℝ :=
    BD0 R * (1 + A) * (D3 + D2) +
      BD1 R * A4 * D3
  have hSA0 : 0 ≤ SA := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (hBA0 R hR) (by linarith))
        (by linarith))
      (mul_nonneg
        (mul_nonneg (hBA1 R hR) hA4)
        (add_nonneg hD3 hN))
  have hSD0 : 0 ≤ SD := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (hBD0 R hR) (by linarith))
        (add_nonneg hD3 hD2))
      (mul_nonneg
        (mul_nonneg (hBD1 R hR) hA4) hD3)
  have hAA :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) ≤ SA ^ 2 := by
    simpa only [SA] using
      haa gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ
        R A A4 D2 D3 N hR hA hA4 hD2 hD3 hN
        hP2 hQ2 hP4 hQ4 hPQ3 hPn hQn hPQn
  have hDA :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) ≤
        SD ^ 2 := by
    simpa only [SD] using
      hda gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ
        R A A4 D2 D3 hR hA hA4 hD2 hD3
        hP2 hQ2 hP4 hQ4 hPQ3
  have hlowT :
      RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT +
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P := rfl
  have hlowU :
      RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU +
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q := rfl
  have hlow :
      RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) := by
    rw [hlowT, hlowU]
    abel
  have hgood :
      RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := by
    change
      ccInputSlotSymm (I := I) (M := M) g
            (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P) -
          ccInputSlotSymm (I := I) (M := M) g
            (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q) =
        _
    rw [ccInputSlotSymm_sub, hlow]
  let W : ℝ :=
    (BA0 R + BD0 R) * (1 + A) * (D4 + D3 + D2 + N) +
      (BA1 R + BD1 R) * A4 * (D3 + N)
  have hLAA :
      (1 + A) * (D3 + D2 + N) ≤
        (1 + A) * (D4 + D3 + D2 + N) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hLDA :
      (1 + A) * (D3 + D2) ≤
        (1 + A) * (D4 + D3 + D2 + N) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hHDA :
      A4 * D3 ≤ A4 * (D3 + N) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN) hA4
  have hSAle :
      SA ≤
        BA0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
          BA1 R * (A4 * (D3 + N)) := by
    simp only [SA]
    exact add_le_add
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLAA (hBA0 R hR))
      (by
        ring_nf
        exact le_rfl)
  have hSDle :
      SD ≤
        BD0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
          BD1 R * (A4 * (D3 + N)) := by
    simp only [SD]
    exact add_le_add
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLDA (hBD0 R hR))
      (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hHDA (hBD1 R hR))
  have hsum : SA + SD ≤ W := by
    calc
      SA + SD ≤
          (BA0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
              BA1 R * (A4 * (D3 + N))) +
            (BD0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
              BD1 R * (A4 * (D3 + N))) :=
        add_le_add hSAle hSDle
      _ = W := by
        simp only [W]
        ring
  have hW0 : 0 ≤ W := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg
          (add_nonneg (hBA0 R hR) (hBD0 R hR))
          (by linarith))
        (by linarith))
      (mul_nonneg
        (mul_nonneg
          (add_nonneg (hBA1 R hR) (hBD1 R hR)) hA4)
        (add_nonneg hD3 hN))
  rw [show
      RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U) =
        RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q by
      rw [hgmT, hgmU, hcP, hcQ],
    hgood]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q))) ≤
      Ks * covariantJetNormSq (I := I) (M := M) g 2
        ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) :=
      hsymm _
    _ ≤ Ks * (2 * (SA ^ 2 + SD ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hKs
      refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add hAA hDA) (by norm_num)
    _ ≤ Ks * (2 * (SA + SD) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sq_add_sq_le_sq_add_of_nonneg hSA0 hSD0) (by norm_num)) hKs
    _ ≤ Ks * (2 * W ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg hSA0 hSD0) hsum 2) (by norm_num)) hKs
    _ = (Cs * W) ^ 2 := by
      conv_rhs => rw [mul_pow, hCsSq]
      ring
    _ =
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
      simp only [B0, B1, W]
      apply congrArg (fun x : ℝ => x ^ 2)
      ring

private theorem exists_ricciQuadraticConnectionTerm_thirdOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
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
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU) ≤
        (B R * (1 + A) ^ 2 * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρb, Fb, hρb, hFb, htraceB⟩ :=
    exists_ricciCometricFourTraceCastG0_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨ρd, Fd, hρd, hFd, htraceD⟩ :=
    exists_ricciCometricFourTraceCastG0_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Bk, hBk, hkerB⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bd, hBd, hkerD⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let Cs : ℝ := Real.sqrt (2 * Ca)
  let B : ℝ → ℝ := fun R => Cs * (Fd * Bk R + Fb * Bd R)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ca := by
    simpa only [Cs] using Real.sq_sqrt (mul_nonneg (by norm_num) hCa)
  refine ⟨min ρb ρd, B, lt_min hρb hρd, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg
        (mul_nonneg hFd (hBk R hR))
        (mul_nonneg hFb (hBd R hR)))
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTn hUn hTUn
  have hTb := hTn.trans (min_le_left ρb ρd)
  have hUb := hUn.trans (min_le_left ρb ρd)
  have hTd := hTn.trans (min_le_right ρb ρd)
  have hUd := hUn.trans (min_le_right ρb ρd)
  let FT := ricciCometricFourTraceCastG0 (I := I) g gT
  let FU := ricciCometricFourTraceCastG0 (I := I) g gU
  let KT := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gT
  let KU := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gU
  have hFU : covariantJetNormSq (I := I) (M := M) g 2 FU ≤ Fb ^ 2 :=
    htraceB U gU hUtie hUb
  have hFTU : covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (Fd * N) ^ 2 := by
    refine (htraceD T U gT gU hTtie hUtie hTd hUd).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hFd (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hTUn hFd) 2
  have hKT : covariantJetNormSq (I := I) (M := M) g 2 KT ≤
      (Bk R * (1 + A) ^ 2) ^ 2 :=
    hkerB gT T hT hTtie hδ_le hδ0 hδT hδZ
      R A hR hA hT2 hT3
  have hKTU : covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤
      (Bd R * (1 + A) * (D3 + D2 + A * D2)) ^ 2 :=
    hkerD gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have heq :
      ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
          ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
          ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU) := by
    simp only [ricciConnectionDifferenceQuadraticTerm, FT, FU, KT, KU, operatorFieldComposition_sub_left,
      operatorFieldComposition_sub_right]
    module
  let Q : ℝ := 1 + A
  let S : ℝ := D3 + D2 + N
  let x : ℝ := Cs * Fd * Bk R * N * Q ^ 2
  let y : ℝ := Cs * Fb * Bd R * Q * (D3 + D2 + A * D2)
  have hQ : 0 ≤ Q := by simp only [Q]; exact add_nonneg zero_le_one hA
  have hS : 0 ≤ S := by simp only [S]; exact add_nonneg (add_nonneg hD3 hD2) hN
  have hx0 : 0 ≤ x := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hCs hFd) (hBk R hR)) hN)
      (sq_nonneg Q)
  have hy0 : 0 ≤ y := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hCs hFb) (hBd R hR)) hQ)
      (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2))
  have hterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT) ≤
        Ca * (Fd * N) ^ 2 * (Bk R * Q ^ 2) ^ 2 := by
    refine (happ (FT - FU) KT).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFTU hCa) (by simpa only [Q] using hKT)
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g KT)
      (mul_nonneg hCa (sq_nonneg _))
  have hterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        Ca * Fb ^ 2 *
          (Bd R * Q * (D3 + D2 + A * D2)) ^ 2 := by
    refine (happ FU (KT - KU)).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFU hCa) (by simpa only [Q] using hKTU)
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (KT - KU))
      (mul_nonneg hCa (sq_nonneg Fb))
  rw [heq]
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
            ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        x ^ 2 + y ^ 2 := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    have hx : 2 * (Ca * (Fd * N) ^ 2 * (Bk R * Q ^ 2) ^ 2) =
        x ^ 2 := by
      simp only [x, mul_pow, hCsSq]
      ring
    have hy : 2 * (Ca * Fb ^ 2 *
        (Bd R * Q * (D3 + D2 + A * D2)) ^ 2) = y ^ 2 := by
      simp only [y, mul_pow, hCsSq]
      ring
    rw [← hx, ← hy]
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
      (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
  refine hsum.trans ((sq_add_sq_le_sq_add_of_nonneg hx0 hy0).trans ?_)
  have hNle : N ≤ S := by
    simp only [S]
    calc
      N ≤ D2 + N := le_add_of_nonneg_left hD2
      _ ≤ D3 + (D2 + N) := le_add_of_nonneg_left hD3
      _ = D3 + D2 + N := by ring
  have hinner : D3 + D2 + A * D2 ≤ Q * S := by
    simp only [Q, S]
    calc
      D3 + D2 + A * D2 ≤ D3 + D2 + A * D2 +
          (N + A * D3 + A * N) :=
        le_add_of_nonneg_right
          (add_nonneg (add_nonneg hN (mul_nonneg hA hD3)) (mul_nonneg hA hN))
      _ = (1 + A) * (D3 + D2 + N) := by ring
  have hxle : x ≤ Cs * Fd * Bk R * Q ^ 2 * S := by
    calc
      x = (Cs * Fd * Bk R * Q ^ 2) * N := by
        simp only [x]
        ring
      _ ≤ (Cs * Fd * Bk R * Q ^ 2) * S :=
        mul_le_mul_of_nonneg_left hNle
          (mul_nonneg
            (mul_nonneg (mul_nonneg hCs hFd) (hBk R hR)) (sq_nonneg Q))
      _ = Cs * Fd * Bk R * Q ^ 2 * S := by ring
  have hyle : y ≤ Cs * Fb * Bd R * Q ^ 2 * S := by
    calc
      y ≤ (Cs * Fb * Bd R * Q) * (Q * S) :=
        mul_le_mul_of_nonneg_left hinner
          (mul_nonneg
            (mul_nonneg (mul_nonneg hCs hFb) (hBd R hR)) hQ)
      _ = Cs * Fb * Bd R * Q ^ 2 * S := by ring
  have hxy : x + y ≤ B R * Q ^ 2 * S := by
    calc
      x + y ≤ Cs * Fd * Bk R * Q ^ 2 * S +
          Cs * Fb * Bd R * Q ^ 2 * S := add_le_add hxle hyle
      _ = B R * Q ^ 2 * S := by
        simp only [B]
        ring
  simpa only [Q, S] using
    pow_le_pow_left₀ (add_nonneg hx0 hy0) hxy 2

private theorem exists_ricciConnectionDerivativeTerm_thirdOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (B R * (1 + A ^ 2) * D3) ^ 2 := by
  obtain ⟨Kd, hKd, hdagB⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bd, hBd, hdagD⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Be, hBe, hslotB⟩ :=
    RicciDeTurckLowOrder.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bed, hBed, hslotD⟩ :=
    exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cg, hCg, happG⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨Kr, hKr, hdecomposition⟩ :=
    exists_kernelContractionMonomialField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Sd : ℝ := Real.sqrt Kd
  let Sg : ℝ := Real.sqrt (2 * Cg)
  let Su : ℝ := Real.sqrt (Cg * Kd)
  let Sm : ℝ := Real.sqrt (2 * Ca * Kr)
  have hSd : 0 ≤ Sd := Real.sqrt_nonneg _
  have hSg : 0 ≤ Sg := Real.sqrt_nonneg _
  have hSu : 0 ≤ Su := Real.sqrt_nonneg _
  have hSm : 0 ≤ Sm := Real.sqrt_nonneg _
  have hSdSq : Sd ^ 2 = Kd := by
    simpa only [Sd] using Real.sq_sqrt hKd
  have hSgSq : Sg ^ 2 = 2 * Cg := by
    simpa only [Sg] using Real.sq_sqrt (mul_nonneg (by norm_num) hCg)
  have hSuSq : Su ^ 2 = Cg * Kd := by
    simpa only [Su] using Real.sq_sqrt (mul_nonneg hCg hKd)
  have hSmSq : Sm ^ 2 = 2 * Ca * Kr := by
    simpa only [Sm] using
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hCa) hKr)
  let B : ℝ → ℝ := fun R =>
    4 * Sm * (Sg * (Bd R + Sd) * Be R + Su * Bed R)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (by norm_num) hSm)
      (add_nonneg
        (mul_nonneg
          (mul_nonneg hSg (add_nonneg (hBd R hR) hSd))
          (hBe R hR))
        (mul_nonneg hSu (hBed R hR)))
  refine ⟨B, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU R A D3 hR hA hD3
    hT2 hU2 hT3 hU3 hTU3
  let X : ℝ := A ^ 2
  let Ap : ℝ := A
  have hAp : 0 ≤ Ap := by simpa only [Ap] using hA
  have hApSq : Ap ^ 2 = X := by simp only [Ap, X]
  have hX : 0 ≤ X := by simp only [X]; exact sq_nonneg A
  have hT3i : covariantJetNormSq (I := I) (M := M) g 3 T ≤ Ap ^ 2 := by
    simpa only [Ap] using hT3
  have hU3i : covariantJetNormSq (I := I) (M := M) g 3 U ≤ Ap ^ 2 := by
    simpa only [Ap] using hU3
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)).trans hTU3
  have hdagU0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        Kd * (1 + Ap ^ 2) :=
    hdagB gU U hU hUtie hδ_le hδ0 hδU
      |>.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hU3i) hKd)
  have hdagU :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Sd * (1 + Ap)) ^ 2 := by
    refine hdagU0.trans ?_
    rw [mul_pow, hSdSq]
    apply mul_le_mul_of_nonneg_left _ hKd
    calc
      1 + Ap ^ 2 ≤ 1 + Ap ^ 2 + 2 * Ap :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hAp)
      _ = (1 + Ap) ^ 2 := by ring
  have hdagD0 :=
    hdagD gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R Ap D3 D3 hR hAp hD3 hD3
      hT2 hU2 hT3i hU3i hTU2 hTU3
  have hdagDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Bd R * (2 + Ap) * D3) ^ 2 := by
    simpa only [
      show D3 + D3 + Ap * D3 = (2 + Ap) * D3 by ring,
      mul_assoc] using hdagD0
  have hgradT :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 T) ≤ Ap ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g T).trans hT3i
  have hgradU :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 U) ≤ Ap ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g U).trans hU3i
  have hgradDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 (T - U)) ≤ D3 ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g (T - U)).trans hTU3
  let GT : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT)
      (covGrad (I := I) (M := M) g 0 2 T)
  let GU : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
      (covGrad (I := I) (M := M) g 0 2 U)
  let x : ℝ := Sg * Bd R * Ap * (2 + Ap) * D3
  let y : ℝ := Sg * Sd * (1 + Ap) * D3
  let z : ℝ := Su * (1 + Ap) * Ap
  have hx0 : 0 ≤ x :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hSg (hBd R hR)) hAp)
          (add_nonneg (by norm_num) hAp))
      hD3
  have hy0 : 0 ≤ y :=
    mul_nonneg (mul_nonneg (mul_nonneg hSg hSd) (add_nonneg zero_le_one hAp)) hD3
  have hz0 : 0 ≤ z :=
    mul_nonneg (mul_nonneg hSu (add_nonneg zero_le_one hAp)) hAp
  have hGcomb :
      ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 T) +
        ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 (T - U)) =
        GT - GU := by
    simp only [GT, GU]
    rw [operatorFieldComposition_sub_left, covGrad_sub, operatorFieldComposition_sub_right]
    module
  have hGterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
              RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (covGrad (I := I) (M := M) g 0 2 T)) ≤
        Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagDiff hCg) hgradT
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (covGrad (I := I) (M := M) g 0 2 T))
      (mul_nonneg hCg (sq_nonneg _))
  have hGterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (covGrad (I := I) (M := M) g 0 2 (T - U))) ≤
        Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagU hCg) hgradDiff
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (covGrad (I := I) (M := M) g 0 2 (T - U)))
      (mul_nonneg hCg (sq_nonneg _))
  have hxSq :
      2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2) = x ^ 2 := by
    simp only [x, mul_pow, hSgSq]
    ring
  have hySq :
      2 * (Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) = y ^ 2 := by
    simp only [y, mul_pow, hSgSq, hSdSq]
    ring
  have hGdiff : covariantJetNormSq (I := I) (M := M) g 2 (GT - GU) ≤
      (x + y) ^ 2 := by
    rw [← hGcomb]
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
                  RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (covGrad (I := I) (M := M) g 0 2 T)) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (covGrad (I := I) (M := M) g 0 2 (T - U)))) ≤
          2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 +
            Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hGterm1 hGterm2) (by norm_num)
      _ = x ^ 2 + y ^ 2 := by rw [← hxSq, ← hySq]; ring
      _ ≤ (x + y) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hx0 hy0
  have hGU : covariantJetNormSq (I := I) (M := M) g 2 GU ≤ z ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 GU ≤
          Cg * covariantJetNormSq (I := I) (M := M) g 2
              (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2
              (covGrad (I := I) (M := M) g 0 2 U) := by
        simpa only [GU] using happG
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 U)
      _ ≤ Cg * (Sd * (1 + Ap)) ^ 2 * Ap ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hdagU hCg) hgradU
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
            (covGrad (I := I) (M := M) g 0 2 U))
          (mul_nonneg hCg (sq_nonneg _))
      _ = z ^ 2 := by
        simp only [z, mul_pow, hSdSq, hSuSq]
        ring
  let ET : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let EU : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  have hET : covariantJetNormSq (I := I) (M := M) g 2 ET ≤ (Be R) ^ 2 := by
    simpa only [ET] using
      hslotB gT T hT hTtie hδ_le hδ0 hδT R hR hT2
  have hEdiff : covariantJetNormSq (I := I) (M := M) g 2 (ET - EU) ≤
      (Bed R * D3) ^ 2 := by
    simpa only [ET, EU] using
      hslotD gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R D3 hR hD3 hT2 hU2 hTU2
  let u : ℝ := Sm * (x + y) * Be R
  let v : ℝ := Sm * z * Bed R * D3
  have hu0 : 0 ≤ u :=
    mul_nonneg (mul_nonneg hSm (add_nonneg hx0 hy0)) (hBe R hR)
  have hv0 : 0 ≤ v :=
    mul_nonneg (mul_nonneg (mul_nonneg hSm hz0) (hBed R hR)) hD3
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ) ≤
        (u + v) ^ 2 := by
    intro σ
    have hfT :
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GT σ) ET := by rfl
    have hfU :
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) EU := by rfl
    have hsplit :
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET +
            ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU) := by
      rw [hfT, hfU, kernelContractionMonomialField_sub]
      exact operatorFieldComposition_sub (I := I) (M := M) g 2 2 2 _ _ _ _
    have hrDiff :
        covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g (GT - GU) σ) ≤
          Kr * (x + y) ^ 2 :=
      (hdecomposition (GT - GU) σ).trans
        (mul_le_mul_of_nonneg_left hGdiff hKr)
    have hrU :
        covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) ≤ Kr * z ^ 2 :=
      (hdecomposition GU σ).trans (mul_le_mul_of_nonneg_left hGU hKr)
    have hterm1 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET) ≤
          Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrDiff hCa) hET
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ET)
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg _)))
    have hterm2 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU)) ≤
          Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrU hCa) hEdiff
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ET - EU))
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg z)))
    have huSq :
        2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2) = u ^ 2 := by
      simp only [u, mul_pow, hSmSq]
      ring
    have hvSq :
        2 * (Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) = v ^ 2 := by
      simp only [v, mul_pow, hSmSq]
      ring
    rw [hsplit]
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g (GT - GU) σ) ET) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g GU σ) (ET - EU))) ≤
          2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 +
            Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
      _ = u ^ 2 + v ^ 2 := by rw [← huSq, ← hvSq]; ring
      _ ≤ (u + v) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hu0 hv0
  have hDAT :
      RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T =
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by rfl
  have hDAU :
      RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by rfl
  have hsplit :
      RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) -
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap) := by
    rw [hDAT, hDAU]
    abel
  have hDAraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (2 * (u + v)) ^ 2 := by
    rw [hsplit]
    refine (covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _).trans ?_
    have hpa := hmono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation
    have hpb := hmono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
                RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) +
            covariantJetNormSq (I := I) (M := M) g 2
              (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
                RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) ≤
          2 * ((u + v) ^ 2 + (u + v) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hpa hpb) (by norm_num)
      _ = (2 * (u + v)) ^ 2 := by ring
  have hApLe : Ap ≤ (1 + X) / 2 := by
    rw [← hApSq]
    nlinarith only [sq_nonneg (Ap - 1)]
  have hfac1 : Ap * (2 + Ap) ≤ 2 * (1 + X) := by
    rw [show Ap * (2 + Ap) = 2 * Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe]
  have hfac2 : 1 + Ap ≤ 2 * (1 + X) := by linarith only [hApLe, hX]
  have hfac3 : (1 + Ap) * Ap ≤ 2 * (1 + X) := by
    rw [show (1 + Ap) * Ap = Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe, hX]
  have hxlin : x ≤ 2 * Sg * Bd R * (1 + X) * D3 := by
    calc
      x = Sg * Bd R * (Ap * (2 + Ap)) * D3 := by simp only [x]; ring
      _ ≤ Sg * Bd R * (2 * (1 + X)) * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac1
            (mul_nonneg hSg (hBd R hR))) hD3
      _ = 2 * Sg * Bd R * (1 + X) * D3 := by ring
  have hylin : y ≤ 2 * Sg * Sd * (1 + X) * D3 := by
    calc
      y ≤ Sg * Sd * (2 * (1 + X)) * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac2 (mul_nonneg hSg hSd)) hD3
      _ = 2 * Sg * Sd * (1 + X) * D3 := by ring
  have hzlin : z ≤ 2 * Su * (1 + X) := by
    calc
      z = Su * ((1 + Ap) * Ap) := by simp only [z]; ring
      _ ≤ Su * (2 * (1 + X)) := mul_le_mul_of_nonneg_left hfac3 hSu
      _ = 2 * Su * (1 + X) := by ring
  have hxy : x + y ≤
      2 * Sg * (Bd R + Sd) * (1 + X) * D3 := by
    calc
      x + y ≤ 2 * Sg * Bd R * (1 + X) * D3 +
          2 * Sg * Sd * (1 + X) * D3 := add_le_add hxlin hylin
      _ = 2 * Sg * (Bd R + Sd) * (1 + X) * D3 := by ring
  have huLin : u ≤
      2 * Sm * (Sg * (Bd R + Sd) * Be R) * (1 + X) * D3 := by
    calc
      u ≤ Sm * (2 * Sg * (Bd R + Sd) * (1 + X) * D3) * Be R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxy hSm) (hBe R hR)
      _ = 2 * Sm * (Sg * (Bd R + Sd) * Be R) *
          (1 + X) * D3 := by ring
  have hvLin : v ≤
      2 * Sm * (Su * Bed R) * (1 + X) * D3 := by
    calc
      v ≤ Sm * (2 * Su * (1 + X)) * Bed R * D3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzlin hSm) (hBed R hR)) hD3
      _ = 2 * Sm * (Su * Bed R) * (1 + X) * D3 := by ring
  have huv : u + v ≤
      2 * Sm * (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
        (1 + X) * D3 := by
    calc
      u + v ≤
          2 * Sm * (Sg * (Bd R + Sd) * Be R) * (1 + X) * D3 +
            2 * Sm * (Su * Bed R) * (1 + X) * D3 :=
        add_le_add huLin hvLin
      _ = 2 * Sm * (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
          (1 + X) * D3 := by ring
  have hscale : 2 * (u + v) ≤ B R * (1 + X) * D3 := by
    calc
      2 * (u + v) ≤
          2 * (2 * Sm *
            (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
            (1 + X) * D3) :=
        mul_le_mul_of_nonneg_left huv (by norm_num)
      _ = B R * (1 + X) * D3 := by
        simp only [B]
        ring
  simpa only [X] using hDAraw.trans
    (pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hu0 hv0))
      hscale 2)

theorem RicciDeTurckLowOrder.exists_symmetricRicciTerm_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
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
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
            RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) ≤
        (B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨Ks, hKs, hsymm⟩ :=
    exists_ccInputSlotSymm_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨ρA, BA, hρA, hBA, haa⟩ :=
    exists_ricciQuadraticConnectionTerm_thirdOrder_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨BD, hBD, hda⟩ :=
    exists_ricciConnectionDerivativeTerm_thirdOrder_tame_difference_bound (I := I) (M := M) hDim g
  let Cs : ℝ := Real.sqrt (2 * Ks)
  let B : ℝ → ℝ := fun R => Cs * (2 * BA R + BD R)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ks := by
    simpa only [Cs] using
      Real.sq_sqrt (mul_nonneg (by norm_num) hKs)
  refine ⟨ρA, B, hρA, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg (mul_nonneg (by norm_num) (hBA R hR)) (hBD R hR))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s
  set P : SmoothCcTensor g 0 2 := s • T
  set Q : SmoothCcTensor g 0 2 := s • U
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [P, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [Q, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [gmT, P, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [gmU, Q, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [P, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [Q, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [show P = s • T by rfl, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [show Q = s • U by rfl, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
    rw [show P = s • T by rfl, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
  have hQ3 : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 := by
    rw [show Q = s • U by rfl, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g U) hs2).trans hU3
  have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D2 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (T - U)) hs2).trans hTU2
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρA := by
    rw [show P = s • T by rfl, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn)
  have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρA := by
    rw [show Q = s • U by rfl, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn)
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  let S : ℝ := D3 + D2 + N
  let SA : ℝ := BA R * (1 + A) ^ 2 * S
  let SD : ℝ := BD R * (1 + A ^ 2) * D3
  have hS : 0 ≤ S := by
    simp only [S]
    exact add_nonneg (add_nonneg hD3 hD2) hN
  have hSA0 : 0 ≤ SA :=
    mul_nonneg (mul_nonneg (hBA R hR) (sq_nonneg _)) hS
  have hSD0 : 0 ≤ SD :=
    mul_nonneg
      (mul_nonneg (hBD R hR) (add_nonneg (by norm_num) (sq_nonneg A))) hD3
  have hAA : covariantJetNormSq (I := I) (M := M) g 2
      (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) ≤ SA ^ 2 := by
    simpa only [SA, S] using
      haa gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ R A D2 D3 N
        hR hA hD2 hD3 hN hP2 hQ2 hP3 hQ3 hPQ2 hPQ3 hPn hQn hPQn
  have hDA : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
        RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) ≤ SD ^ 2 := by
    simpa only [SD] using
      hda gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ R A D3 hR hA hD3
        hP2 hQ2 hP3 hQ3 hPQ3
  have hlowT :
      RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT +
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P := rfl
  have hlowU :
      RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU +
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q := rfl
  have hlow :
      RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) := by
    rw [hlowT, hlowU]
    abel
  have hgood :
      RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := by
    change ccInputSlotSymm (I := I) (M := M) g
          (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P) -
        ccInputSlotSymm (I := I) (M := M) g
          (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q) = _
    rw [ccInputSlotSymm_sub, hlow]
  have hfac : (1 + A) ^ 2 ≤ 2 * (1 + A ^ 2) := by
    nlinarith only [sq_nonneg (A - 1)]
  have hD3S : D3 ≤ S := by
    simp only [S]
    calc
      D3 ≤ D3 + (D2 + N) := le_add_of_nonneg_right (add_nonneg hD2 hN)
      _ = D3 + D2 + N := by ring
  let W : ℝ := (2 * BA R + BD R) * (1 + A ^ 2) * S
  have hSAle : SA ≤ 2 * BA R * (1 + A ^ 2) * S := by
    simp only [SA]
    calc
      BA R * (1 + A) ^ 2 * S ≤ BA R * (2 * (1 + A ^ 2)) * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (hBA R hR)) hS
      _ = 2 * BA R * (1 + A ^ 2) * S := by ring
  have hSDle : SD ≤ BD R * (1 + A ^ 2) * S := by
    simp only [SD]
    exact mul_le_mul_of_nonneg_left hD3S
      (mul_nonneg (hBD R hR) (add_nonneg (by norm_num) (sq_nonneg A)))
  have hsum : SA + SD ≤ W := by
    calc
      SA + SD ≤ 2 * BA R * (1 + A ^ 2) * S +
          BD R * (1 + A ^ 2) * S := add_le_add hSAle hSDle
      _ = W := by simp only [W]; ring
  have hW0 : 0 ≤ W := by
    exact mul_nonneg
      (mul_nonneg
        (add_nonneg (mul_nonneg (by norm_num) (hBA R hR)) (hBD R hR))
        (add_nonneg (by norm_num) (sq_nonneg A))) hS
  rw [hgood]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q))) ≤
      Ks * covariantJetNormSq (I := I) (M := M) g 2
        ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := hsymm _
    _ ≤ Ks * (2 * (SA ^ 2 + SD ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hKs
      exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add hAA hDA) (by norm_num))
    _ ≤ Ks * (2 * (SA + SD) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sq_add_sq_le_sq_add_of_nonneg hSA0 hSD0) (by norm_num)) hKs
    _ ≤ Ks * (2 * W ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg hSA0 hSD0) hsum 2) (by norm_num)) hKs
    _ = (Cs * W) ^ 2 := by
      conv_rhs => rw [mul_pow, hCsSq]
      ring
    _ = (B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 := by
      simp only [B, W, S]
      apply congrArg (fun x : ℝ => x ^ 2)
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/RicciTerms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/LowerOrderTerms.lean ======
section


noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis (quartic_product_sum_le_interpolation_square
  three_term_sq_le_weighted_product)
open DifferentialGeometry.Analysis.Spectral (ccOperatorFieldComp ccTensorToHs ccTensorToHs_smul deTurckLieTopOrderPairingFamily
  lieCorrectionZeroMixedConnection lieCorrectionZeroRiemann lieCorrectionZeroVectorBundle pureTrace slotExtend slotExtendIter slotExtend_sub)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_lieCorrectionZeroMixedConnectionHalfRF_fourthOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (σlast : Equiv.Perm (Fin 4)),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g σlast -
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g σlast) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨Ca1, hCa1, happ1⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  obtain ⟨Ca2, hCa2, happ2⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Ca3, hCa3, happ3⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Ca4, hCa4, happ4⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 5 3
  obtain ⟨ρt2, Ct2, hρt2, hCt2, htp2⟩ :=
    RicciDeTurckLowOrder.trace2_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρt3, Ct3, hρt3, hCt3, htp3⟩ :=
    RicciDeTurckLowOrder.trace3_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρt4, Ct4, hρt4, hCt4, htp4⟩ :=
    RicciDeTurckLowOrder.trace4_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρb2, Bt2, hρb2, hBt2, htb2⟩ :=
    RicciDeTurckLowOrder.trace_two_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρb3, Bt3, hρb3, hBt3, htb3⟩ :=
    RicciDeTurckLowOrder.trace_three_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρb4, Bt4, hρb4, hBt4, htb4⟩ :=
    RicciDeTurckLowOrder.trace_four_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cip, hCip, hinterp⟩ := covariantJetNormSq_three_interpolation (I := I) (M := M) g 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hfr2 : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg _
  have hfr3 : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr 3
  set ρ : ℝ := min (min ρt2 (min ρt3 ρt4)) (min ρb2 (min ρb3 ρb4))
    with hρdef
  have hρ0 : 0 < ρ :=
    lt_min (lt_min hρt2 (lt_min hρt3 hρt4))
      (lt_min hρb2 (lt_min hρb3 hρb4))
  let S5b : ℝ → ℝ := fun R => fr ^ 2 * (Bm R) ^ 2
  let E3b : ℝ → ℝ := fun R => fr ^ 3 * (Bm R) ^ 2
  let S4b : ℝ → ℝ := fun R => Ca4 * Bt3 ^ 2 * S5b R
  let S3b : ℝ → ℝ := fun R => Ca3 * E3b R * S4b R
  let S2b : ℝ → ℝ := fun R => Ca2 * Bt4 ^ 2 * S3b R
  let M5 : ℝ → ℝ := fun R => 2 * (B0m R + B1m R) ^ 2 + 2 * (B1m R) ^ 2
  let D5c : ℝ → ℝ := fun R => fr ^ 2 * M5 R
  let E3d : ℝ → ℝ := fun R => fr ^ 3 * M5 R
  let K4 : ℝ → ℝ := fun R => Ca4 * Ct3 ^ 2 * S5b R
  let K5 : ℝ → ℝ := fun R => Ca4 * Bt3 ^ 2 * D5c R
  let K3 : ℝ → ℝ := fun R => Ca3 * E3d R * S4b R
  let K34 : ℝ → ℝ := fun R => Ca3 * E3b R * (2 * (K4 R + K5 R))
  let K2 : ℝ → ℝ := fun R => Ca2 * Ct4 ^ 2 * S3b R
  let K23 : ℝ → ℝ := fun R => Ca2 * Bt4 ^ 2 * (2 * (K3 R + K34 R))
  let K1 : ℝ → ℝ := fun R => Ca1 * Ct2 ^ 2 * S2b R
  let K12 : ℝ → ℝ := fun R => Ca1 * Bt2 ^ 2 * (2 * (K2 R + K23 R))
  let Bh : ℝ → ℝ := fun R => 2 * (K1 R + K12 R)
  let B0 : ℝ → ℝ := fun R => Real.sqrt (8 * Bh R)
  let B1 : ℝ → ℝ := fun R => Real.sqrt (8 * Bh R) * Cip * R
  have hS5b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S5b R := fun R hR =>
    mul_nonneg hfr2 (sq_nonneg _)
  have hE3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ E3b R := fun R hR =>
    mul_nonneg hfr3 (sq_nonneg _)
  have hS4b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S4b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hS3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S3b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3b R hR)) (hS4b R hR)
  have hS2b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S2b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hM5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5 R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (B0m R + B1m R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (B1m R) ^ 2 := by positivity
    simp only [M5]
    exact add_nonneg h1 h2
  have hD5c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D5c R := fun R hR =>
    mul_nonneg hfr2 (hM5 R hR)
  have hE3d : ∀ R : ℝ, 0 ≤ R → 0 ≤ E3d R := fun R hR =>
    mul_nonneg hfr3 (hM5 R hR)
  have hK4 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K4 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hK5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K5 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hD5c R hR)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3d R hR)) (hS4b R hR)
  have hK34 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K34 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3b R hR))
      (mul_nonneg (by norm_num) (add_nonneg (hK4 R hR) (hK5 R hR)))
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hK23 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K23 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK3 R hR) (hK34 R hR)))
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _)) (hS2b R hR)
  have hK12 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K12 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK2 R hR) (hK23 R hR)))
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := fun R hR => by
    simp only [Bh]
    exact mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK12 R hR))
  refine ⟨ρ, B0, B1, hρ0,
    fun R hR => by
      simp only [B0]
      exact Real.sqrt_nonneg _,
    fun R hR => by
      simp only [B1]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCip) hR, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn s hs σlast
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [hcQ, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP4 : covariantJetNormSq (I := I) (M := M) g 4 P ≤ A4 ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 4) g T) hs2).trans hT4
  have hQ4 : covariantJetNormSq (I := I) (M := M) g 4 Q ≤ A4 ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 4) g U) hs2).trans hU4
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (2 : ℕ) ≤ 3) (P - Q)).trans hPQ3
  have hball : ∀ ρ' : ℝ, ρ ≤ ρ' →
      (‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ' ∧
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ') := by
    intro ρ' hρ'
    constructor
    · rw [hcP, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using (hTn.trans hρ'))
    · rw [hcQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using (hUn.trans hρ'))
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  set a : ℝ := Real.sqrt (Cip * (R * A4)) with hadef
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hasq : a ^ 2 = Cip * (R * A4) :=
    Real.sq_sqrt (mul_nonneg hCip (mul_nonneg hR hA4))
  have hP3i : covariantJetNormSq (I := I) (M := M) g 3 P ≤ a ^ 2 := by
    rw [hasq]
    exact hinterp P R A4 hR hA4 hP2 hP4
  have hQ3i : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ a ^ 2 := by
    rw [hasq]
    exact hinterp Q R A4 hR hA4 hQ2 hQ4
  set pl2 : ℝ := (1 + a) ^ 2 with hpl2
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    simpa only [one_pow] using
      pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right ha0) 2
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : a ^ 2 ≤ pl2 := by
    rw [hpl2]
    exact pow_le_pow_left₀ ha0 (le_add_of_nonneg_left zero_le_one) 2
  set u : ℝ := D3 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hD3le : D3 ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_right (sq_nonneg N)
  have hD3u : D3 ^ 2 ≤ pl2 * u := by
    calc D3 ^ 2 ≤ u := hD3le
      _ = 1 * u := (one_mul u).symm
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_right hpl21 hu0
  have hNu : N ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_left (sq_nonneg D3)
  set mcdT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g with hmT
  set mcdU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g with hmU
  have hmbT : covariantJetNormSq (I := I) (M := M) g 2 mcdT ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmT P hPsymm hPtie hδ_le hδ0 hδP R a hR ha0 hP2 hP3i
    rw [hmT]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmbU : covariantJetNormSq (I := I) (M := M) g 2 mcdU ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmU Q hQsymm hQtie hδ_le hδ0 hδQ R a hR ha0 hQ2 hQ3i
    rw [hmU]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmpd : covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU) ≤
      M5 R * (pl2 * u) := by
    have h := hmcdp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R a D3 D3 hR ha0 hD3 hD3 hQ2 hP3i hPQ2 hPQ3
    rw [hmT, hmU]
    refine h.trans ?_
    have hstep : (B0m R * D3 + B1m R * D3 + B1m R * a * D3) ^ 2 ≤
        2 * (B0m R + B1m R) ^ 2 * D3 ^ 2 +
          2 * (B1m R) ^ 2 * (a ^ 2 * D3 ^ 2) := by
      have hre : B0m R * D3 + B1m R * D3 + B1m R * a * D3 =
          (B0m R + B1m R) * D3 + B1m R * a * D3 := by ring
      rw [hre]
      have hsq : ((B0m R + B1m R) * D3 + B1m R * a * D3) ^ 2 ≤
          2 * (((B0m R + B1m R) * D3) ^ 2 + (B1m R * a * D3) ^ 2) :=
        add_sq_le
      rw [mul_add] at hsq
      refine hsq.trans (le_of_eq ?_)
      ring
    refine hstep.trans ?_
    have hA2D : a ^ 2 * D3 ^ 2 ≤ pl2 * u := by
      have h1 : a ^ 2 * D3 ^ 2 ≤ pl2 * D3 ^ 2 :=
        mul_le_mul_of_nonneg_right hplA2 (sq_nonneg _)
      have h2 : pl2 * D3 ^ 2 ≤ pl2 * u :=
        mul_le_mul_of_nonneg_left hD3le hpl20
      exact h1.trans h2
    have e1 : 2 * (B0m R + B1m R) ^ 2 * D3 ^ 2 ≤
        2 * (B0m R + B1m R) ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hD3u (by positivity)
    have e2 : 2 * (B1m R) ^ 2 * (a ^ 2 * D3 ^ 2) ≤
        2 * (B1m R) ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hA2D (by positivity)
    have hM5eq : M5 R * (pl2 * u) =
        2 * (B0m R + B1m R) ^ 2 * (pl2 * u) +
          2 * (B1m R) ^ 2 * (pl2 * u) := by
      simp only [M5]
      ring
    rw [hM5eq]
    exact add_le_add e1 e2
  have hρc : ρ ≤ ρt2 ∧ ρ ≤ ρt3 ∧ ρ ≤ ρt4 ∧ ρ ≤ ρb2 ∧ ρ ≤ ρb3 ∧
      ρ ≤ ρb4 := by
    rw [hρdef]
    exact ⟨
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have htrp : ∀ (p : ℕ) (Cp : ℝ) (ρp' : ℝ),
      (∀ (T' U' : SmoothCcTensor g 0 2)
        (gT' gU' : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T' y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g U' y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ ρp' →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U'‖ ≤ ρp' →
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT' p -
              pureTrace (I := I) (M := M) g gU' p) ≤
          (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T' - U')‖) ^ 2) →
      0 ≤ Cp → ρ ≤ ρp' →
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmT p -
            pureTrace (I := I) (M := M) g gmU p) ≤
        Cp ^ 2 * u := by
    intro p Cp ρp' hpair hCp hρp'
    obtain ⟨hPn, hQn⟩ := hball ρp' hρp'
    have h := hpair P Q gmT gmU hPtie hQtie hPn hQn
    refine h.trans ?_
    have h1 : Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖ ≤ Cp * N :=
      mul_le_mul_of_nonneg_left hPQn hCp
    have h2 : (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖) ^ 2 ≤ (Cp * N) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _)) h1 2
    refine h2.trans ?_
    have he : (Cp * N) ^ 2 = Cp ^ 2 * N ^ 2 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hNu (sq_nonneg Cp)
  have htrb : ∀ (p : ℕ) (Bp : ℝ) (ρp' : ℝ),
      (∀ (T' : SmoothCcTensor g 0 2)
        (gT' : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T' y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ ρp' →
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT' p) ≤ Bp ^ 2) →
      ρ ≤ ρp' →
      (covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmT p) ≤ Bp ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmU p) ≤ Bp ^ 2) := by
    intro p Bp ρp' hbdd hρp'
    obtain ⟨hPn, hQn⟩ := hball ρp' hρp'
    exact ⟨hbdd P gmT hPtie hPn, hbdd Q gmU hQtie hQn⟩
  have htp2' := htrp 2 Ct2 ρt2 htp2 hCt2 hρc.1
  have htp3' := htrp 3 Ct3 ρt3 htp3 hCt3 hρc.2.1
  have htp4' := htrp 4 Ct4 ρt4 htp4 hCt4 hρc.2.2.1
  have htb2' := htrb 2 Bt2 ρb2 htb2 hρc.2.2.2.1
  have htb3' := htrb 3 Bt3 ρb3 htb3 hρc.2.2.2.2.1
  have htb4' := htrb 4 Bt4 ρb4 htb4 hρc.2.2.2.2.2
  set S5T : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdT with hS5Tdef
  set S5U : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdU with hS5Udef
  set S4T : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace (I := I) (M := M) g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5T
    with hS4Tdef
  set S4U : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace (I := I) (M := M) g gmU 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5U
    with hS4Udef
  set E3T : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdT with hE3Tdef
  set E3U : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdU with hE3Udef
  set S3T : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T with hS3Tdef
  set S3U : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U with hS3Udef
  set S2T : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace (I := I) (M := M) g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3T
    with hS2Tdef
  set S2U : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace (I := I) (M := M) g gmU 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3U
    with hS2Udef
  have hHalfT : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace (I := I) (M := M) g gmT 2 σlast) S2T := rfl
  have hHalfU : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace (I := I) (M := M) g gmU 2 σlast) S2U := rfl
  have hS5T2 : covariantJetNormSq (I := I) (M := M) g 2 S5T ≤ S5b R * pl2 := by
    rw [hS5Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * ((Bm R) ^ 2 * pl2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmbT hfr) hfr
      _ = S5b R * pl2 := by
        simp only [S5b]
        ring
  have hE3T2 : covariantJetNormSq (I := I) (M := M) g 2 E3T ≤ E3b R * pl2 := by
    rw [hE3Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdT))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbT hfr) hfr) hfr
      _ = E3b R * pl2 := by
        simp only [E3b]
        ring
  have hE3U2 : covariantJetNormSq (I := I) (M := M) g 2 E3U ≤ E3b R * pl2 := by
    rw [hE3Udef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbU hfr) hfr) hfr
      _ = E3b R * pl2 := by
        simp only [E3b]
        ring
  have hpl2u : 0 ≤ pl2 * u := mul_nonneg hpl20 hu0
  have hS4T2 : covariantJetNormSq (I := I) (M := M) g 2 S4T ≤ S4b R * pl2 := by
    rw [hS4Tdef]
    refine (happ4 _ S5T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 3 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.1
    calc
      Ca4 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace (I := I) (M := M) g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) *
        covariantJetNormSq (I := I) (M := M) g 2 S5T ≤
        Ca4 * Bt3 ^ 2 * (S5b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa4) hS5T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa4 (sq_nonneg _))
      _ = S4b R * pl2 := by
        simp only [S4b]
        ring
  have hS3T2 : covariantJetNormSq (I := I) (M := M) g 2 S3T ≤
      S3b R * (pl2 * pl2) := by
    rw [hS3Tdef]
    refine (happ3 E3T S4T).trans ?_
    calc
      Ca3 * covariantJetNormSq (I := I) (M := M) g 2 E3T *
        covariantJetNormSq (I := I) (M := M) g 2 S4T ≤
        Ca3 * (E3b R * pl2) * (S4b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hE3T2 hCa3) hS4T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa3 (mul_nonneg (hE3b R hR) hpl20))
      _ = S3b R * (pl2 * pl2) := by
        simp only [S3b]
        ring
  have hS2T2 : covariantJetNormSq (I := I) (M := M) g 2 S2T ≤
      S2b R * (pl2 * pl2) := by
    rw [hS2Tdef]
    refine (happ2 _ S3T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 4 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.1
    calc
      Ca2 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace (I := I) (M := M) g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) *
        covariantJetNormSq (I := I) (M := M) g 2 S3T ≤
        Ca2 * Bt4 ^ 2 * (S3b R * (pl2 * pl2)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa2) hS3T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa2 (sq_nonneg _))
      _ = S2b R * (pl2 * pl2) := by
        simp only [S2b]
        ring
  have hdel5 : S5T - S5U =
      slotExtend (I := I) (M := M) g 1 4
        (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) := by
    rw [hS5Tdef, hS5Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdU =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdU) from rfl,
      slotExtend_sub, slotExtend_sub]
  have hd5 : covariantJetNormSq (I := I) (M := M) g 2 (S5T - S5U) ≤
      D5c R * (pl2 * u) := by
    rw [hdel5]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * (M5 R * (pl2 * u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmpd hfr) hfr
      _ = D5c R * (pl2 * u) := by
        simp only [D5c]
        ring
  have htrd3 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace (I := I) (M := M) g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour -
        reindexedPureTrace (I := I) (M := M) g gmU 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) ≤
      Ct3 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp3'
  have hd4 : covariantJetNormSq (I := I) (M := M) g 2 (S4T - S4U) ≤
      2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
    rw [hS4Tdef, hS4Udef]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 3 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca4 * (Ct3 ^ 2 * u) * (S5b R * pl2) +
            Ca4 * Bt3 ^ 2 * (D5c R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 5 3
          Ca4 (Ct3 ^ 2 * u) (S5b R * pl2) (Bt3 ^ 2)
          (D5c R * (pl2 * u)) hCa4 _ _ _ _ happ4 htrd3 hS5T2 htr hd5
      _ = 2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
        simp only [K4, K5]
        ring
  have hdelE3 : E3T - E3U =
      slotExtend (I := I) (M := M) g 2 5
        (slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) := by
    rw [hE3Tdef, hE3Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) from rfl,
      slotExtend_sub, slotExtend_sub, slotExtend_sub]
  have hdE32 : covariantJetNormSq (I := I) (M := M) g 2 (E3T - E3U) ≤
      E3d R * (pl2 * u) := by
    rw [hdelE3]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr *
          covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * (M5 R * (pl2 * u)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmpd hfr) hfr) hfr
      _ = E3d R * (pl2 * u) := by
        simp only [E3d]
        ring
  have hd3 : covariantJetNormSq (I := I) (M := M) g 2 (S3T - S3U) ≤
      2 * (K3 R * ((pl2 * pl2) * u) + K34 R * ((pl2 * pl2) * u)) := by
    rw [hS3Tdef, hS3Udef]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca3 * (E3d R * (pl2 * u)) * (S4b R * pl2) +
            Ca3 * (E3b R * pl2) *
              (2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 3 6
          Ca3 (E3d R * (pl2 * u)) (S4b R * pl2) (E3b R * pl2)
          (2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)))
          hCa3 _ _ _ _ happ3 hdE32 hS4T2 hE3U2 hd4
      _ = 2 * (K3 R * ((pl2 * pl2) * u) +
          K34 R * ((pl2 * pl2) * u)) := by
        simp only [K3, K34]
        ring
  have htrd4 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace (I := I) (M := M) g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne -
        reindexedPureTrace (I := I) (M := M) g gmU 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) ≤
      Ct4 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp4'
  have hd2 : covariantJetNormSq (I := I) (M := M) g 2 (S2T - S2U) ≤
      2 * (K2 R * ((pl2 * pl2) * u) + K23 R * ((pl2 * pl2) * u)) := by
    rw [hS2Tdef, hS2Udef]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 4 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca2 * (Ct4 ^ 2 * u) * (S3b R * (pl2 * pl2)) +
            Ca2 * Bt4 ^ 2 * (2 * (K3 R * ((pl2 * pl2) * u) +
              K34 R * ((pl2 * pl2) * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 6 4
          Ca2 (Ct4 ^ 2 * u) (S3b R * (pl2 * pl2)) (Bt4 ^ 2)
          (2 * (K3 R * ((pl2 * pl2) * u) + K34 R * ((pl2 * pl2) * u)))
          hCa2 _ _ _ _ happ2 htrd4 hS3T2 htr hd3
      _ = 2 * (K2 R * ((pl2 * pl2) * u) +
          K23 R * ((pl2 * pl2) * u)) := by
        simp only [K2, K23]
        ring
  have htrd2 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace (I := I) (M := M) g gmT 2 σlast -
        reindexedPureTrace (I := I) (M := M) g gmU 2 σlast) ≤
      Ct2 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp2'
  have hhalf : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast) ≤
      Bh R * ((pl2 * pl2) * u) := by
    rw [hHalfT, hHalfU]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 2 2
      σlast).le.trans htb2'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca1 * (Ct2 ^ 2 * u) * (S2b R * (pl2 * pl2)) +
            Ca1 * Bt2 ^ 2 * (2 * (K2 R * ((pl2 * pl2) * u) +
              K23 R * ((pl2 * pl2) * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 4 2
          Ca1 (Ct2 ^ 2 * u) (S2b R * (pl2 * pl2)) (Bt2 ^ 2)
          (2 * (K2 R * ((pl2 * pl2) * u) + K23 R * ((pl2 * pl2) * u)))
          hCa1 _ _ _ _ happ1 htrd2 hS2T2 htr hd2
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh, K1, K12]
        ring
  refine hhalf.trans ?_
  rw [hpl2, hu]
  simp only [B0, B1]
  exact quartic_product_sum_le_interpolation_square (hBhnn R hR) hCip hR hA hA4 hD2 hD3 hD4 hN hasq

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroMixedConnection_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnection (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
            lieCorrectionZeroMixedConnection (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 :=
 by
  obtain ⟨ρ, Bp0, Bp1, hρ, hBp0, hBp1, hhalf⟩ :=
    exists_lieCorrectionZeroMixedConnectionHalfRF_fourthOrder_tame_difference_bound (I := I) (M := M) hDim g
  refine ⟨ρ, fun R => 4 * Bp0 R, fun R => 4 * Bp1 R, hρ,
    fun R hR => by
      have := hBp0 R hR
      linarith,
    fun R hR => by
      have := hBp1 R hR
      linarith, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn s hs
  have hh1 := hhalf T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn hs
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have hh2 := hhalf T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn hs
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g
      (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g]
  have hform :
      lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
        lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g
          (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g =
      (2 : ℝ) •
        ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
              DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
          lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
              DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
          lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) := by
    simp only [lieCorrectionZeroMixedConnectionExpansion]
    module
  rw [hform, covariantJetNormSq_smul]
  have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 2
    (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
          DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
          DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
    (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
          (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
          (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
  calc
    (2 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 (_ + _) ≤
      (2 : ℝ) ^ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 _ +
        covariantJetNormSq (I := I) (M := M) g 2 _)) :=
      mul_le_mul_of_nonneg_left hadd (by positivity)
    _ ≤ (2 : ℝ) ^ 2 * (2 *
        ((Bp0 R * (1 + A) * (D4 + D3 + D2 + N) +
            Bp1 R * A4 * (D3 + N)) ^ 2 +
          (Bp0 R * (1 + A) * (D4 + D3 + D2 + N) +
            Bp1 R * A4 * (D3 + N)) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hh1 hh2) (by norm_num)) (by norm_num)
    _ = (4 * Bp0 R * (1 + A) * (D4 + D3 + D2 + N) +
        4 * Bp1 R * A4 * (D3 + N)) ^ 2 := by
      ring

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
            lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 :=
 by
  obtain ⟨ρ, C, hρ, hC, hriem⟩ :=
    DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound
      (I := I) (M := M) hDim g
  refine ⟨ρ, fun _ => C, fun _ => 0, hρ,
    fun _ _ => hC, fun _ _ => le_refl 0, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
  have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ := by
    rw [hcP, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn)
  have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ := by
    rw [hcQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn)
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  refine (hriem P Q gmT gmU hPtie hQtie hPn hQn).trans ?_
  have hstep : C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤
      C * N := mul_le_mul_of_nonneg_left hPQn hC
  refine (pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _)) hstep 2).trans ?_
  have hbig : C * N ≤ C * (1 + A) * (D4 + D3 + D2 + N) + 0 * A4 * (D3 + N) := by
    have hin : N ≤ (1 + A) * (D4 + D3 + D2 + N) := by
      have hbase : 0 ≤ D4 + D3 + D2 + N :=
        add_nonneg (add_nonneg (add_nonneg hD4 hD3) hD2) hN
      have hone : 1 ≤ 1 + A := by linarith only [hA]
      calc
        N ≤ D4 + D3 + D2 + N := by linarith only [hD2, hD3, hD4]
        _ = 1 * (D4 + D3 + D2 + N) := by ring
        _ ≤ (1 + A) * (D4 + D3 + D2 + N) :=
          mul_le_mul_of_nonneg_right hone hbase
    simpa only [zero_mul, add_zero, mul_assoc] using mul_le_mul_of_nonneg_left hin hC
  exact pow_le_pow_left₀ (mul_nonneg hC hN) hbig 2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem pair_sum_sq_le
    {b A D N : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hN : 0 ≤ N) :
    b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D ^ 2 + N ^ 2)) ≤
      (Real.sqrt (2 * b) * (1 + A) ^ 2 * (D + N)) ^ 2 := by
  have hfac : 0 ≤ (1 + A) ^ 2 * (1 + A) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : D ^ 2 + N ^ 2 ≤ (D + N) ^ 2 := by
    nlinarith only [mul_nonneg hD hN]
  have hcore :
      b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D ^ 2 + N ^ 2)) ≤
        b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D + N) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum hfac) hb
  refine hcore.trans ?_
  have hnonneg :
      0 ≤ b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D + N) ^ 2) :=
    mul_nonneg hb (mul_nonneg hfac (sq_nonneg _))
  have hsqrt : Real.sqrt (2 * b) ^ 2 = 2 * b :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hb)
  calc
    b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D + N) ^ 2) ≤
        2 * (b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D + N) ^ 2)) := by
      linarith
    _ = (Real.sqrt (2 * b) * (1 + A) ^ 2 * (D + N)) ^ 2 := by
      rw [mul_pow, mul_pow, hsqrt]
      ring

theorem RicciDeTurckLowOrder.exists_deTurckLieCovariantDerivative_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
              lieDecompositionQ lieDecompositionEps s) -
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
              lieDecompositionQ lieDecompositionEps s)) ≤
        (B R * (1 + A) ^ 2 * (D3 + N)) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  obtain ⟨ρp, Cp, hρp, hCp, hlcvp⟩ :=
    RicciDeTurckLowOrder.pairTrace_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρb, Bp, hρb, hBp, hlcvb⟩ :=
    RicciDeTurckLowOrder.pair_trace_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨Dx, hDx, hcovb⟩ := exists_deTurckLieCovariantDerivativeRemainderPairTrace_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Cx, hCx, hcovp⟩ := exists_deTurckLieCovariantDerivativeRemainderPairTrace_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  let Bh : ℝ → ℝ := fun R =>
    2 * (Ca * Cp ^ 2 * Dx R + Ca * Bp ^ 2 * Cx R)
  let B : ℝ → ℝ := fun R => Real.sqrt (2 * Bh R)
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := by
    intro R hR
    have h1 : (0 : ℝ) ≤ Ca * Cp ^ 2 * Dx R :=
      mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hDx R hR)
    have h2 : (0 : ℝ) ≤ Ca * Bp ^ 2 * Cx R :=
      mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hCx R hR)
    simp only [Bh]
    linarith
  refine ⟨min ρp ρb, B, lt_min hρp hρb,
    fun R hR => by
      simp only [B]
      exact Real.sqrt_nonneg _, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
  have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρp := by
    rw [hcP, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn.trans (min_le_left _ _))
  have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρp := by
    rw [hcQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn.trans (min_le_left _ _))
  have hQnb : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρb := by
    rw [hcQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn.trans (min_le_right _ _))
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  let pl2 : ℝ := (1 + A) ^ 2
  have hpl20 : 0 ≤ pl2 := by simp only [pl2]; positivity
  have hpl4 : 0 ≤ pl2 * pl2 := mul_nonneg hpl20 hpl20
  let u : ℝ := D3 ^ 2 + N ^ 2
  have hu0 : 0 ≤ u := by simp only [u]; positivity
  have hD3le : D3 ^ 2 ≤ u := by simp only [u]; linarith [sq_nonneg N]
  have hNu : N ^ 2 ≤ u := by simp only [u]; linarith [sq_nonneg D3]
  have hUT :
      deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmT g -
        deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M)
          g T hδT hδZ
            ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
              Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                Equiv.swap (0 : Fin 4) 1,
              Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
            ![(-1 : ℝ), -1, 1] s =
      (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT)
        (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) := by
    rw [hgmT]
    exact lieCov_residual (I := I) (M := M) g T hδ_lt hδT hδZ hT hs
  have hUU :
      deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmU g -
        deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M)
          g U hδU hδZ
            ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
              Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                Equiv.swap (0 : Fin 4) 1,
              Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
            ![(-1 : ℝ), -1, 1] s =
      (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
        (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) := by
    rw [hgmU]
    exact lieCov_residual (I := I) (M := M) g U hδ_lt hδU hδZ hU hs
  rw [deTurckLieEdgePairingFamily_eq_deTurckLieCovariantDerivativeExpansionPairTraceFamily (I := I) (M := M) g T hδT hδZ s,
    deTurckLieEdgePairingFamily_eq_deTurckLieCovariantDerivativeExpansionPairTraceFamily (I := I) (M := M) g U hδU hδZ s, hUT, hUU]
  have htel :
      (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT)
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) -
        (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) =
      (-1 : ℝ) • (ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
            cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) +
        ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
            rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)))) := by
    simpa only [smul_sub] using
      congrArg (fun Z => (-1 : ℝ) • Z)
        (operatorFieldComposition_sub (I := I) (M := M) g 2 6 2 _ _ _ _)
  rw [htel, covariantJetNormSq_smul, neg_one_sq, one_mul]
  have hPairD : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
        cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU) ≤ (Cp * N) ^ 2 := by
    refine (hlcvp P Q gmT gmU hPtie hQtie hPn hQn).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hPQn hCp) 2
  have hPairU : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU) ≤ Bp ^ 2 :=
    hlcvb Q gmU hQtie hQnb
  have hXT : covariantJetNormSq (I := I) (M := M) g 2
      (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
        (slotExtendIter (I := I) (M := M) g 0 4 2
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) ≤
      Dx R * (pl2 * pl2) := by
    refine (hcovb T hT hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 hs).trans
      (le_of_eq ?_)
    simp only [pl2]
    ring
  have hXD : covariantJetNormSq (I := I) (M := M) g 2
      (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
        rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) ≤
      Cx R * ((pl2 * pl2) * D3 ^ 2) := by
    refine (hcovp T U hT hU hδ_le hδ0 hδT hδU hδZ R A D3 hR hA hD3
      hT2 hU2 hT3 hU3 hTU3 hs).trans (le_of_eq ?_)
    simp only [pl2]
    ring
  have hc1 : (0 : ℝ) ≤ Ca * Cp ^ 2 * Dx R :=
    mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hDx R hR)
  have hc2 : (0 : ℝ) ≤ Ca * Bp ^ 2 * Cx R :=
    mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hCx R hR)
  have hT1 : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
          cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
        (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)))) ≤
      Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * u) := by
    refine (happ _ _).trans ?_
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hPairD hCa) hXT
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hCa (sq_nonneg _))
    refine hstep.trans ?_
    calc
      Ca * (Cp * N) ^ 2 * (Dx R * (pl2 * pl2)) =
          Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * N ^ 2) := by ring
      _ ≤ Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hNu hpl4) hc1
  have hT2b : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
        (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
          rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)))) ≤
      Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * u) := by
    refine (happ _ _).trans ?_
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hPairU hCa) hXD
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hCa (sq_nonneg _))
    refine hstep.trans ?_
    calc
      Ca * Bp ^ 2 * (Cx R * ((pl2 * pl2) * D3 ^ 2)) =
          Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * D3 ^ 2) := by ring
      _ ≤ Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD3le hpl4) hc2
  have hwhole : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
            cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) +
        ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
            rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)))) ≤
      Bh R * ((pl2 * pl2) * u) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ + _) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 _ +
            covariantJetNormSq (I := I) (M := M) g 2 _) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * (Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * u) +
          Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * u)) := by
        linarith [hT1, hT2b]
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh]
        ring
  refine hwhole.trans ?_
  simp only [pl2, u, B]
  exact pair_sum_sq_le (hBhnn R hR) hD3 hN

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (D2 D3 N : ℝ),
        0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
            lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤
        (C * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hriem⟩ :=
    DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound
      (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    D2 D3 N hD2 hD3 hN hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [gmT, P, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [gmU, Q, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
  have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ := by
    rw [show P = s • T by rfl, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn)
  have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ := by
    rw [show Q = s • U by rfl, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn)
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  refine (hriem P Q gmT gmU hPtie hQtie hPn hQn).trans ?_
  have hstep : C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤
      C * N := mul_le_mul_of_nonneg_left hPQn hC
  refine (pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _)) hstep 2).trans ?_
  have hNle : N ≤ D3 + D2 + N := by linarith
  exact pow_le_pow_left₀ (mul_nonneg hC hN)
    (mul_le_mul_of_nonneg_left hNle hC) 2

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroVectorBundle_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundle (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
            lieCorrectionZeroVectorBundle (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤
        (B R * (1 + A) ^ 2 * (D3 + N)) ^ 2 := by
  obtain ⟨Cout, hCout, happOut⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  obtain ⟨Cin, hCin, happIn⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 1 4
  obtain ⟨Cipp, hCipp, happIp⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 1
  obtain ⟨Cw, hCw, happW⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  obtain ⟨ρt1, Ct1, hρt1, hCt1, htp1⟩ :=
    RicciDeTurckLowOrder.trace1_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρb1, Bt1, hρb1, hBt1, htb1⟩ :=
    RicciDeTurckLowOrder.trace_one_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρt2, Ct2, hρt2, hCt2, htp2⟩ :=
    RicciDeTurckLowOrder.trace2_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρb2, Bt2, hρb2, hBt2, htb2⟩ :=
    RicciDeTurckLowOrder.trace_two_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨W0, W1, hW0, hW1, hwxip⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bs, hBs, hwxib⟩ := exists_metricLoweredConnectionDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hfr2 : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg _
  set Jp : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g)
    with hJpdef
  have hJp : 0 ≤ Jp := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  set ρ : ℝ := min (min ρt1 ρb1) (min ρt2 ρb2) with hρdef
  have hρ0 : 0 < ρ :=
    lt_min (lt_min hρt1 hρb1) (lt_min hρt2 hρb2)
  let Cs : ℝ → ℝ := fun R => (Bs R) ^ 2
  let M5 : ℝ → ℝ := fun R => 2 * (B0m R + B1m R) ^ 2 + 2 * (B1m R) ^ 2
  let M5w : ℝ → ℝ := fun R => 2 * (W0 R + W1 R) ^ 2 + 2 * (W1 R) ^ 2
  let Wb : ℝ → ℝ := fun R => Cw * Bt1 ^ 2 * Cs R
  let Wm : ℝ → ℝ := fun R =>
    2 * (Cw * Ct1 ^ 2 * Cs R + Cw * Bt1 ^ 2 * M5w R)
  let Ib : ℝ → ℝ := fun R => Cipp * Jp * fr ^ 2 * Wb R
  let Im : ℝ → ℝ := fun R => Cipp * Jp * fr ^ 2 * Wm R
  let Vb : ℝ → ℝ := fun R => fr * (Bm R) ^ 2
  let Vd : ℝ → ℝ := fun R => fr * M5 R
  let Sin : ℝ → ℝ := fun R => Cin * Vb R * Ib R
  let Kv : ℝ → ℝ := fun R => Cin * Vd R * Ib R
  let Ki : ℝ → ℝ := fun R => Cin * Vb R * Im R
  let K1 : ℝ → ℝ := fun R => Cout * Ct2 ^ 2 * Sin R
  let K2 : ℝ → ℝ := fun R => Cout * Bt2 ^ 2 * (2 * (Kv R + Ki R))
  let Bh : ℝ → ℝ := fun R => 4 * (2 * (K1 R + K2 R))
  let B : ℝ → ℝ := fun R => Real.sqrt (2 * Bh R)
  have hCs : ∀ R : ℝ, 0 ≤ R → 0 ≤ Cs R := fun R hR => sq_nonneg _
  have hM5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5 R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (B0m R + B1m R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (B1m R) ^ 2 := by positivity
    simp only [M5]
    exact add_nonneg h1 h2
  have hM5w : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5w R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (W0 R + W1 R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (W1 R) ^ 2 := by positivity
    simp only [M5w]
    exact add_nonneg h1 h2
  have hWb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Wb R := fun R hR =>
    mul_nonneg (mul_nonneg hCw (sq_nonneg _)) (hCs R hR)
  have hWm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Wm R := fun R hR => by
    have h1 : (0 : ℝ) ≤ Cw * Ct1 ^ 2 * Cs R :=
      mul_nonneg (mul_nonneg hCw (sq_nonneg _)) (hCs R hR)
    have h2 : (0 : ℝ) ≤ Cw * Bt1 ^ 2 * M5w R :=
      mul_nonneg (mul_nonneg hCw (sq_nonneg _)) (hM5w R hR)
    simp only [Wm]
    exact mul_nonneg (by norm_num) (add_nonneg h1 h2)
  have hIb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ib R := fun R hR =>
    mul_nonneg (mul_nonneg (mul_nonneg hCipp hJp) hfr2) (hWb R hR)
  have hIm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Im R := fun R hR =>
    mul_nonneg (mul_nonneg (mul_nonneg hCipp hJp) hfr2) (hWm R hR)
  have hVb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Vb R := fun R hR =>
    mul_nonneg hfr (sq_nonneg _)
  have hVd : ∀ R : ℝ, 0 ≤ R → 0 ≤ Vd R := fun R hR =>
    mul_nonneg hfr (hM5 R hR)
  have hSin : ∀ R : ℝ, 0 ≤ R → 0 ≤ Sin R := fun R hR =>
    mul_nonneg (mul_nonneg hCin (hVb R hR)) (hIb R hR)
  have hKv : ∀ R : ℝ, 0 ≤ R → 0 ≤ Kv R := fun R hR =>
    mul_nonneg (mul_nonneg hCin (hVd R hR)) (hIb R hR)
  have hKi : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ki R := fun R hR =>
    mul_nonneg (mul_nonneg hCin (hVb R hR)) (hIm R hR)
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCout (sq_nonneg _)) (hSin R hR)
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCout (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hKv R hR) (hKi R hR)))
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := fun R hR => by
    simp only [Bh]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK2 R hR)))
  refine ⟨ρ, B, hρ0,
    fun R hR => by
      simp only [B]
      exact Real.sqrt_nonneg _, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [hcQ, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
  have hQ3 : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g U) hs2).trans hU3
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (2 : ℕ) ≤ 3) (P - Q)).trans hPQ3
  have hball : ∀ ρ' : ℝ, ρ ≤ ρ' →
      (‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ' ∧
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ') := by
    intro ρ' hρ'
    constructor
    · rw [hcP, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using (hTn.trans hρ'))
    · rw [hcQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using (hUn.trans hρ'))
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  set a : ℝ := A with hadef
  have ha0 : 0 ≤ a := by rw [hadef]; exact hA
  have hP3i : covariantJetNormSq (I := I) (M := M) g 3 P ≤ a ^ 2 := by
    rw [hadef]
    exact hP3
  have hQ3i : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ a ^ 2 := by
    rw [hadef]
    exact hQ3
  set pl2 : ℝ := (1 + a) ^ 2 with hpl2
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right ha0) 2
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : a ^ 2 ≤ pl2 := by
    rw [hpl2]
    exact pow_le_pow_left₀ ha0 (le_add_of_nonneg_left (by norm_num)) 2
  set u : ℝ := D3 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hD3le : D3 ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_right (sq_nonneg N)
  have hD3u : D3 ^ 2 ≤ pl2 * u := by
    calc D3 ^ 2 ≤ u := hD3le
      _ = 1 * u := (one_mul u).symm
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_right hpl21 hu0
  have hNu : N ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_left (sq_nonneg D3)
  have hpl2u : 0 ≤ pl2 * u := mul_nonneg hpl20 hu0
  set mcdT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g with hmT
  set mcdU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g with hmU
  set cdT : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g gmT with hcdT
  set cdU : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g gmU with hcdU
  set Tr1T : SmoothCcTensor g 3 1 :=
    reindexedPureTrace (I := I) (M := M) g gmT 1 (Equiv.refl (Fin 3)) with hTr1T
  set Tr1U : SmoothCcTensor g 3 1 :=
    reindexedPureTrace (I := I) (M := M) g gmU 1 (Equiv.refl (Fin 3)) with hTr1U
  set WT : SmoothCcTensor g 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g gmT g with hWTdef
  set WU : SmoothCcTensor g 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g gmU g with hWUdef
  set IpT : SmoothCcTensor g 2 1 := ipLowCc (I := I) (M := M) g WT with hIpT
  set IpU : SmoothCcTensor g 2 1 := ipLowCc (I := I) (M := M) g WU with hIpU
  set VmT : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gmT with hVmT
  set VmU : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gmU with hVmU
  set LvT : SmoothCcTensor g 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g gmT with hLvT
  set LvU : SmoothCcTensor g 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g gmU with hLvU
  set InT : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 1 4 VmT IpT with hInT
  set InU : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 1 4 VmU IpU with hInU
  have hρc : ρ ≤ ρt1 ∧ ρ ≤ ρb1 ∧ ρ ≤ ρt2 ∧ ρ ≤ ρb2 := by
    rw [hρdef]
    exact ⟨
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have htrp : ∀ (p : ℕ) (Cp : ℝ) (ρp' : ℝ),
      (∀ (T' U' : SmoothCcTensor g 0 2)
        (gT' gU' : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T' y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g U' y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ ρp' →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U'‖ ≤ ρp' →
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT' p -
              pureTrace (I := I) (M := M) g gU' p) ≤
          (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T' - U')‖) ^ 2) →
      0 ≤ Cp → ρ ≤ ρp' →
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmT p -
            pureTrace (I := I) (M := M) g gmU p) ≤
        Cp ^ 2 * u := by
    intro p Cp ρp' hpair hCp hρp'
    obtain ⟨hPn, hQn⟩ := hball ρp' hρp'
    have h := hpair P Q gmT gmU hPtie hQtie hPn hQn
    refine h.trans ?_
    have h1 : Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖ ≤ Cp * N :=
      mul_le_mul_of_nonneg_left hPQn hCp
    have h2 : (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖) ^ 2 ≤ (Cp * N) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _)) h1 2
    refine h2.trans ?_
    have he : (Cp * N) ^ 2 = Cp ^ 2 * N ^ 2 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hNu (sq_nonneg Cp)
  have htrb : ∀ (p : ℕ) (Bp : ℝ) (ρp' : ℝ),
      (∀ (T' : SmoothCcTensor g 0 2)
        (gT' : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T' y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ ρp' →
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT' p) ≤ Bp ^ 2) →
      ρ ≤ ρp' →
      (covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmT p) ≤ Bp ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmU p) ≤ Bp ^ 2) := by
    intro p Bp ρp' hbdd hρp'
    obtain ⟨hPn, hQn⟩ := hball ρp' hρp'
    exact ⟨hbdd P gmT hPtie hPn, hbdd Q gmU hQtie hQn⟩
  have htp1' := htrp 1 Ct1 ρt1 htp1 hCt1 hρc.1
  have htb1' := htrb 1 Bt1 ρb1 htb1 hρc.2.1
  have htp2' := htrp 2 Ct2 ρt2 htp2 hCt2 hρc.2.2.1
  have htb2' := htrb 2 Bt2 ρb2 htb2 hρc.2.2.2
  have hmbT : covariantJetNormSq (I := I) (M := M) g 2 mcdT ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmT P hPsymm hPtie hδ_le hδ0 hδP R a hR ha0 hP2 hP3i
    rw [hmT]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmbU : covariantJetNormSq (I := I) (M := M) g 2 mcdU ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmU Q hQsymm hQtie hδ_le hδ0 hδQ R a hR ha0 hQ2 hQ3i
    rw [hmU]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmpd : covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU) ≤
      M5 R * (pl2 * u) := by
    have h := hmcdp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R a D3 D3 hR ha0 hD3 hD3 hQ2 hP3i hPQ2 hPQ3
    rw [hmT, hmU]
    refine h.trans ?_
    refine (three_term_sq_le_weighted_product (b0 := B0m R) (b1 := B1m R) (a := a)
      (p := pl2) (u := u) (d := D3) hpl21 hplA2 hu0 hD3le).trans (le_of_eq ?_)
    simp only [M5]
  have hcdT2 : covariantJetNormSq (I := I) (M := M) g 2 cdT ≤ Cs R * pl2 := by
    rw [hcdT, ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmT]
    refine (hwxib gmT P hPsymm hPtie hδ_le hδ0 hδP hδZ R a hR ha0
      hP2 hP3i).trans ?_
    have he : (Bs R * a) ^ 2 = (Bs R) ^ 2 * a ^ 2 := by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hplA2 (sq_nonneg (Bs R))).trans
      (le_of_eq ?_)
    simp only [Cs]
  have hcdd2 : covariantJetNormSq (I := I) (M := M) g 2 (cdT - cdU) ≤
      M5w R * (pl2 * u) := by
    rw [hcdT, hcdU, ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmT,
      ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmU]
    refine (hwxip gmT gmU g P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R a D3 D3 hR ha0 hD3 hD3
      hQ2 hP3i hPQ2 hPQ3).trans ?_
    refine (three_term_sq_le_weighted_product (b0 := W0 R) (b1 := W1 R) (a := a)
      (p := pl2) (u := u) (d := D3) hpl21 hplA2 hu0 hD3le).trans (le_of_eq ?_)
    simp only [M5w]
  have hTr1T2 : covariantJetNormSq (I := I) (M := M) g 2 Tr1T ≤ Bt1 ^ 2 := by
    rw [hTr1T, covariantJetNormSq_reindexedPureTrace]
    exact htb1'.1
  have hTr1U2 : covariantJetNormSq (I := I) (M := M) g 2 Tr1U ≤ Bt1 ^ 2 := by
    rw [hTr1U, covariantJetNormSq_reindexedPureTrace]
    exact htb1'.2
  have hTr1d2 : covariantJetNormSq (I := I) (M := M) g 2 (Tr1T - Tr1U) ≤
      Ct1 ^ 2 * u := by
    rw [hTr1T, hTr1U, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp1'
  have hWTform : WT = ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Tr1T cdT := by
    rw [hWTdef, hTr1T, hcdT, deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp]
  have hWUform : WU = ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Tr1U cdU := by
    rw [hWUdef, hTr1U, hcdU, deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp]
  have hWT2 : covariantJetNormSq (I := I) (M := M) g 2 WT ≤ Wb R * pl2 := by
    rw [hWTform]
    refine (happW Tr1T cdT).trans ?_
    calc
      Cw * covariantJetNormSq (I := I) (M := M) g 2 Tr1T *
          covariantJetNormSq (I := I) (M := M) g 2 cdT ≤
          Cw * Bt1 ^ 2 * (Cs R * pl2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTr1T2 hCw) hcdT2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g cdT)
          (mul_nonneg hCw (sq_nonneg _))
      _ = Wb R * pl2 := by
        simp only [Wb]
        ring
  have hWd2 : covariantJetNormSq (I := I) (M := M) g 2 (WT - WU) ≤ Wm R * (pl2 * u) := by
    rw [hWTform, hWUform]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Cw * (Ct1 ^ 2 * u) * (Cs R * pl2) +
            Cw * Bt1 ^ 2 * (M5w R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 0 3 1
          Cw (Ct1 ^ 2 * u) (Cs R * pl2) (Bt1 ^ 2)
          (M5w R * (pl2 * u)) hCw _ _ _ _ happW
          hTr1d2 hcdT2 hTr1U2 hcdd2
      _ = Wm R * (pl2 * u) := by
        simp only [Wm]
        ring
  have hIpT2 : covariantJetNormSq (I := I) (M := M) g 2 IpT ≤ Ib R * pl2 := by
    rw [hIpT, ipLowCc_eq_ccOperatorFieldComp]
    refine (happIp (ipLowCoeff (I := I) (M := M) g) _).trans ?_
    have hslot : covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (slotExtend (I := I) (M := M) g 0 1 WT)) ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 WT) :=
      le_trans (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 1 _) hfr)
    calc
      Cipp * covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtend (I := I) (M := M) g 1 2
              (slotExtend (I := I) (M := M) g 0 1 WT)) ≤
          Cipp * Jp * (fr * (fr * (Wb R * pl2))) := by
        refine mul_le_mul (le_of_eq (by rw [hJpdef]))
          (le_trans hslot
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hWT2 hfr) hfr))
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCipp hJp)
      _ = Ib R * pl2 := by
        simp only [Ib]
        ring
  have hIpd2 : covariantJetNormSq (I := I) (M := M) g 2 (IpT - IpU) ≤
      Im R * (pl2 * u) := by
    rw [hIpT, hIpU, ← ipLowCc_sub, ipLowCc_eq_ccOperatorFieldComp]
    refine (happIp (ipLowCoeff (I := I) (M := M) g) _).trans ?_
    have hslot : covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (slotExtend (I := I) (M := M) g 0 1 (WT - WU))) ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 (WT - WU)) :=
      le_trans (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 1 _) hfr)
    calc
      Cipp * covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtend (I := I) (M := M) g 1 2
              (slotExtend (I := I) (M := M) g 0 1 (WT - WU))) ≤
          Cipp * Jp * (fr * (fr * (Wm R * (pl2 * u)))) := by
        refine mul_le_mul (le_of_eq (by rw [hJpdef]))
          (le_trans hslot
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hWd2 hfr) hfr))
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCipp hJp)
      _ = Im R * (pl2 * u) := by
        simp only [Im]
        ring
  have hVmT2 : covariantJetNormSq (I := I) (M := M) g 2 VmT ≤ Vb R * pl2 := by
    rw [hVmT]
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gmT).trans ?_
    calc
      fr * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g) ≤
          fr * ((Bm R) ^ 2 * pl2) := by
        have h := hmbT
        rw [hmT] at h
        exact mul_le_mul_of_nonneg_left h hfr
      _ = Vb R * pl2 := by
        simp only [Vb]
        ring
  have hVmU2 : covariantJetNormSq (I := I) (M := M) g 2 VmU ≤ Vb R * pl2 := by
    rw [hVmU]
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gmU).trans ?_
    calc
      fr * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g) ≤
          fr * ((Bm R) ^ 2 * pl2) := by
        have h := hmbU
        rw [hmU] at h
        exact mul_le_mul_of_nonneg_left h hfr
      _ = Vb R * pl2 := by
        simp only [Vb]
        ring
  have hVmd2 : covariantJetNormSq (I := I) (M := M) g 2 (VmT - VmU) ≤
      Vd R * (pl2 * u) := by
    rw [hVmT, hVmU]
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le (I := I) (M := M) g gmT gmU).trans ?_
    calc
      fr * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g) ≤
          fr * (M5 R * (pl2 * u)) := by
        have h := hmpd
        rw [hmT, hmU] at h
        exact mul_le_mul_of_nonneg_left h hfr
      _ = Vd R * (pl2 * u) := by
        simp only [Vd]
        ring
  have hInT2 : covariantJetNormSq (I := I) (M := M) g 2 InT ≤ Sin R * (pl2 * pl2) := by
    rw [hInT]
    refine (happIn VmT IpT).trans ?_
    calc
      Cin * covariantJetNormSq (I := I) (M := M) g 2 VmT *
          covariantJetNormSq (I := I) (M := M) g 2 IpT ≤
          Cin * (Vb R * pl2) * (Ib R * pl2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hVmT2 hCin) hIpT2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g IpT)
          (mul_nonneg hCin (mul_nonneg (hVb R hR) hpl20))
      _ = Sin R * (pl2 * pl2) := by
        simp only [Sin]
        ring
  have hInd2 : covariantJetNormSq (I := I) (M := M) g 2 (InT - InU) ≤
      2 * (Kv R * ((pl2 * pl2) * u) + Ki R * ((pl2 * pl2) * u)) := by
    rw [hInT, hInU]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Cin * (Vd R * (pl2 * u)) * (Ib R * pl2) +
            Cin * (Vb R * pl2) * (Im R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 1 4
          Cin (Vd R * (pl2 * u)) (Ib R * pl2) (Vb R * pl2)
          (Im R * (pl2 * u)) hCin _ _ _ _ happIn
          hVmd2 hIpT2 hVmU2 hIpd2
      _ = 2 * (Kv R * ((pl2 * pl2) * u) +
          Ki R * ((pl2 * pl2) * u)) := by
        simp only [Kv, Ki]
        ring
  have hLvd2 : covariantJetNormSq (I := I) (M := M) g 2 (LvT - LvU) ≤ Ct2 ^ 2 * u := by
    rw [hLvT, hLvU, reindexedCometricDoubleTrace_eq_pureTrace, reindexedCometricDoubleTrace_eq_pureTrace]
    exact htp2'
  have hLvU2 : covariantJetNormSq (I := I) (M := M) g 2 LvU ≤ Bt2 ^ 2 := by
    rw [hLvU, reindexedCometricDoubleTrace_eq_pureTrace]
    exact htb2'.2
  have hFormT : lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvT InT := by
    rw [hLvT, hInT, hVmT, hIpT, hWTdef, lieCorrectionZeroVectorBundle_eq_expansion, lieCorrectionZeroVectorBundleExpansion]
  have hFormU : lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvU InU := by
    rw [hLvU, hInU, hVmU, hIpU, hWUdef, lieCorrectionZeroVectorBundle_eq_expansion, lieCorrectionZeroVectorBundleExpansion]
  have hwhole : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT - lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU) ≤
      Bh R * ((pl2 * pl2) * u) := by
    rw [hFormT, hFormU, ← smul_sub, covariantJetNormSq_smul]
    have h4 : ((2 : ℝ)) ^ 2 = 4 := by norm_num
    rw [h4]
    calc
      (4 : ℝ) * covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          4 * (2 * (Cout * (Ct2 ^ 2 * u) * (Sin R * (pl2 * pl2)) +
            Cout * Bt2 ^ 2 * (2 * (Kv R * ((pl2 * pl2) * u) +
              Ki R * ((pl2 * pl2) * u))))) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 4 2
            Cout (Ct2 ^ 2 * u) (Sin R * (pl2 * pl2)) (Bt2 ^ 2)
            (2 * (Kv R * ((pl2 * pl2) * u) + Ki R * ((pl2 * pl2) * u)))
            hCout _ _ _ _ happOut hLvd2 hInT2 hLvU2 hInd2)
          (by norm_num)
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh, K1, K2]
        ring
  refine hwhole.trans ?_
  rw [hpl2, hu, hadef]
  simp only [B]
  exact pair_sum_sq_le (hBhnn R hR) hD3 hN

private theorem exists_lieCorrectionZeroMixedConnectionHalfRF_thirdOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (σlast : Equiv.Perm (Fin 4)),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g σlast -
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g σlast) ≤
        (B R * (1 + A) ^ 2 * (D3 + N)) ^ 2 := by
  obtain ⟨Ca1, hCa1, happ1⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  obtain ⟨Ca2, hCa2, happ2⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Ca3, hCa3, happ3⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Ca4, hCa4, happ4⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 5 3
  obtain ⟨ρt2, Ct2, hρt2, hCt2, htp2⟩ :=
    RicciDeTurckLowOrder.trace2_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρt3, Ct3, hρt3, hCt3, htp3⟩ :=
    RicciDeTurckLowOrder.trace3_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρt4, Ct4, hρt4, hCt4, htp4⟩ :=
    RicciDeTurckLowOrder.trace4_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨ρb2, Bt2, hρb2, hBt2, htb2⟩ :=
    RicciDeTurckLowOrder.trace_two_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρb3, Bt3, hρb3, hBt3, htb3⟩ :=
    RicciDeTurckLowOrder.trace_three_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρb4, Bt4, hρb4, hBt4, htb4⟩ :=
    RicciDeTurckLowOrder.trace_four_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hfr2 : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg _
  have hfr3 : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr 3
  set ρ : ℝ := min (min ρt2 (min ρt3 ρt4)) (min ρb2 (min ρb3 ρb4))
    with hρdef
  have hρ0 : 0 < ρ :=
    lt_min (lt_min hρt2 (lt_min hρt3 hρt4))
      (lt_min hρb2 (lt_min hρb3 hρb4))
  let S5b : ℝ → ℝ := fun R => fr ^ 2 * (Bm R) ^ 2
  let E3b : ℝ → ℝ := fun R => fr ^ 3 * (Bm R) ^ 2
  let S4b : ℝ → ℝ := fun R => Ca4 * Bt3 ^ 2 * S5b R
  let S3b : ℝ → ℝ := fun R => Ca3 * E3b R * S4b R
  let S2b : ℝ → ℝ := fun R => Ca2 * Bt4 ^ 2 * S3b R
  let M5 : ℝ → ℝ := fun R => 2 * (B0m R + B1m R) ^ 2 + 2 * (B1m R) ^ 2
  let D5c : ℝ → ℝ := fun R => fr ^ 2 * M5 R
  let E3d : ℝ → ℝ := fun R => fr ^ 3 * M5 R
  let K4 : ℝ → ℝ := fun R => Ca4 * Ct3 ^ 2 * S5b R
  let K5 : ℝ → ℝ := fun R => Ca4 * Bt3 ^ 2 * D5c R
  let K3 : ℝ → ℝ := fun R => Ca3 * E3d R * S4b R
  let K34 : ℝ → ℝ := fun R => Ca3 * E3b R * (2 * (K4 R + K5 R))
  let K2 : ℝ → ℝ := fun R => Ca2 * Ct4 ^ 2 * S3b R
  let K23 : ℝ → ℝ := fun R => Ca2 * Bt4 ^ 2 * (2 * (K3 R + K34 R))
  let K1 : ℝ → ℝ := fun R => Ca1 * Ct2 ^ 2 * S2b R
  let K12 : ℝ → ℝ := fun R => Ca1 * Bt2 ^ 2 * (2 * (K2 R + K23 R))
  let Bh : ℝ → ℝ := fun R => 2 * (K1 R + K12 R)
  let B : ℝ → ℝ := fun R => Real.sqrt (2 * Bh R)
  have hS5b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S5b R := fun R hR =>
    mul_nonneg hfr2 (sq_nonneg _)
  have hE3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ E3b R := fun R hR =>
    mul_nonneg hfr3 (sq_nonneg _)
  have hS4b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S4b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hS3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S3b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3b R hR)) (hS4b R hR)
  have hS2b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S2b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hM5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5 R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (B0m R + B1m R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (B1m R) ^ 2 := by positivity
    simp only [M5]
    exact add_nonneg h1 h2
  have hD5c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D5c R := fun R hR =>
    mul_nonneg hfr2 (hM5 R hR)
  have hE3d : ∀ R : ℝ, 0 ≤ R → 0 ≤ E3d R := fun R hR =>
    mul_nonneg hfr3 (hM5 R hR)
  have hK4 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K4 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hK5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K5 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hD5c R hR)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3d R hR)) (hS4b R hR)
  have hK34 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K34 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3b R hR))
      (mul_nonneg (by norm_num) (add_nonneg (hK4 R hR) (hK5 R hR)))
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hK23 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K23 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK3 R hR) (hK34 R hR)))
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _)) (hS2b R hR)
  have hK12 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K12 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK2 R hR) (hK23 R hR)))
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := fun R hR => by
    simp only [Bh]
    exact mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK12 R hR))
  refine ⟨ρ, B, hρ0,
    fun R hR => by
      simp only [B]
      exact Real.sqrt_nonneg _, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn s hs σlast
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [hcQ, ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
    rw [hcP, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
  have hQ3 : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 := by
    rw [hcQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g U) hs2).trans hU3
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (2 : ℕ) ≤ 3) (P - Q)).trans hPQ3
  have hball : ∀ ρ' : ℝ, ρ ≤ ρ' →
      (‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ' ∧
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ') := by
    intro ρ' hρ'
    constructor
    · rw [hcP, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using (hTn.trans hρ'))
    · rw [hcQ, ccTensorToHs_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
        (by simpa using (hUn.trans hρ'))
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  set a : ℝ := A with hadef
  have ha0 : 0 ≤ a := by rw [hadef]; exact hA
  have hP3i : covariantJetNormSq (I := I) (M := M) g 3 P ≤ a ^ 2 := by
    rw [hadef]
    exact hP3
  have hQ3i : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ a ^ 2 := by
    rw [hadef]
    exact hQ3
  set pl2 : ℝ := (1 + a) ^ 2 with hpl2
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right ha0) 2
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : a ^ 2 ≤ pl2 := by
    rw [hpl2]
    exact pow_le_pow_left₀ ha0 (le_add_of_nonneg_left (by norm_num)) 2
  set u : ℝ := D3 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hD3le : D3 ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_right (sq_nonneg N)
  have hD3u : D3 ^ 2 ≤ pl2 * u := by
    calc D3 ^ 2 ≤ u := hD3le
      _ = 1 * u := (one_mul u).symm
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_right hpl21 hu0
  have hNu : N ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_left (sq_nonneg D3)
  set mcdT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g with hmT
  set mcdU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g with hmU
  have hmbT : covariantJetNormSq (I := I) (M := M) g 2 mcdT ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmT P hPsymm hPtie hδ_le hδ0 hδP R a hR ha0 hP2 hP3i
    rw [hmT]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmbU : covariantJetNormSq (I := I) (M := M) g 2 mcdU ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmU Q hQsymm hQtie hδ_le hδ0 hδQ R a hR ha0 hQ2 hQ3i
    rw [hmU]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmpd : covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU) ≤
      M5 R * (pl2 * u) := by
    have h := hmcdp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R a D3 D3 hR ha0 hD3 hD3 hQ2 hP3i hPQ2 hPQ3
    rw [hmT, hmU]
    refine h.trans ?_
    have hstep : (B0m R * D3 + B1m R * D3 + B1m R * a * D3) ^ 2 ≤
        2 * (B0m R + B1m R) ^ 2 * D3 ^ 2 +
          2 * (B1m R) ^ 2 * (a ^ 2 * D3 ^ 2) := by
      have hre : B0m R * D3 + B1m R * D3 + B1m R * a * D3 =
          (B0m R + B1m R) * D3 + B1m R * a * D3 := by ring
      rw [hre]
      have hsq : ((B0m R + B1m R) * D3 + B1m R * a * D3) ^ 2 ≤
          2 * (((B0m R + B1m R) * D3) ^ 2 + (B1m R * a * D3) ^ 2) :=
        add_sq_le
      rw [mul_add] at hsq
      refine hsq.trans (le_of_eq ?_)
      ring
    refine hstep.trans ?_
    have hA2D : a ^ 2 * D3 ^ 2 ≤ pl2 * u := by
      have h1 : a ^ 2 * D3 ^ 2 ≤ pl2 * D3 ^ 2 :=
        mul_le_mul_of_nonneg_right hplA2 (sq_nonneg _)
      have h2 : pl2 * D3 ^ 2 ≤ pl2 * u :=
        mul_le_mul_of_nonneg_left hD3le hpl20
      exact h1.trans h2
    have e1 : 2 * (B0m R + B1m R) ^ 2 * D3 ^ 2 ≤
        2 * (B0m R + B1m R) ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hD3u (by positivity)
    have e2 : 2 * (B1m R) ^ 2 * (a ^ 2 * D3 ^ 2) ≤
        2 * (B1m R) ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hA2D (by positivity)
    have hM5eq : M5 R * (pl2 * u) =
        2 * (B0m R + B1m R) ^ 2 * (pl2 * u) +
          2 * (B1m R) ^ 2 * (pl2 * u) := by
      simp only [M5]
      ring
    rw [hM5eq]
    exact add_le_add e1 e2
  have hρc : ρ ≤ ρt2 ∧ ρ ≤ ρt3 ∧ ρ ≤ ρt4 ∧ ρ ≤ ρb2 ∧ ρ ≤ ρb3 ∧
      ρ ≤ ρb4 := by
    rw [hρdef]
    exact ⟨
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have htrp : ∀ (p : ℕ) (Cp : ℝ) (ρp' : ℝ),
      (∀ (T' U' : SmoothCcTensor g 0 2)
        (gT' gU' : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T' y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g U' y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ ρp' →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U'‖ ≤ ρp' →
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT' p -
              pureTrace (I := I) (M := M) g gU' p) ≤
          (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T' - U')‖) ^ 2) →
      0 ≤ Cp → ρ ≤ ρp' →
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmT p -
            pureTrace (I := I) (M := M) g gmU p) ≤
        Cp ^ 2 * u := by
    intro p Cp ρp' hpair hCp hρp'
    obtain ⟨hPn, hQn⟩ := hball ρp' hρp'
    have h := hpair P Q gmT gmU hPtie hQtie hPn hQn
    refine h.trans ?_
    have h1 : Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖ ≤ Cp * N :=
      mul_le_mul_of_nonneg_left hPQn hCp
    have h2 : (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖) ^ 2 ≤ (Cp * N) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _)) h1 2
    refine h2.trans ?_
    have he : (Cp * N) ^ 2 = Cp ^ 2 * N ^ 2 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hNu (sq_nonneg Cp)
  have htrb : ∀ (p : ℕ) (Bp : ℝ) (ρp' : ℝ),
      (∀ (T' : SmoothCcTensor g 0 2)
        (gT' : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT'.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T' y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ ρp' →
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT' p) ≤ Bp ^ 2) →
      ρ ≤ ρp' →
      (covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmT p) ≤ Bp ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gmU p) ≤ Bp ^ 2) := by
    intro p Bp ρp' hbdd hρp'
    obtain ⟨hPn, hQn⟩ := hball ρp' hρp'
    exact ⟨hbdd P gmT hPtie hPn, hbdd Q gmU hQtie hQn⟩
  have htp2' := htrp 2 Ct2 ρt2 htp2 hCt2 hρc.1
  have htp3' := htrp 3 Ct3 ρt3 htp3 hCt3 hρc.2.1
  have htp4' := htrp 4 Ct4 ρt4 htp4 hCt4 hρc.2.2.1
  have htb2' := htrb 2 Bt2 ρb2 htb2 hρc.2.2.2.1
  have htb3' := htrb 3 Bt3 ρb3 htb3 hρc.2.2.2.2.1
  have htb4' := htrb 4 Bt4 ρb4 htb4 hρc.2.2.2.2.2
  set S5T : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdT with hS5Tdef
  set S5U : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdU with hS5Udef
  set S4T : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace (I := I) (M := M) g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5T
    with hS4Tdef
  set S4U : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace (I := I) (M := M) g gmU 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5U
    with hS4Udef
  set E3T : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdT with hE3Tdef
  set E3U : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdU with hE3Udef
  set S3T : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T with hS3Tdef
  set S3U : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U with hS3Udef
  set S2T : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace (I := I) (M := M) g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3T
    with hS2Tdef
  set S2U : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace (I := I) (M := M) g gmU 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3U
    with hS2Udef
  have hHalfT : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace (I := I) (M := M) g gmT 2 σlast) S2T := rfl
  have hHalfU : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace (I := I) (M := M) g gmU 2 σlast) S2U := rfl
  have hS5T2 : covariantJetNormSq (I := I) (M := M) g 2 S5T ≤ S5b R * pl2 := by
    rw [hS5Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * ((Bm R) ^ 2 * pl2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmbT hfr) hfr
      _ = S5b R * pl2 := by
        simp only [S5b]
        ring
  have hE3T2 : covariantJetNormSq (I := I) (M := M) g 2 E3T ≤ E3b R * pl2 := by
    rw [hE3Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdT))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbT hfr) hfr) hfr
      _ = E3b R * pl2 := by
        simp only [E3b]
        ring
  have hE3U2 : covariantJetNormSq (I := I) (M := M) g 2 E3U ≤ E3b R * pl2 := by
    rw [hE3Udef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbU hfr) hfr) hfr
      _ = E3b R * pl2 := by
        simp only [E3b]
        ring
  have hpl2u : 0 ≤ pl2 * u := mul_nonneg hpl20 hu0
  have hS4T2 : covariantJetNormSq (I := I) (M := M) g 2 S4T ≤ S4b R * pl2 := by
    rw [hS4Tdef]
    refine (happ4 _ S5T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 3 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.1
    calc
      Ca4 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace (I := I) (M := M) g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) *
        covariantJetNormSq (I := I) (M := M) g 2 S5T ≤
        Ca4 * Bt3 ^ 2 * (S5b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa4) hS5T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa4 (sq_nonneg _))
      _ = S4b R * pl2 := by
        simp only [S4b]
        ring
  have hS3T2 : covariantJetNormSq (I := I) (M := M) g 2 S3T ≤
      S3b R * (pl2 * pl2) := by
    rw [hS3Tdef]
    refine (happ3 E3T S4T).trans ?_
    calc
      Ca3 * covariantJetNormSq (I := I) (M := M) g 2 E3T *
        covariantJetNormSq (I := I) (M := M) g 2 S4T ≤
        Ca3 * (E3b R * pl2) * (S4b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hE3T2 hCa3) hS4T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa3 (mul_nonneg (hE3b R hR) hpl20))
      _ = S3b R * (pl2 * pl2) := by
        simp only [S3b]
        ring
  have hS2T2 : covariantJetNormSq (I := I) (M := M) g 2 S2T ≤
      S2b R * (pl2 * pl2) := by
    rw [hS2Tdef]
    refine (happ2 _ S3T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 4 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.1
    calc
      Ca2 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace (I := I) (M := M) g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) *
        covariantJetNormSq (I := I) (M := M) g 2 S3T ≤
        Ca2 * Bt4 ^ 2 * (S3b R * (pl2 * pl2)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa2) hS3T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa2 (sq_nonneg _))
      _ = S2b R * (pl2 * pl2) := by
        simp only [S2b]
        ring
  have hdel5 : S5T - S5U =
      slotExtend (I := I) (M := M) g 1 4
        (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) := by
    rw [hS5Tdef, hS5Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdU =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdU) from rfl,
      slotExtend_sub, slotExtend_sub]
  have hd5 : covariantJetNormSq (I := I) (M := M) g 2 (S5T - S5U) ≤
      D5c R * (pl2 * u) := by
    rw [hdel5]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * (M5 R * (pl2 * u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmpd hfr) hfr
      _ = D5c R * (pl2 * u) := by
        simp only [D5c]
        ring
  have htrd3 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace (I := I) (M := M) g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour -
        reindexedPureTrace (I := I) (M := M) g gmU 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) ≤
      Ct3 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp3'
  have hd4 : covariantJetNormSq (I := I) (M := M) g 2 (S4T - S4U) ≤
      2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
    rw [hS4Tdef, hS4Udef]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 3 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca4 * (Ct3 ^ 2 * u) * (S5b R * pl2) +
            Ca4 * Bt3 ^ 2 * (D5c R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 5 3
          Ca4 (Ct3 ^ 2 * u) (S5b R * pl2) (Bt3 ^ 2)
          (D5c R * (pl2 * u)) hCa4 _ _ _ _ happ4 htrd3 hS5T2 htr hd5
      _ = 2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
        simp only [K4, K5]
        ring
  have hdelE3 : E3T - E3U =
      slotExtend (I := I) (M := M) g 2 5
        (slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) := by
    rw [hE3Tdef, hE3Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) from rfl,
      slotExtend_sub, slotExtend_sub, slotExtend_sub]
  have hdE32 : covariantJetNormSq (I := I) (M := M) g 2 (E3T - E3U) ≤
      E3d R * (pl2 * u) := by
    rw [hdelE3]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr *
          covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * (M5 R * (pl2 * u)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmpd hfr) hfr) hfr
      _ = E3d R * (pl2 * u) := by
        simp only [E3d]
        ring
  have hd3 : covariantJetNormSq (I := I) (M := M) g 2 (S3T - S3U) ≤
      2 * (K3 R * ((pl2 * pl2) * u) + K34 R * ((pl2 * pl2) * u)) := by
    rw [hS3Tdef, hS3Udef]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca3 * (E3d R * (pl2 * u)) * (S4b R * pl2) +
            Ca3 * (E3b R * pl2) *
              (2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 3 6
          Ca3 (E3d R * (pl2 * u)) (S4b R * pl2) (E3b R * pl2)
          (2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)))
          hCa3 _ _ _ _ happ3 hdE32 hS4T2 hE3U2 hd4
      _ = 2 * (K3 R * ((pl2 * pl2) * u) +
          K34 R * ((pl2 * pl2) * u)) := by
        simp only [K3, K34]
        ring
  have htrd4 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace (I := I) (M := M) g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne -
        reindexedPureTrace (I := I) (M := M) g gmU 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) ≤
      Ct4 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp4'
  have hd2 : covariantJetNormSq (I := I) (M := M) g 2 (S2T - S2U) ≤
      2 * (K2 R * ((pl2 * pl2) * u) + K23 R * ((pl2 * pl2) * u)) := by
    rw [hS2Tdef, hS2Udef]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 4 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca2 * (Ct4 ^ 2 * u) * (S3b R * (pl2 * pl2)) +
            Ca2 * Bt4 ^ 2 * (2 * (K3 R * ((pl2 * pl2) * u) +
              K34 R * ((pl2 * pl2) * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 6 4
          Ca2 (Ct4 ^ 2 * u) (S3b R * (pl2 * pl2)) (Bt4 ^ 2)
          (2 * (K3 R * ((pl2 * pl2) * u) + K34 R * ((pl2 * pl2) * u)))
          hCa2 _ _ _ _ happ2 htrd4 hS3T2 htr hd3
      _ = 2 * (K2 R * ((pl2 * pl2) * u) +
          K23 R * ((pl2 * pl2) * u)) := by
        simp only [K2, K23]
        ring
  have htrd2 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace (I := I) (M := M) g gmT 2 σlast -
        reindexedPureTrace (I := I) (M := M) g gmU 2 σlast) ≤
      Ct2 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp2'
  have hhalf : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast) ≤
      Bh R * ((pl2 * pl2) * u) := by
    rw [hHalfT, hHalfU]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 2 2
      σlast).le.trans htb2'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca1 * (Ct2 ^ 2 * u) * (S2b R * (pl2 * pl2)) +
            Ca1 * Bt2 ^ 2 * (2 * (K2 R * ((pl2 * pl2) * u) +
              K23 R * ((pl2 * pl2) * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le (I := I) (M := M) g 2 2 4 2
          Ca1 (Ct2 ^ 2 * u) (S2b R * (pl2 * pl2)) (Bt2 ^ 2)
          (2 * (K2 R * ((pl2 * pl2) * u) + K23 R * ((pl2 * pl2) * u)))
          hCa1 _ _ _ _ happ1 htrd2 hS2T2 htr hd2
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh, K1, K12]
        ring
  refine hhalf.trans ?_
  rw [hpl2, hu, hadef]
  simp only [B]
  exact pair_sum_sq_le (hBhnn R hR) hD3 hN

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroMixedConnection_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnection (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
            lieCorrectionZeroMixedConnection (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g) ≤
        (B R * (1 + A) ^ 2 * (D3 + N)) ^ 2 := by
  obtain ⟨ρ, Bp, hρ, hBp, hhalf⟩ :=
    exists_lieCorrectionZeroMixedConnectionHalfRF_thirdOrder_tame_difference_bound (I := I) (M := M) hDim g
  refine ⟨ρ, fun R => 4 * Bp R, hρ,
    fun R hR => by
      have := hBp R hR
      linarith, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn s hs
  have hh1 := hhalf T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn hs DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have hh2 := hhalf T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn hs
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g
      (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g]
  have hform :
      lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
        lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g
          (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g =
      (2 : ℝ) •
        ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
              DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
          lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
              DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
          lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) := by
    simp only [lieCorrectionZeroMixedConnectionExpansion]
    module
  rw [hform, covariantJetNormSq_smul]
  have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 2
    (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
          DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
          DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
    (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g
          (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g
        (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g
          (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
  calc
    (2 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 (_ + _) ≤
      (2 : ℝ) ^ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 _ +
        covariantJetNormSq (I := I) (M := M) g 2 _)) :=
      mul_le_mul_of_nonneg_left hadd (by positivity)
    _ ≤ (2 : ℝ) ^ 2 * (2 *
        ((Bp R * (1 + A) ^ 2 * (D3 + N)) ^ 2 +
          (Bp R * (1 + A) ^ 2 * (D3 + N)) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hh1 hh2) (by norm_num)) (by norm_num)
    _ = (4 * Bp R * (1 + A) ^ 2 * (D3 + N)) ^ 2 := by
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/LowerOrderTerms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/RemainderDifferenceBounds.lean ======
section


noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis (sq_add_sq_le_sq_add_of_nonneg)
open DifferentialGeometry.Analysis.Spectral (ccTensorToHs deTurckLieTopOrderPairingFamily lieCorrectionZeroMixedConnection lieCorrectionZeroInsertion lieCorrectionZeroRiemann
  lieCorrectionZeroVectorBundle lieCorrectionZeroField tail_base_split)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq
  covariantJetNormSq_add_le covariantJetNormSq_smul)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem deTurckSmoothRemainder_self_low_order_decomposition
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      ((((-2 : ℝ) •
            RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient
              (I := I) (M := M) g gm (s • T) +
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              lieDecompositionQ lieDecompositionEps s)) +
        lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
        lieCorrectionZeroRiemann (I := I) (M := M) g gm := by
  rw [RicciDeTurckLowOrder.selfLow_good
    (I := I) (M := M) g g T hT hδ_lt hδ hδZ hs]
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Q := deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
    lieDecompositionQ lieDecompositionEps s
  have hlie :
      deTurckLieCoeffField (I := I) (M := M) g gm g +
            lieCorrectionZeroField (I := I) (M := M) g gm g - Q =
        (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g - Q) +
          (deTurckLieEndoTermField (I := I) (M := M) g gm g -
            deTurckLieEndoTermField (I := I) (M := M) g gm g) +
          ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g -
                lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
              lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm) := by
    rw [deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm]
    rw [← tail_base_split (I := I) (M := M) g gm g]
    abel
  calc
    _ = (-2 : ℝ) •
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient
            (I := I) (M := M) g gm (s • T) +
        (deTurckLieCoeffField (I := I) (M := M) g gm g +
          lieCorrectionZeroField (I := I) (M := M) g gm g - Q) := by
      simp only [gm, Q]
      abel
    _ = (-2 : ℝ) •
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient
            (I := I) (M := M) g gm (s • T) +
        ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g - Q) +
          (deTurckLieEndoTermField (I := I) (M := M) g gm g -
            deTurckLieEndoTermField (I := I) (M := M) g gm g) +
          ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g -
                lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
              lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm)) := by
      rw [hlie]
    _ = _ := by
      simp only [sub_self, zero_add, add_zero]
      abel

omit [SigmaCompactSpace M] in
private theorem deTurckSmoothRemainder_self_low_order_sub_decomposition
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδT hδZ s -
      RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g U hδU hδZ s =
      (((((-2 : ℝ) •
            (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
              RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) +
          ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
              lieDecompositionQ lieDecompositionEps s) -
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
              lieDecompositionQ lieDecompositionEps s))) +
        (lieCorrectionZeroVectorBundle (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
          lieCorrectionZeroVectorBundle (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s))) +
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g)) +
        (lieCorrectionZeroRiemann (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
          lieCorrectionZeroRiemann (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s))) := by
  rw [deTurckSmoothRemainder_self_low_order_decomposition (I := I) (M := M) g T hT hδ_lt hδT hδZ hs,
    deTurckSmoothRemainder_self_low_order_decomposition (I := I) (M := M) g U hU hδ_lt hδU hδZ hs]
  dsimp only
  module

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem covariantJetNormSq_weighted_five_term_sum_le
    (g : SmoothRiemannianMetric I M)
    (Y1 Y2 Y3 Y4 Y5 : SmoothCcTensor g 2 2)
    (Z1 Z2 Z3 Z4 Z5 : ℝ)
    (hZ1 : 0 ≤ Z1) (hZ2 : 0 ≤ Z2) (hZ3 : 0 ≤ Z3) (hZ4 : 0 ≤ Z4) (hZ5 : 0 ≤ Z5)
    (hY1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Z1 ^ 2)
    (hY2 : covariantJetNormSq (I := I) (M := M) g 2 Y2 ≤ Z2 ^ 2)
    (hY3 : covariantJetNormSq (I := I) (M := M) g 2 Y3 ≤ Z3 ^ 2)
    (hY4 : covariantJetNormSq (I := I) (M := M) g 2 Y4 ≤ Z4 ^ 2)
    (hY5 : covariantJetNormSq (I := I) (M := M) g 2 Y5 ≤ Z5 ^ 2) :
    covariantJetNormSq (I := I) (M := M) g 2 (((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) + Y5) ≤
      (4 * (2 * Z1 + Z2 + Z3 + Z4 + Z5)) ^ 2 := by
  have hj1 : covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • Y1) ≤ (2 * Z1) ^ 2 := by
    rw [covariantJetNormSq_smul]
    have h4 : ((-2 : ℝ)) ^ 2 = 4 := by norm_num
    have he : (2 * Z1) ^ 2 = 4 * Z1 ^ 2 := by ring
    rw [h4, he]
    exact mul_le_mul_of_nonneg_left hY1 (by norm_num)
  have h12 : covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • Y1 + Y2) ≤
      2 * ((2 * Z1) ^ 2 + Z2 ^ 2) := by
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-2 : ℝ) • Y1) Y2).trans
      (mul_le_mul_of_nonneg_left (add_le_add hj1 hY2) (by norm_num))
  have h123 : covariantJetNormSq (I := I) (M := M) g 2 (((-2 : ℝ) • Y1 + Y2) + Y3) ≤
      2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) := by
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-2 : ℝ) • Y1 + Y2) Y3).trans
      (mul_le_mul_of_nonneg_left (add_le_add h12 hY3) (by norm_num))
  have h1234 : covariantJetNormSq (I := I) (M := M) g 2 ((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) ≤
      2 * (2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) + Z4 ^ 2) := by
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 (((-2 : ℝ) • Y1 + Y2) + Y3) Y4).trans
      (mul_le_mul_of_nonneg_left (add_le_add h123 hY4) (by norm_num))
  have hfin : covariantJetNormSq (I := I) (M := M) g 2 (((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) + Y5) ≤
      2 * (2 * (2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) + Z4 ^ 2) + Z5 ^ 2) := by
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 ((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) Y5).trans
      (mul_le_mul_of_nonneg_left (add_le_add h1234 hY5) (by norm_num))
  have h2g : (0 : ℝ) ≤ 2 * Z1 := mul_nonneg (by norm_num) hZ1
  have hsq : (2 * Z1) ^ 2 + Z2 ^ 2 + Z3 ^ 2 + Z4 ^ 2 + Z5 ^ 2 ≤
      (2 * Z1 + Z2 + Z3 + Z4 + Z5) ^ 2 := by
    have e1 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1) (b := Z2) h2g hZ2
    have e2 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1 + Z2) (b := Z3) (add_nonneg h2g hZ2) hZ3
    have e3 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1 + Z2 + Z3) (b := Z4)
      (add_nonneg (add_nonneg h2g hZ2) hZ3) hZ4
    have e4 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1 + Z2 + Z3 + Z4) (b := Z5)
      (add_nonneg (add_nonneg (add_nonneg h2g hZ2) hZ3) hZ4) hZ5
    linarith only [e1, e2, e3, e4]
  have hexp : 2 * (2 * (2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) + Z4 ^ 2) + Z5 ^ 2) ≤
      16 * ((2 * Z1) ^ 2 + Z2 ^ 2 + Z3 ^ 2 + Z4 ^ 2 + Z5 ^ 2) := by
    linarith only [sq_nonneg Z3, sq_nonneg Z4, sq_nonneg Z5]
  exact hfin.trans (hexp.trans ((mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq (by ring)))

theorem exists_pathIntegrand_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g T hδT hδZ s -
            RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g U hδU hδZ s) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨ρg, G0, G1, hρg, hG0, hG1, hgood⟩ :=
    RicciDeTurckLowOrder.exists_symmetricRicciTerm_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρl, L0, L1, hρl, hL0, hL1, hlie⟩ :=
    exists_deTurckLieCovariantDerivativeRemainder_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρv, V0, V1, hρv, hV0, hV1, hvb⟩ :=
    exists_lieCorrectionZeroVectorBundle_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρa, W0, W1, hρa, hW0, hW1, hamix⟩ :=
    RicciDeTurckLowOrder.exists_lieCorrectionZeroMixedConnection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρr, C0, C1, hρr, hC0, hC1, hriem⟩ :=
    RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  set ρ : ℝ := min (min ρg ρl) (min ρv (min ρa ρr)) with hρdef
  have hρ0 : 0 < ρ :=
    lt_min (lt_min hρg hρl) (lt_min hρv (lt_min hρa hρr))
  let MB0 : ℝ → ℝ := fun R => 8 * G0 R + 4 * (L0 R + V0 R + W0 R + C0 R)
  let MB1 : ℝ → ℝ := fun R => 8 * G1 R + 4 * (L1 R + V1 R + W1 R + C1 R)
  refine ⟨ρ, MB0, MB1, hρ0, ?_, ?_, ?_⟩
  · intro R hR
    have e1 := hG0 R hR
    have e2 := hL0 R hR
    have e3 := hV0 R hR
    have e4 := hW0 R hR
    have e5 := hC0 R hR
    simp only [MB0]
    exact add_nonneg (mul_nonneg (by norm_num) e1)
      (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg e2 e3) e4) e5))
  · intro R hR
    have e1 := hG1 R hR
    have e2 := hL1 R hR
    have e3 := hV1 R hR
    have e4 := hW1 R hR
    have e5 := hC1 R hR
    simp only [MB1]
    exact add_nonneg (mul_nonneg (by norm_num) e1)
      (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg e2 e3) e4) e5))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hρc : ρ ≤ ρg ∧ ρ ≤ ρl ∧ ρ ≤ ρv ∧ ρ ≤ ρa ∧ ρ ≤ ρr := by
    rw [hρdef]
    exact ⟨
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hXg := hgood T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    (hTn.trans hρc.1) (hUn.trans hρc.1) hTUn hs
  have hXl := hlie T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    (hTn.trans hρc.2.1) (hUn.trans hρc.2.1) hTUn hs
  have hXv := hvb T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    (hTn.trans hρc.2.2.1) (hUn.trans hρc.2.2.1) hTUn hs
  have hXa := hamix T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    (hTn.trans hρc.2.2.2.1) (hUn.trans hρc.2.2.2.1) hTUn hs
  have hXr := hriem T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    (hTn.trans hρc.2.2.2.2) (hUn.trans hρc.2.2.2.2) hTUn hs
  rw [deTurckSmoothRemainder_self_low_order_sub_decomposition (I := I) (M := M) g T U hT hU
    hδ_lt hδT hδU hδZ hs]
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set Y1 : SmoothCcTensor g 2 2 :=
    RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT (s • T) -
      RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU (s • U)
    with hY1
  set Y2 : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmT g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
          lieDecompositionQ lieDecompositionEps s) -
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmU g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
          lieDecompositionQ lieDecompositionEps s) with hY2
  set Y3 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT -
      lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU with hY3
  set Y4 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroMixedConnection (I := I) (M := M) g gmT g -
      lieCorrectionZeroMixedConnection (I := I) (M := M) g gmU g with hY4
  set Y5 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroRiemann (I := I) (M := M) g gmT -
      lieCorrectionZeroRiemann (I := I) (M := M) g gmU with hY5
  set Zg : ℝ := G0 R * (1 + A) * (D4 + D3 + D2 + N) +
    G1 R * A4 * (D3 + N) with hZg
  set Zl : ℝ := L0 R * (1 + A) * (D4 + D3 + D2 + N) +
    L1 R * A4 * (D3 + N) with hZl
  set Zv : ℝ := V0 R * (1 + A) * (D4 + D3 + D2 + N) +
    V1 R * A4 * (D3 + N) with hZv
  set Za : ℝ := W0 R * (1 + A) * (D4 + D3 + D2 + N) +
    W1 R * A4 * (D3 + N) with hZa
  set Zr : ℝ := C0 R * (1 + A) * (D4 + D3 + D2 + N) +
    C1 R * A4 * (D3 + N) with hZr
  have hA1 : 0 ≤ (1 : ℝ) + A := add_nonneg zero_le_one hA
  have hbase : 0 ≤ D4 + D3 + D2 + N :=
    add_nonneg (add_nonneg (add_nonneg hD4 hD3) hD2) hN
  have htail : 0 ≤ D3 + N := add_nonneg hD3 hN
  have hZnonneg : ∀ b0 b1 : ℝ, 0 ≤ b0 → 0 ≤ b1 →
      0 ≤ b0 * (1 + A) * (D4 + D3 + D2 + N) + b1 * A4 * (D3 + N) := by
    intro b0 b1 hb0 hb1
    exact add_nonneg (mul_nonneg (mul_nonneg hb0 hA1) hbase)
      (mul_nonneg (mul_nonneg hb1 hA4) htail)
  have hZgn : 0 ≤ Zg := by
    rw [hZg]
    exact hZnonneg (G0 R) (G1 R) (hG0 R hR) (hG1 R hR)
  have hZln : 0 ≤ Zl := by
    rw [hZl]
    exact hZnonneg (L0 R) (L1 R) (hL0 R hR) (hL1 R hR)
  have hZvn : 0 ≤ Zv := by
    rw [hZv]
    exact hZnonneg (V0 R) (V1 R) (hV0 R hR) (hV1 R hR)
  have hZan : 0 ≤ Za := by
    rw [hZa]
    exact hZnonneg (W0 R) (W1 R) (hW0 R hR) (hW1 R hR)
  have hZrn : 0 ≤ Zr := by
    rw [hZr]
    exact hZnonneg (C0 R) (C1 R) (hC0 R hR) (hC1 R hR)
  refine (covariantJetNormSq_weighted_five_term_sum_le (I := I) (M := M) g Y1 Y2 Y3 Y4 Y5 Zg Zl Zv Za Zr
    hZgn hZln hZvn hZan hZrn hXg hXl hXv hXa hXr).trans (le_of_eq ?_)
  simp only [MB0, MB1]
  rw [hZg, hZl, hZv, hZa, hZr]
  apply congrArg (fun x : ℝ => x ^ 2)
  ring

theorem exists_ricciDeTurckLowOrderDifference_covariantJetNormSq_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
            (lt_of_le_of_lt hδ_le
              (by norm_num : (1 : ℝ) / 3 < 1))
            hδT hδU hδZ) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨ρ, B0, B1, hρ, hB0, hB1, hker⟩ :=
    exists_pathIntegrand_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    hTn hUn hTUn
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  let Φ : ℝ → SmoothCcTensor g 2 2 := fun s =>
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδT hδZ s -
      RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g U hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint :=
    covariantJetJoint_sub (I := I) (M := M) g _ _
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g T hδT hδZ)
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g U hδU hδZ)
  set Btot : ℝ := B0 R * (1 + A) * (D4 + D3 + D2 + N) +
    B1 R * A4 * (D3 + N) with hBtot
  have hBn : 0 ≤ Btot := by
    have h0 := hB0 R hR
    have h1 := hB1 R hR
    have e1 : 0 ≤ B0 R * (1 + A) * (D4 + D3 + D2 + N) := by
      have hs1 : 0 ≤ D4 + D3 + D2 + N := by linarith
      have hA1 : 0 ≤ (1 : ℝ) + A := by linarith
      exact mul_nonneg (mul_nonneg h0 hA1) hs1
    have e2 : 0 ≤ B1 R * A4 * (D3 + N) := by
      have hs2 : 0 ≤ D3 + N := by linarith
      exact mul_nonneg (mul_nonneg h1 hA4) hs2
    rw [hBtot]
    linarith
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 2 (Φ s) ≤ Btot ^ 2 := by
    intro s hs
    rw [hBtot]
    exact hker T U hT hU hδ_le hδ0 hδT hδU hδZ
      R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
      hTn hUn hTUn hs
  have hpath := path_jetL2_le (I := I) (M := M)
    g 2 2 2 Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := Btot)
    (by
      intro t ht
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hpoint t ht)
  have hfin : covariantJetNormSq (I := I) (M := M) g 2
      (ricciDeTurckLowOrderDifference (I := I) (M := M) g T U hδ_lt hδT hδU hδZ) ≤
      Btot ^ 2 := by
    simpa only [covariantJetNormSq, ricciDeTurckLowOrderDifference, Φ, S, Nat.reduceAdd] using hpath
  exact hfin

private theorem exists_pathIntegrand_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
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
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g T hδT hδZ s -
            RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g U hδU hδZ s) ≤
        (B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρg, G, hρg, hG, hgood⟩ :=
    RicciDeTurckLowOrder.exists_symmetricRicciTerm_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρl, L, hρl, hL, hlie⟩ :=
    RicciDeTurckLowOrder.exists_deTurckLieCovariantDerivative_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρv, V, hρv, hV, hvb⟩ :=
    RicciDeTurckLowOrder.exists_lieCorrectionZeroVectorBundle_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρa, W, hρa, hW, hamix⟩ :=
    RicciDeTurckLowOrder.exists_lieCorrectionZeroMixedConnection_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨ρr, C, hρr, hC, hriem⟩ :=
    RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min (min ρg ρl) (min ρv (min ρa ρr))
  have hρ0 : 0 < ρ :=
    lt_min (lt_min hρg hρl) (lt_min hρv (lt_min hρa hρr))
  let B : ℝ → ℝ := fun R =>
    4 * (2 * G R + 2 * L R + 2 * V R + 2 * W R + C)
  refine ⟨ρ, B, hρ0, ?_, ?_⟩
  · intro R hR
    have hGn := hG R hR
    have hLn := hL R hR
    have hVn := hV R hR
    have hWn := hW R hR
    simp only [B]
    exact mul_nonneg (by norm_num)
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg (by norm_num) hGn)
              (mul_nonneg (by norm_num) hLn))
            (mul_nonneg (by norm_num) hVn))
          (mul_nonneg (by norm_num) hWn)) hC)
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
    hTU2 hTU3 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hρc : ρ ≤ ρg ∧ ρ ≤ ρl ∧ ρ ≤ ρv ∧ ρ ≤ ρa ∧ ρ ≤ ρr := by
    simp only [ρ]
    exact ⟨
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hXg := hgood T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3
    (hTn.trans hρc.1) (hUn.trans hρc.1) hTUn hs
  have hXl0 := hlie T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    (hTn.trans hρc.2.1) (hUn.trans hρc.2.1) hTUn hs
  have hXv0 := hvb T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    (hTn.trans hρc.2.2.1) (hUn.trans hρc.2.2.1) hTUn hs
  have hXa0 := hamix T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    (hTn.trans hρc.2.2.2.1) (hUn.trans hρc.2.2.2.1) hTUn hs
  have hXr0 := hriem T U hT hU hδ_le hδ0 hδT hδU hδZ
    D2 D3 N hD2 hD3 hN
    (hTn.trans hρc.2.2.2.2) (hUn.trans hρc.2.2.2.2) hTUn hs
  let S : ℝ := D3 + D2 + N
  let F : ℝ := (1 + A ^ 2) * S
  let Zg : ℝ := G R * F
  let Zl : ℝ := 2 * L R * F
  let Zv : ℝ := 2 * V R * F
  let Za : ℝ := 2 * W R * F
  let Zr : ℝ := C * F
  have hS : 0 ≤ S := by
    simp only [S]
    exact add_nonneg (add_nonneg hD3 hD2) hN
  have hF : 0 ≤ F :=
    mul_nonneg (add_nonneg (by norm_num) (sq_nonneg A)) hS
  have hZgn : 0 ≤ Zg := mul_nonneg (hG R hR) hF
  have hZln : 0 ≤ Zl := mul_nonneg (mul_nonneg (by norm_num) (hL R hR)) hF
  have hZvn : 0 ≤ Zv := mul_nonneg (mul_nonneg (by norm_num) (hV R hR)) hF
  have hZan : 0 ≤ Za := mul_nonneg (mul_nonneg (by norm_num) (hW R hR)) hF
  have hZrn : 0 ≤ Zr := mul_nonneg hC hF
  have hfac : (1 + A) ^ 2 ≤ 2 * (1 + A ^ 2) := by
    nlinarith only [sq_nonneg (A - 1)]
  have hpart : D3 + N ≤ S := by
    simp only [S]
    calc
      D3 + N ≤ D3 + (D2 + N) :=
        add_le_add (le_refl D3) (le_add_of_nonneg_left hD2)
      _ = D3 + D2 + N := by ring
  have hfull : S ≤ F := by
    simp only [F]
    calc
      S = 1 * S := (one_mul S).symm
      _ ≤ (1 + A ^ 2) * S :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (sq_nonneg A)) hS
  have hinflate : ∀ K : ℝ, 0 ≤ K →
      K * (1 + A) ^ 2 * (D3 + N) ≤ 2 * K * F := by
    intro K hK
    calc
      K * (1 + A) ^ 2 * (D3 + N) ≤
          K * (2 * (1 + A ^ 2)) * (D3 + N) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac hK) (add_nonneg hD3 hN)
      _ ≤ K * (2 * (1 + A ^ 2)) * S :=
        mul_le_mul_of_nonneg_left hpart
          (mul_nonneg hK (mul_nonneg (by norm_num)
            (add_nonneg (by norm_num) (sq_nonneg A))))
      _ = 2 * K * F := by simp only [F]; ring
  have hXl : covariantJetNormSq (I := I) (M := M) g 2
      ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
            lieDecompositionQ lieDecompositionEps s) -
        (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
            lieDecompositionQ lieDecompositionEps s)) ≤ Zl ^ 2 := by
    refine hXl0.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hL R hR)
        (sq_nonneg (1 + A))) (add_nonneg hD3 hN)) ?_ 2)
    simpa only [Zl] using hinflate (L R) (hL R hR)
  have hXv : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundle (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
        lieCorrectionZeroVectorBundle (I := I) (M := M) g
          (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤ Zv ^ 2 := by
    refine hXv0.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hV R hR)
        (sq_nonneg (1 + A))) (add_nonneg hD3 hN)) ?_ 2)
    simpa only [Zv] using hinflate (V R) (hV R hR)
  have hXa : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g
          (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g) ≤ Za ^ 2 := by
    refine hXa0.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hW R hR)
        (sq_nonneg (1 + A))) (add_nonneg hD3 hN)) ?_ 2)
    simpa only [Za] using hinflate (W R) (hW R hR)
  have hXr : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
        lieCorrectionZeroRiemann (I := I) (M := M) g
          (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤ Zr ^ 2 := by
    refine hXr0.trans (pow_le_pow_left₀
      (mul_nonneg hC hS) ?_ 2)
    simp only [Zr]
    exact mul_le_mul_of_nonneg_left hfull hC
  rw [deTurckSmoothRemainder_self_low_order_sub_decomposition (I := I) (M := M) g T U hT hU
    hδ_lt hδT hδU hδZ hs]
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT_def
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU_def
  set Y1 : SmoothCcTensor g 2 2 :=
    RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT (s • T) -
      RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU (s • U) with hY1_def
  set Y2 : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmT g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
          lieDecompositionQ lieDecompositionEps s) -
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmU g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
          lieDecompositionQ lieDecompositionEps s) with hY2_def
  set Y3 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT - lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU with hY3_def
  set Y4 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroMixedConnection (I := I) (M := M) g gmT g - lieCorrectionZeroMixedConnection (I := I) (M := M) g gmU g with hY4_def
  set Y5 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroRiemann (I := I) (M := M) g gmT - lieCorrectionZeroRiemann (I := I) (M := M) g gmU with hY5_def
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Zg ^ 2 := by
    have hY1raw : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤
        (G R * (1 + A ^ 2) * S) ^ 2 := by
      simpa only [Y1, gmT, gmU, S] using hXg
    refine hY1raw.trans (le_of_eq ?_)
    simp only [Zg, F]
    ring
  have hY2 : covariantJetNormSq (I := I) (M := M) g 2 Y2 ≤ Zl ^ 2 := by
    simpa only [Y2, gmT, gmU] using hXl
  have hY3 : covariantJetNormSq (I := I) (M := M) g 2 Y3 ≤ Zv ^ 2 := by
    simpa only [Y3, gmT, gmU] using hXv
  have hY4 : covariantJetNormSq (I := I) (M := M) g 2 Y4 ≤ Za ^ 2 := by
    simpa only [Y4, gmT, gmU] using hXa
  have hY5 : covariantJetNormSq (I := I) (M := M) g 2 Y5 ≤ Zr ^ 2 := by
    simpa only [Y5, gmT, gmU] using hXr
  refine (covariantJetNormSq_weighted_five_term_sum_le (I := I) (M := M) g
    Y1 Y2 Y3 Y4 Y5 Zg Zl Zv Za Zr hZgn hZln hZvn hZan hZrn
    hY1 hY2 hY3 hY4 hY5).trans (le_of_eq ?_)
  simp only [B, Zg, Zl, Zv, Za, Zr, F, S]
  apply congrArg (fun x : ℝ => x ^ 2)
  ring

theorem exists_ricciDeTurckLowOrderDifference_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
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
          (ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
            (lt_of_le_of_lt hδ_le
              (by norm_num : (1 : ℝ) / 3 < 1))
            hδT hδU hδZ) ≤
        (B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hker⟩ :=
    exists_pathIntegrand_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
    hTU2 hTU3 hTn hUn hTUn
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  let Φ : ℝ → SmoothCcTensor g 2 2 := fun s =>
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδT hδZ s -
      RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g U hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint :=
    covariantJetJoint_sub (I := I) (M := M) g _ _
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g T hδT hδZ)
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g U hδU hδZ)
  let Btot : ℝ := B R * (1 + A ^ 2) * (D3 + D2 + N)
  have hBn : 0 ≤ Btot :=
    mul_nonneg
      (mul_nonneg (hB R hR) (add_nonneg (by norm_num) (sq_nonneg A)))
      (by linarith)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 2 (Φ s) ≤ Btot ^ 2 := by
    intro s hs
    simpa only [Btot, Φ] using
      hker T U hT hU hδ_le hδ0 hδT hδU hδZ
        R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
        hTU2 hTU3 hTn hUn hTUn hs
  have hpath := path_jetL2_le (I := I) (M := M)
    g 2 2 2 Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := Btot)
    (by
      intro t ht
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hpoint t ht)
  simpa only [covariantJetNormSq, ricciDeTurckLowOrderDifference, Φ, S, Btot, Nat.reduceAdd] using hpath

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/RemainderDifferenceBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderPairing.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral (ccTensorToHs)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization

private theorem firstOrderPairing_arithmetic_bound
    (c0 c1 e0 e1 a a4 d2 d3 d4 n nrm : ℝ)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (ha : 0 ≤ a) (ha4 : 0 ≤ a4) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hd4 : 0 ≤ d4) (hn : 0 ≤ n) (hnrm : 0 ≤ nrm) (hle : nrm ≤ n) :
    c0 * (1 + a) * (d4 + d3 + d2 + n) + c1 * a4 * (d3 + n) +
        (e0 * d3 + e1 * nrm + e1 * a * nrm) ≤
      (c0 + c1 + e0 + 2 * e1) * (1 + a + a4) * (d4 + d3 + d2 + n) := by
  have hS : (0 : ℝ) ≤ d4 + d3 + d2 + n := by linarith
  have hP0 : (0 : ℝ) ≤ 1 + a + a4 := by linarith
  have haS : (0 : ℝ) ≤ a * (d4 + d3 + d2 + n) := mul_nonneg ha hS
  have ha4S : (0 : ℝ) ≤ a4 * (d4 + d3 + d2 + n) := mul_nonneg ha4 hS
  have t1 : c0 * (1 + a) * (d4 + d3 + d2 + n) ≤
      c0 * (1 + a + a4) * (d4 + d3 + d2 + n) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hc0) hS
  have t2 : c1 * a4 * (d3 + n) ≤
      c1 * (1 + a + a4) * (d4 + d3 + d2 + n) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith) hc1)
      (by linarith) (by linarith) (mul_nonneg hc1 hP0)
  have t3 : e0 * d3 ≤ e0 * (1 + a + a4) * (d4 + d3 + d2 + n) := by
    have h : d3 ≤ (1 + a + a4) * (d4 + d3 + d2 + n) := by nlinarith
    calc
      e0 * d3 ≤ e0 * ((1 + a + a4) * (d4 + d3 + d2 + n)) :=
        mul_le_mul_of_nonneg_left h he0
      _ = e0 * (1 + a + a4) * (d4 + d3 + d2 + n) := by ring
  have t4 : e1 * nrm ≤ e1 * (1 + a + a4) * (d4 + d3 + d2 + n) := by
    have h : nrm ≤ (1 + a + a4) * (d4 + d3 + d2 + n) := by nlinarith
    calc
      e1 * nrm ≤ e1 * ((1 + a + a4) * (d4 + d3 + d2 + n)) :=
        mul_le_mul_of_nonneg_left h he1
      _ = e1 * (1 + a + a4) * (d4 + d3 + d2 + n) := by ring
  have t5 : e1 * a * nrm ≤ e1 * (1 + a + a4) * (d4 + d3 + d2 + n) := by
    have h : a * nrm ≤ (1 + a + a4) * (d4 + d3 + d2 + n) :=
      mul_le_mul (by linarith) (by linarith) hnrm hP0
    calc
      e1 * a * nrm = e1 * (a * nrm) := by ring
      _ ≤ e1 * ((1 + a + a4) * (d4 + d3 + d2 + n)) :=
        mul_le_mul_of_nonneg_left h he1
      _ = e1 * (1 + a + a4) * (d4 + d3 + d2 + n) := by ring
  nlinarith [t1, t2, t3, t4, t5]

private theorem sqSumLe (x y z j0 j1 : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxyz : x + y ≤ z)
    (h0 : j0 ≤ x ^ 2) (h1 : j1 ≤ y ^ 2) :
    j0 + j1 ≤ z ^ 2 := by
  have hxy : (0 : ℝ) ≤ x + y := by linarith
  have hsq : (x + y) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hxy hxyz 2
  nlinarith [mul_nonneg hx hy]

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem lowOrderCoefficient_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ K : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ K R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      let AT := lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
      let AU := lowerScaleActionCoefficients (I := I) (M := M) g g U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
      covariantJetNormSq (I := I) (M := M) g 2 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) +
          covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤
        (K R * (1 + A + A4) * (D4 + D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρ0, C0f, C1f, hρ0, hC0f, hC1f, hc0⟩ :=
    exists_ricciDeTurckLowOrderDifference_covariantJetNormSq_tame_bound (I := I) (M := M) hDim g
  obtain ⟨ρ1, E0, E1, hρ1, hE0, hE1, hc1⟩ :=
    firstOrderCoefficientDifference_tame (I := I) (M := M) hDim g
  refine ⟨min ρ0 ρ1, fun R => C0f R + C1f R + E0 + 2 * E1,
    lt_min hρ0 hρ1, ?_, ?_⟩
  · intro R hR
    have h0 := hC0f R hR
    have h1 := hC1f R hR
    linarith
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ R A A4 D2 D3 D4 N
    hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4
    hTU2 hTU3 hTU4 hTn hUn hTUn
  dsimp only
  have hM0 := hc0 T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hM1 := hc1 T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    A D3 hA hD3 hT3 hTU3
  have hC0eq := lowerScaleActionCoefficients_zeroOrderCoefficient_sub (I := I) (M := M) g T U
    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδU hδZ
  have hC1eq := lowerScaleActionCoefficients_firstOrderCoefficient_sub (I := I) (M := M) g T U
    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδU hδZ
  have hNrm : (0 : ℝ) ≤
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ :=
    norm_nonneg _
  have hX0 : (0 : ℝ) ≤
      C0f R * (1 + A) * (D4 + D3 + D2 + N) + C1f R * A4 * (D3 + N) :=
    add_nonneg
      (mul_nonneg (mul_nonneg (hC0f R hR) (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg (hC1f R hR) hA4) (by linarith))
  have hY0 : (0 : ℝ) ≤ E0 * D3 + E1 * N + E1 * A * N :=
    add_nonneg
      (add_nonneg (mul_nonneg hE0 hD3) (mul_nonneg hE1 hN))
      (mul_nonneg (mul_nonneg hE1 hA) hN)
  have hYraw : (0 : ℝ) ≤
      E0 * D3 + E1 * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ +
        E1 * A * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ :=
    add_nonneg
      (add_nonneg (mul_nonneg hE0 hD3) (mul_nonneg hE1 hNrm))
      (mul_nonneg (mul_nonneg hE1 hA) hNrm)
  have hYle :
      E0 * D3 + E1 * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ +
          E1 * A * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤
        E0 * D3 + E1 * N + E1 * A * N := by
    have h1 := mul_le_mul_of_nonneg_left hTUn hE1
    have h2 := mul_le_mul_of_nonneg_left hTUn (mul_nonneg hE1 hA)
    linarith
  have hM1' : covariantJetNormSq (I := I) (M := M) g 2
      (firstOrderCoefficientDifference (I := I) (M := M) g T U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
        hδT hδU hδZ) ≤ (E0 * D3 + E1 * N + E1 * A * N) ^ 2 :=
    hM1.trans (pow_le_pow_left₀ hYraw hYle 2)
  have hXY :
      (C0f R * (1 + A) * (D4 + D3 + D2 + N) + C1f R * A4 * (D3 + N)) +
          (E0 * D3 + E1 * N + E1 * A * N) ≤
        (C0f R + C1f R + E0 + 2 * E1) * (1 + A + A4) *
          (D4 + D3 + D2 + N) :=
    firstOrderPairing_arithmetic_bound (C0f R) (C1f R) E0 E1 A A4 D2 D3 D4 N N
      (hC0f R hR) (hC1f R hR) hE0 hE1 hA hA4 hD2 hD3 hD4 hN hN le_rfl
  refine sqSumLe
    (C0f R * (1 + A) * (D4 + D3 + D2 + N) + C1f R * A4 * (D3 + N))
    (E0 * D3 + E1 * N + E1 * A * N)
    ((C0f R + C1f R + E0 + 2 * E1) * (1 + A + A4) * (D4 + D3 + D2 + N))
    _ _ hX0 hY0 hXY ?_ ?_
  · rw [hC0eq]
    exact hM0
  · rw [hC1eq]
    exact hM1'

theorem firstOrderAction_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ K : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ K R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      let AT := lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
      let AU := lowerScaleActionCoefficients (I := I) (M := M) g g U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
      ‖AT.firstOrderActionThirdToSecondOrder (I := I) (M := M) - AU.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
          K R * (1 + A + A4) * (D4 + D3 + D2 + N) ∧
        ‖AT.firstOrderActionSecondToFirstOrder (I := I) (M := M) - AU.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
          K R * (1 + A + A4) * (D4 + D3 + D2 + N) := by
  obtain ⟨ρ, K1, hρ, hK1, hjet⟩ := lowOrderCoefficient_pairing_lipschitz_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, hdiff⟩ := exists_firstOrderAction_spectralSobolev_difference_bounds (I := I) (M := M) hDim g
  refine ⟨ρ, fun R => Ca * K1 R, hρ, fun R hR => mul_nonneg hCa (hK1 R hR), ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ R A A4 D2 D3 D4 N
    hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 hT3 hU3 hT4 hU4
    hTU2 hTU3 hTU4 hTn hUn hTUn
  dsimp only
  have hK : (0 : ℝ) ≤ K1 R * (1 + A + A4) * (D4 + D3 + D2 + N) :=
    mul_nonneg (mul_nonneg (hK1 R hR) (by linarith)) (by linarith)
  have hin := hjet T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn
  obtain ⟨hHi, hLo⟩ :=
    hdiff
      (lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ)
      (lowerScaleActionCoefficients (I := I) (M := M) g g U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ)
      (K1 R * (1 + A + A4) * (D4 + D3 + D2 + N)) hK hin
  exact ⟨hHi.trans_eq (by ring), hLo.trans_eq (by ring)⟩

private theorem zeroOrderCoefficient_sqrt_bound
    (b p d n : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hn : 0 ≤ n) :
    b * (p ^ 4 * (d ^ 2 + n ^ 2)) ≤
      (Real.sqrt b * p ^ 2 * (d + n)) ^ 2 := by
  have hdn : d ^ 2 + n ^ 2 ≤ (d + n) ^ 2 := by
    nlinarith [mul_nonneg hd hn]
  calc
    b * (p ^ 4 * (d ^ 2 + n ^ 2)) ≤
        b * (p ^ 4 * (d + n) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdn (by positivity)) hb
    _ = (Real.sqrt b * p ^ 2 * (d + n)) ^ 2 := by
      calc
        b * (p ^ 4 * (d + n) ^ 2) =
            Real.sqrt b ^ 2 * (p ^ 4 * (d + n) ^ 2) := by
          rw [Real.sq_sqrt hb]
        _ = (Real.sqrt b * p ^ 2 * (d + n)) ^ 2 := by ring

private theorem loPairArith
    (b b0 b1 a d2 d3 n : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (ha : 0 ≤ a) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hn : 0 ≤ n) :
    Real.sqrt b * (1 + a + a ^ 2) ^ 2 * (d2 + n) +
        (b0 * d3 + b1 * n + b1 * a * n) ≤
      (Real.sqrt b + b0 + 2 * b1) *
        (1 + a + a ^ 2) ^ 2 * (d3 + d2 + n) := by
  let p : ℝ := 1 + a + a ^ 2
  let s : ℝ := d3 + d2 + n
  let f : ℝ := p ^ 2 * s
  have hp1 : 1 ≤ p := by
    simp only [p]
    nlinarith [sq_nonneg a]
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp1
  have hp2 : 1 ≤ p ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) hp1 2
  have hs : 0 ≤ s := by
    simp only [s]
    linarith
  have hf : 0 ≤ f := by
    exact mul_nonneg (sq_nonneg p) hs
  have hs_le : s ≤ f := by
    simp only [f]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp2 hs
  have hd2n : d2 + n ≤ s := by
    simp only [s]
    linarith
  have hd3f : d3 ≤ f := by
    apply le_trans _ hs_le
    simp only [s]
    linarith
  have hnf : n ≤ f := by
    apply le_trans _ hs_le
    simp only [s]
    linarith
  have hap : a ≤ p := by
    simp only [p]
    nlinarith [sq_nonneg a]
  have hpp : p ≤ p ^ 2 := by
    nlinarith [mul_nonneg hp0 (by linarith : 0 ≤ p - 1)]
  have haf : a * n ≤ f := by
    have han : a * n ≤ p ^ 2 * s :=
      mul_le_mul (hap.trans hpp)
        (by
          simp only [s]
          linarith)
        hn (sq_nonneg p)
    simpa only [f] using han
  have h0 :
      Real.sqrt b * p ^ 2 * (d2 + n) ≤ Real.sqrt b * f := by
    have hp :
        p ^ 2 * (d2 + n) ≤ p ^ 2 * s :=
      mul_le_mul_of_nonneg_left hd2n (sq_nonneg p)
    have := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg b)
    simpa only [f, mul_assoc] using this
  have h1 : b0 * d3 ≤ b0 * f :=
    mul_le_mul_of_nonneg_left hd3f hb0
  have h2 : b1 * n ≤ b1 * f :=
    mul_le_mul_of_nonneg_left hnf hb1
  have h3 : b1 * a * n ≤ b1 * f := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left haf hb1
  calc
    Real.sqrt b * (1 + a + a ^ 2) ^ 2 * (d2 + n) +
          (b0 * d3 + b1 * n + b1 * a * n) ≤
        Real.sqrt b * f + (b0 * f + b1 * f + b1 * f) := by
      simp only [p] at h0
      linarith
    _ = (Real.sqrt b + b0 + 2 * b1) *
          (1 + a + a ^ 2) ^ 2 * (d3 + d2 + n) := by
      simp only [f, p, s]
      ring

theorem firstOrderActionSecondToFirstOrder_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ K : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ K R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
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
      ‖AT.firstOrderActionSecondToFirstOrder (I := I) (M := M) - AU.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
        K R * (1 + A + A ^ 2) ^ 2 * (D3 + D2 + N) := by
  obtain ⟨ρ0, Bq, hρ0, hBq, hc0⟩ :=
    zeroOrderCoefficientDifference_tame (I := I) (M := M) hDim g
  obtain ⟨ρ1, B0, B1, hρ1, hB0, hB1, hc1⟩ :=
    firstOrderCoefficientDifference_tame (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, hop⟩ := exists_firstOrderActionSecondToFirstOrder_difference_bound (I := I) (M := M) hDim g
  let K : ℝ → ℝ := fun R =>
    Ca * (Real.sqrt (Bq R) + B0 + 2 * B1)
  refine ⟨min ρ0 ρ1, K, lt_min hρ0 hρ1, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCa
      (add_nonneg
        (add_nonneg (Real.sqrt_nonneg _) hB0)
        (mul_nonneg (by norm_num) hB1))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3
    hTU2 hTU3 hTn hUn hTUn
  dsimp only
  let AT := lowerScaleActionCoefficients (I := I) (M := M) g g T
    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT hδZ
  let AU := lowerScaleActionCoefficients (I := I) (M := M) g g U
    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδU hδZ
  let P : ℝ := 1 + A + A ^ 2
  let R0 : ℝ := Real.sqrt (Bq R) * P ^ 2 * (D2 + N)
  let R1 : ℝ := B0 * D3 + B1 * N + B1 * A * N
  have hM0 := hc0 T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hM1 := hc1 T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    A D3 hA hD3 hT3 hTU3
  have hC0eq : AT.zeroOrderCoefficient - AU.zeroOrderCoefficient =
      ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
        hδT hδU hδZ := by
    simp only [AT, AU]
    exact lowerScaleActionCoefficients_zeroOrderCoefficient_sub (I := I) (M := M) g T U _ hδT hδU hδZ
  have hC1eq : AT.firstOrderCoefficient - AU.firstOrderCoefficient =
      firstOrderCoefficientDifference (I := I) (M := M) g T U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
        hδT hδU hδZ := by
    simp only [AT, AU]
    exact lowerScaleActionCoefficients_firstOrderCoefficient_sub (I := I) (M := M) g T U _ hδT hδU hδZ
  have hR0 : 0 ≤ R0 := by
    exact mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg P))
      (add_nonneg hD2 hN)
  have hR1 : 0 ≤ R1 := by
    exact add_nonneg
      (add_nonneg (mul_nonneg hB0 hD3) (mul_nonneg hB1 hN))
      (mul_nonneg (mul_nonneg hB1 hA) hN)
  have hj0 :
      covariantJetNormSq (I := I) (M := M) g 1 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) ≤ R0 ^ 2 := by
    rw [hC0eq]
    refine hM0.trans ?_
    simpa only [R0, P] using
      zeroOrderCoefficient_sqrt_bound (Bq R) (1 + A + A ^ 2) D2 N (hBq R hR) hD2 hN
  have hj1 :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤ R1 ^ 2 := by
    rw [hC1eq]
    refine hM1.trans ?_
    have hraw0 : 0 ≤
        B0 * D3 +
          B1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ +
          B1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ := by
      positivity
    have hrawle :
        B0 * D3 +
            B1 * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (T - U)‖ +
            B1 * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (T - U)‖ ≤ R1 := by
      simp only [R1]
      have h1 := mul_le_mul_of_nonneg_left hTUn hB1
      have h2 := mul_le_mul_of_nonneg_left hTUn (mul_nonneg hB1 hA)
      linarith
    exact pow_le_pow_left₀ hraw0 hrawle 2
  have hpair := hop AT AU R0 R1 hR0 hR1 hj0 hj1
  have hlin :
      R0 + R1 ≤
        (Real.sqrt (Bq R) + B0 + 2 * B1) *
          P ^ 2 * (D3 + D2 + N) := by
    simpa only [R0, R1, P] using
      loPairArith (Bq R) B0 B1 A D2 D3 N
        hB0 hB1 hA hD2 hD3 hN
  calc
    ‖AT.firstOrderActionSecondToFirstOrder (I := I) (M := M) - AU.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
        Ca * (R0 + R1) := hpair
    _ ≤ Ca *
        ((Real.sqrt (Bq R) + B0 + 2 * B1) *
          P ^ 2 * (D3 + D2 + N)) :=
      mul_le_mul_of_nonneg_left hlin hCa
    _ = K R * (1 + A + A ^ 2) ^ 2 * (D3 + D2 + N) := by
      simp only [K, P]
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/FirstOrderPairing.lean ======
