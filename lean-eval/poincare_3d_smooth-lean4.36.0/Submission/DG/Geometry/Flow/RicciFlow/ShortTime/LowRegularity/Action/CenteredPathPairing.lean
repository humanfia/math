-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/L2/Parametric/CoefficientFieldPairing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/LowerScalePathDecomposition.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/CenteredPathPairing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import Submission.DG.Analysis.Integration.L2.SmoothSections.ParametricSmoothness
import Submission.DG.Tensor.RSTensor.Smoothness.Parametric
import Submission.DG.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Decomposition
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/L2/Parametric/CoefficientFieldPairing.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise)

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldApplication_fixed_jointContMDiffOn
    (g : SmoothRiemannianMetric I M) {b c : ℕ}
    (A : ℝ → SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b)
    (S : Set ℝ)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1
        ((A p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 c ℝ E)
        (E := fun x : M => TensorRSSpace 0 c I x) p.1
        ((ccOperatorFieldComp (I := I) (M := M) g 0 b c (A p.2) W).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) := by
  have hW : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 b ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 b ℝ E)
        (E := fun x : M => TensorRSSpace 0 b I x) p.1 (W.toSection p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (W.toSection.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono
      (Set.subset_univ _)
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 0 ℝ E) (V₁ := fun x : M => Tensor0SSpace 0 I x)
    (F₂ := Tensor0SModel c ℝ E) (V₂ := fun x : M => Tensor0SSpace c I x)
    (S := S)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun x : M => Tensor0SSpace 0 I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hWY := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hW hY
  have hAWY := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hA hWY
  refine hAWY.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel c ℝ E)
    (E := fun x : M => Tensor0SSpace c I x) p.1 z) ?_
  rw [operatorFieldComposition_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem operatorFieldApplication_pathIntegralCoeffField
    (g : SmoothRiemannianMetric I M) {b c : ℕ}
    (A : ℝ → SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1
        ((A p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    operatorFieldApply (I := I) (M := M) g b c
        (pathIntegralCoeffField (I := I) (M := M) g b c
          A S hS hSI hA) W =
      pathIntegralCoeffField (I := I) (M := M) g 0 c
        (fun t => ccOperatorFieldComp (I := I) (M := M) g 0 b c (A t) W)
        S hS hSI (operatorFieldApplication_fixed_jointContMDiffOn
          (I := I) (M := M) g A W S hA) := by
  classical
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hcontA : ∀ y : M, ContinuousOn
      (fun t : ℝ => TensorRSSpace.toModel ((A t).toSection y)) S :=
    fun y => jointContMDiff_toModel_continuous_slice
      (I := I) g b c A S hA y
  rw [pathIntegralCoeffField_operatorFieldApplication_eq
    (I := I) (M := M) g b c A W S hS hSI hA hcontA x v]
  let Ψ : ℝ → SmoothCcTensor g 0 c :=
    fun t => ccOperatorFieldComp (I := I) (M := M) g 0 b c (A t) W
  let u : Tensor0SModel 0 ℝ E :=
    Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x)
  have hΨ := operatorFieldApplication_fixed_jointContMDiffOn
    (I := I) (M := M) g A W S hA
  have hcontΨ : ContinuousOn
      (fun t : ℝ => TensorRSSpace.toModel ((Ψ t).toSection x)) S :=
    jointContMDiff_toModel_continuous_slice (I := I) g 0 c Ψ S hΨ x
  have hΨInt : IntervalIntegrable
      (fun t : ℝ => TensorRSSpace.toModel ((Ψ t).toSection x))
      volume 0 1 := (hcontΨ.mono hSI).intervalIntegrable
  have hcontApp : ContinuousOn
      (fun t : ℝ => (TensorRSSpace.toModel ((Ψ t).toSection x)) u) S :=
    (ContinuousLinearMap.apply ℝ (Tensor0SModel c ℝ E) u).continuous.comp_continuousOn
      (f := fun t : ℝ => TensorRSSpace.toModel ((Ψ t).toSection x))
      hcontΨ
  have hΨAppInt : IntervalIntegrable
      (fun t : ℝ => (TensorRSSpace.toModel ((Ψ t).toSection x)) u)
      volume 0 1 := (hcontApp.mono hSI).intervalIntegrable
  let L : Tensor0SModel c ℝ E →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin c => E) ℝ v
  rw [unitModel, toModel_tensorRS_apply (I := I) 0 c x]
  change _ = L (TensorRSSpace.toModel
    ((pathIntegralCoeffField (I := I) (M := M) g 0 c Ψ
      S hS hSI hΨ).toSection x) u)
  rw [pathIntegralCoeffField_toModel]
  rw [ContinuousLinearMap.intervalIntegral_apply hΨInt u]
  change _ = L (∫ t in (0 : ℝ)..1,
    (TensorRSSpace.toModel ((Ψ t).toSection x)) u)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm L hΨAppInt]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  change unitModel (I := I) (M := M) g c
      (operatorFieldApply (I := I) (M := M) g b c (A t) W) x v =
    unitModel (I := I) (M := M) g c (Ψ t) x v
  simp only [Ψ, operatorFieldComposition_zero_eq_operatorFieldApply]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem pathIntegralCoeffField_add_const
    (g : SmoothRiemannianMetric I M) {b c : ℕ}
    (A : ℝ → SmoothCcTensor g b c) (C : SmoothCcTensor g b c)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1
        ((A p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hAC : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1
        (((A p.2) + C).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    pathIntegralCoeffField (I := I) (M := M) g b c A S hS hSI hA + C =
      pathIntegralCoeffField (I := I) (M := M) g b c
        (fun t => A t + C) S hS hSI hAC := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  have hcontA := jointContMDiff_toModel_continuous_slice
    (I := I) g b c A S hA x
  have hAInt : IntervalIntegrable
      (fun t : ℝ => TensorRSSpace.toModel ((A t).toSection x)) volume 0 1 :=
    (hcontA.mono hSI).intervalIntegrable
  simp only [pathIntegralCoeffField_toModel, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply, TensorRSSpace.toModel_add]
  rw [intervalIntegral.integral_add hAInt intervalIntegrable_const,
    intervalIntegral.integral_const]
  norm_num

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem inner_pathIntegralCoeffField_data
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) q.1
        ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    (Inner.inner ℝ V
          (pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint) =
        ∫ t in (0 : ℝ)..1, Inner.inner ℝ V (Φ t)) ∧
      IntervalIntegrable (fun t : ℝ => Inner.inner ℝ V (Φ t))
        volume 0 1 := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace ℝ := borel ℝ
  let : BorelSpace ℝ := ⟨rfl⟩
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let Ξ := pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint
  let F : ℝ → M → ℝ := fun t x =>
    tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (V.toFun x) ((Φ t).toFun x)
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ S := by
    rw [← Set.uIcc_of_le (zero_le_one (α := ℝ))]
    exact hSI
  have hswapCont : Continuous (fun p : ℝ × M => (p.2, p.1)) := by
    fun_prop
  have hdom : (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) ⊆
      (fun p : ℝ × M => (p.2, p.1)) ⁻¹' ((Set.univ : Set M) ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ⟨Set.mem_univ _, hIcc ht⟩
  have hΦ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) p.2
        ((Φ p.1).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    refine (hjoint.continuousOn.comp hswapCont.continuousOn hdom).congr ?_
    rintro ⟨t, x⟩ -
    rfl
  have hV : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) p.2
        (V.toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    exact (V.toSection.contMDiff.continuous.comp continuous_snd).continuousOn
  have hinnerMap : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk'
        (TensorRSModel 0 2 ℝ E →L[ℝ] TensorRSModel 0 2 ℝ E →L[ℝ] ℝ)
        (E := fun x : M =>
          TensorRSSpace 0 2 I x →L[ℝ] TensorRSSpace 0 2 I x →L[ℝ] ℝ)
        p.2
        (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorRSRiemannianInnerCLM_continuous
      (I := I) (M := M) g 0 2).comp continuous_snd).continuousOn
  have happ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.2
          (V.toSection p.2) ((Φ p.1).toSection p.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    ContinuousOn.clm_bundle_apply₂
      (F₁ := TensorRSModel 0 2 ℝ E) (F₂ := TensorRSModel 0 2 ℝ E)
      (F₃ := ℝ) (b := fun p : ℝ × M => p.2) hinnerMap hV hΦ
  have hFcont : ContinuousOn (Function.uncurry F)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    have hscalar : ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
            (I := I) (M := M) g 0 2 p.2
            (V.toSection p.2) ((Φ p.1).toSection p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
      intro p hp
      have hp2 := ((FiberBundle.continuousWithinAt_totalSpace ℝ
        (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
          (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
            (I := I) (M := M) g 0 2 p.2
            (V.toSection p.2) ((Φ p.1).toSection p.2)))).mp (happ p hp)).2
      exact hp2
    refine hscalar.congr ?_
    rintro ⟨t, x⟩ -
    simp only [F, Function.uncurry_apply_pair, SmoothCcTensor.toFun_apply]
    rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨Cb, hCb⟩ := (hcompact.image_of_continuousOn hFcont.norm).bddAbove
  have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.uIoc_of_le (by norm_num)
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      huIoc, Real.volume_Ioc]
    simp
  have hprodEq :
      (volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ =
        (volume.prod μ).restrict
          (Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    rw [Measure.prod_restrict]
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    rw [hprodEq]
    refine ContinuousOn.aestronglyMeasurable ?_
      (measurableSet_uIoc.prod MeasurableSet.univ)
    exact hFcont.mono
      (Set.prod_mono (huIoc ▸ Set.Ioc_subset_Icc_self) (subset_refl _))
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    refine Integrable.of_mem_Icc (-Cb) Cb hmeas.aemeasurable ?_
    rw [hprodEq]
    have hae : ∀ᵐ p ∂((volume.prod μ).restrict
        (Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set M))),
        p ∈ Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set M) :=
      ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)
    filter_upwards [hae] with p hp
    have hmem : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M) :=
      ⟨(huIoc ▸ Set.Ioc_subset_Icc_self) hp.1, hp.2⟩
    have hb := hCb (Set.mem_image_of_mem _ hmem)
    rw [Real.norm_eq_abs] at hb
    exact ⟨neg_le_of_abs_le hb, le_trans (le_abs_self _) hb⟩
  have hperx : ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (V.toFun x) (Ξ.toFun x) =
        ∫ t in (0 : ℝ)..1, F t x := by
    intro x
    have hcontΦ := jointContMDiff_toModel_continuous_slice
      (I := I) g 0 2 Φ S hjoint x
    have hΦInt : IntervalIntegrable
        (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) volume 0 1 :=
      (hcontΦ.mono hSI).intervalIntegrable
    let LV : TensorRSModel 0 2 ℝ E →L[ℝ] ℝ :=
      DifferentialGeometry.Tensor.TensorRSRiemannianBundle.innerModelCLMRS
        (I := I) (M := M) g 0 2 x (V.toFun x)
    change LV (TensorRSSpace.toModel (Ξ.toSection x)) = _
    rw [show Ξ = pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint from rfl]
    rw [pathIntegralCoeffField_toModel]
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm LV hΦInt]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [F]
    rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.innerModelCLMRS_apply]
    rfl
  have hleft : Inner.inner ℝ V Ξ =
      ∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ := by
    rw [SmoothCcTensor.inner_def]
    unfold tensorL2Inner
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall hperx)
  have hswap :
      (∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ) =
        ∫ t in (0 : ℝ)..1, ∫ x, F t x ∂μ :=
    (MeasureTheory.intervalIntegral_integral_swap (μ := μ) (f := F) hint).symm
  have hright : ∀ t : ℝ, Inner.inner ℝ V (Φ t) = ∫ x, F t x ∂μ := by
    intro t
    rw [SmoothCcTensor.inner_def]
    rfl
  have heq : Inner.inner ℝ V
        (pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint) =
      ∫ t in (0 : ℝ)..1, Inner.inner ℝ V (Φ t) := by
    rw [show pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint = Ξ from rfl]
    rw [hleft, hswap]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    exact (hright t).symm
  have hpr := hint.integral_prod_left
  change Integrable (fun t : ℝ => ∫ x, F t x ∂μ)
    (volume.restrict (Set.uIoc (0 : ℝ) 1)) at hpr
  have hfun : (fun t : ℝ => ∫ x, F t x ∂μ) =
      fun t : ℝ => Inner.inner ℝ V (Φ t) := by
    funext t
    exact (hright t).symm
  rw [hfun] at hpr
  have hintInner : IntervalIntegrable
      (fun t : ℝ => Inner.inner ℝ V (Φ t)) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact hpr
  exact ⟨heq, hintInner⟩

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem inner_pathIntegralCoeffField_eq_intervalIntegral
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) q.1
        ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    Inner.inner ℝ V
        (pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint) =
      ∫ t in (0 : ℝ)..1, Inner.inner ℝ V (Φ t) :=
  (inner_pathIntegralCoeffField_data (I := I) (M := M)
    g V Φ S hS hSI hjoint).1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem intervalIntegrable_inner_of_jointContMDiffOn
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) q.1
        ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    IntervalIntegrable (fun t : ℝ => Inner.inner ℝ V (Φ t))
      volume 0 1 :=
  (inner_pathIntegralCoeffField_data (I := I) (M := M)
    g V Φ S hS hSI hjoint).2

end DifferentialGeometry.Integral.L2

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/L2/Parametric/CoefficientFieldPairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/LowerScalePathDecomposition.lean ======
section


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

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
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem unitModel_add_app
    (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2 (A + B) x v =
      unitModel (I := I) (M := M) g 2 A x v +
        unitModel (I := I) (M := M) g 2 B x v := by
  have hfun : unitModel (I := I) (M := M) g 2 (A + B) x =
      unitModel (I := I) (M := M) g 2 A x +
        unitModel (I := I) (M := M) g 2 B x := by
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, Tensor0SSpace.toModel_add]
  rw [hfun, add_apply]

theorem lowerScaleActionCoefficients_sum_eq_path_integral_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
    let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
    A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
              hδ_lt hδ hδ_lt hδZ +
            metricPrincipalDefectCurvCoeff (I := I) g g) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
            hδ_lt hδ hδ_lt hδZ)
          (iteratedCovGrad (I := I) g 0 2 1 T) +
        operatorFieldApply (I := I) (M := M) g 4 2
          (rhsTopPathIntegral (I := I) (M := M) g T 0
              hδ_lt hδ hδ_lt hδZ -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
  classical
  let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
  obtain ⟨_, _, hsplit⟩ := lowData_split (I := I) (M := M) g g_bg
  have hsplitT := (hsplit T hTsymm hδ_le hδ0 hδ hδZ).1
  change A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T = _
  rw [← hsplitT]
  change
    (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
        rawTensorConnLapSmooth (I := I) g 0 2 T) -
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg (0 : SmoothCcTensor g 0 2)
          hδ_lt hδZ -
        rawTensorConnLapSmooth (I := I) g 0 2
          (0 : SmoothCcTensor g 0 2)) = _
  have hlap0 : rawTensorConnLapSmooth (I := I) g 0 2
      (0 : SmoothCcTensor g 0 2) = 0 := by
    have hzero := rawTensorConnLapSmooth_sub
      (I := I) (M := M) g 0 2 T T
    rwa [sub_self, sub_self] at hzero
  rw [hlap0, sub_zero]
  rw [show
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
          rawTensorConnLapSmooth (I := I) g 0 2 T) -
        deTurckRHSAtMetricPerturbation (I := I) g g_bg (0 : SmoothCcTensor g 0 2)
          hδ_lt hδZ =
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation (I := I) g g_bg (0 : SmoothCcTensor g 0 2)
            hδ_lt hδZ) -
        rawTensorConnLapSmooth (I := I) g 0 2 T by abel]
  rw [de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals (I := I) (M := M) g g_bg T 0
    hTsymm (zero_metricPerturbation_symmetric (I := I) (M := M) g)
    hδ_lt hδ hδ_lt hδZ]
  simp only [sub_zero, iteratedCovGrad_zero]
  have htop := principalCoefficientAction_decomposition (I := I) (M := M) g g T
  simp only [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    sub_self, operatorFieldApplication_zero_left, add_zero] at htop
  have hlap : rawTensorConnLapSmooth (I := I) g 0 2 T =
      operatorFieldApply (I := I) (M := M) g 4 2
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
          (iteratedCovGrad (I := I) g 0 2 2 T) -
        operatorFieldApply (I := I) (M := M) g 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g g) T := by
    exact (eq_sub_iff_add_eq).2 htop.symm
  rw [hlap]
  simp only [operatorFieldApplication_add_left, operatorFieldApplication_sub_left]
  module

theorem oneMinusConnectionLaplacian_lowerScaleActionCoefficients_eq_path_terms
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
    let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
    let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hδ_lt hδ hδ_lt hδZ
    let P1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hδ_lt hδ hδ_lt hδZ
    let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
      hδ_lt hδ hδ_lt hδZ
    let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
    let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
    let B02 :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2 P2
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 LT))
    oneMinusConnLapSmooth (I := I) g 0 2
          (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) -
        operatorFieldApply (I := I) (M := M) g 4 2 (P2 - Φ0)
          (iteratedCovGrad (I := I) g 0 2 2 LT) =
      B02 +
        oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 3 2 P1
            (iteratedCovGrad (I := I) g 0 2 1 T)) +
        operatorFieldApply (I := I) (M := M) g 2 2 K0 LT := by
  classical
  let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
  let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
    hδ_lt hδ hδ_lt hδZ
  let P1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
    hδ_lt hδ hδ_lt hδZ
  let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
    hδ_lt hδ hδ_lt hδZ
  let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let B02 :=
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 T)) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2
          (iteratedCovGrad (I := I) g 0 2 2 LT))
  dsimp only
  have hpath := lowerScaleActionCoefficients_sum_eq_path_integral_decomposition (I := I) (M := M) g g_bg T hTsymm
    hδ_le hδ0 hδ hδZ
  dsimp only at hpath
  have hlap0 : rawTensorConnLapSmooth (I := I) g 0 2
      (0 : SmoothCcTensor g 0 2) = 0 := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 2 T T
    simpa only [sub_self] using h
  have hlap_neg (X : SmoothCcTensor g 0 2) :
      rawTensorConnLapSmooth (I := I) g 0 2 (-X) =
        -rawTensorConnLapSmooth (I := I) g 0 2 X := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 2
      (0 : SmoothCcTensor g 0 2) X
    simpa only [zero_sub, hlap0] using h
  have hlap_add (X Y : SmoothCcTensor g 0 2) :
      rawTensorConnLapSmooth (I := I) g 0 2 (X + Y) =
        rawTensorConnLapSmooth (I := I) g 0 2 X +
          rawTensorConnLapSmooth (I := I) g 0 2 Y := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 2 X (-Y)
    simpa only [sub_neg_eq_add, hlap_neg] using h
  have hL_add (X Y : SmoothCcTensor g 0 2) :
      oneMinusConnLapSmooth (I := I) g 0 2 (X + Y) =
        oneMinusConnLapSmooth (I := I) g 0 2 X +
          oneMinusConnLapSmooth (I := I) g 0 2 Y := by
    unfold oneMinusConnLapSmooth
    rw [hlap_add]
    abel
  have hL_sub (X Y : SmoothCcTensor g 0 2) :
      oneMinusConnLapSmooth (I := I) g 0 2 (X - Y) =
        oneMinusConnLapSmooth (I := I) g 0 2 X -
          oneMinusConnLapSmooth (I := I) g 0 2 Y := by
    unfold oneMinusConnLapSmooth
    rw [rawTensorConnLapSmooth_sub]
    abel
  have hL_lap :
      oneMinusConnLapSmooth (I := I) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T) =
        rawTensorConnLapSmooth (I := I) g 0 2 LT := by
    simp only [LT, oneMinusConnLapSmooth,
      rawTensorConnLapSmooth_sub]
  have htopT := principalCoefficientAction_decomposition (I := I) (M := M) g g T
  have htopLT := principalCoefficientAction_decomposition (I := I) (M := M) g g LT
  simp only [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    sub_self, operatorFieldApplication_zero_left, add_zero] at htopT htopLT
  have hinside :
      operatorFieldApply (I := I) (M := M) g 2 2 (P0 + K0) T +
          operatorFieldApply (I := I) (M := M) g 3 2 P1
            (iteratedCovGrad (I := I) g 0 2 1 T) +
          operatorFieldApply (I := I) (M := M) g 4 2 (P2 - Φ0)
            (iteratedCovGrad (I := I) g 0 2 2 T) =
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T +
            operatorFieldApply (I := I) (M := M) g 3 2 P1
              (iteratedCovGrad (I := I) g 0 2 1 T) +
            operatorFieldApply (I := I) (M := M) g 4 2 P2
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          rawTensorConnLapSmooth (I := I) g 0 2 T := by
    rw [operatorFieldApplication_add_left, operatorFieldApplication_sub_left, htopT]
    module
  rw [hpath, hinside, hL_sub, hL_add, hL_add, operatorFieldApplication_sub_left,
    hL_lap, htopLT]
  module

omit [SigmaCompactSpace M] in
theorem low_order_path_integral_eq_decomposition_add_edge_pairing
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
          hdelta_lt hdelta hdelta_lt hdeltaZ) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (rhsDecomposition0Int (I := I) (M := M) g g_bg T
            hdelta_lt hdelta hdeltaZ) T +
        operatorFieldApply (I := I) (M := M) g 2 2
          (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt
            hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB
              lieDecompositionQ lieDecompositionEps) T := by
  classical
  let S : Set Real := metricPerturbationPathDomain (δ := delta) (δ' := delta)
  have hS : IsOpen S := metricPerturbationPathDomain_isOpen
  have hSI : Set.uIcc (0 : Real) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let A : Real → SmoothCcTensor g 2 2 := fun s =>
    ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s
  let R : Real → SmoothCcTensor g 2 2 :=
    rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ
  let Q : Real → SmoothCcTensor g 2 2 :=
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T T hdelta hdeltaZ
      ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps
  have hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 A
      (δ := delta) (δ' := delta) := by
    simpa only [A] using ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M)
      g g_bg T 0 hdelta hdeltaZ
  have hR : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 R
      (δ := delta) (δ' := delta) := by
    simpa only [R] using rhsDecomposition0_joint (I := I) (M := M)
      g g_bg T hdelta hdeltaZ
  have hQ : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 Q
      (δ := delta) (δ' := delta) := by
    rw [linearizedRicciCovariantJetJointSmoothness]
    exact ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T T hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB
        lieDecompositionQ lieDecompositionEps
  have hcA : ∀ x : M, ContinuousOn (fun t : Real =>
      TensorRSSpace.toModel ((A t).toSection x)) S := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g 2 2 A S hA x
  have hcR : ∀ x : M, ContinuousOn (fun t : Real =>
      TensorRSSpace.toModel ((R t).toSection x)) S := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g 2 2 R S hR x
  have hcQ : ∀ x : M, ContinuousOn (fun t : Real =>
      TensorRSSpace.toModel ((Q t).toSection x)) S := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g 2 2 Q S hQ x
  have hPiA :
      ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
          hdelta_lt hdelta hdelta_lt hdeltaZ =
        pathIntegralCoeffField (I := I) (M := M) g 2 2
          A S hS hSI hA := rfl
  have hPiR :
      rhsDecomposition0Int (I := I) (M := M) g g_bg T
          hdelta_lt hdelta hdeltaZ =
        pathIntegralCoeffField (I := I) (M := M) g 2 2
          R S hS hSI hR := rfl
  have hPiQ :
      ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt
          hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB
            lieDecompositionQ lieDecompositionEps =
        pathIntegralCoeffField (I := I) (M := M) g 2 2
          Q S hS hSI hQ := rfl
  apply smoothCcTensor_ext_of_unitModel
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  rw [unitModel_add_app, hPiA, hPiR, hPiQ]
  rw [pathIntegralCoeffField_operatorFieldApplication_eq
      (I := I) (M := M) g 2 2 A T S hS hSI hA hcA x v,
    pathIntegralCoeffField_operatorFieldApplication_eq
      (I := I) (M := M) g 2 2 R T S hS hSI hR hcR x v,
    pathIntegralCoeffField_operatorFieldApplication_eq
      (I := I) (M := M) g 2 2 Q T S hS hSI hQ hcQ x v]
  have hIR : IntervalIntegrable (fun s : Real =>
      unitModel (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2 (R s) T) x v)
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g 2 2 R T S hSI hcR x v
  have hIQ : IntervalIntegrable (fun s : Real =>
      unitModel (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T) x v)
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g 2 2 Q T S hSI hcQ x v
  rw [← intervalIntegral.integral_add hIR hIQ]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  have hsI : s ∈ Set.Icc (0 : Real) 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using hs
  have hdiag :
      operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T =
        operatorFieldApply (I := I) (M := M) g 4 2
          (rhsDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
    change operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ
          ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s) T = _
    simpa only [rhsDecomposition2, ricciDecomposition2, lieDecomposition2] using
      ricciDeTurckTopOrderPairingCoefficient_apply (I := I) (M := M) g T hdelta hdeltaZ
        ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
  have hpoint :
      operatorFieldApply (I := I) (M := M) g 2 2 (A s) T =
        operatorFieldApply (I := I) (M := M) g 2 2 (R s) T +
          operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T := by
    rw [hdiag]
    have hcoeff :
        ricciDeTurckRemainderZeroOrderCoefficient
            (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s =
          DeTurckCoefficients.ricciDeTurckRemainderZeroOrderCoefficient
            (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s := by
      with_unfolding_all rfl
    dsimp only [A, R]
    rw [hcoeff]
    exact rhsLow0_decomposition (I := I) (M := M)
      g g_bg T hTsymm hdelta_lt hdelta hdeltaZ hsI
  simpa only [unitModel_add_app] using congrArg
    (fun W => unitModel (I := I) (M := M) g 2 W x v) hpoint

omit [SigmaCompactSpace M] in
theorem lowerScaleZerothSecondOrderTerms_eq_raw_commutator_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta) :
    let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let R0 := rhsDecomposition0Int (I := I) (M := M) g g_bg T
      hdelta_lt hdelta hdeltaZ
    let Q := fun U : SmoothCcTensor g 0 2 =>
      ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
        hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps
    let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
    let B02 :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2 P2
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 LT))
    let PairComm :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T) -
        operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
        operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT +
        operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
    let RawComm :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 R0 T) + PairComm
    let TopComm :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 T)) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2
          (iteratedCovGrad (I := I) g 0 2 2 LT)
    B02 =
      RawComm + TopComm +
        operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
        operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT -
        operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T := by
  classical
  dsimp only
  rw [low_order_path_integral_eq_decomposition_add_edge_pairing (I := I) (M := M) g g_bg T hTsymm
    hdelta_lt hdelta hdeltaZ]
  rw [oneMinusConn_add (I := I) (M := M) g 0 2]
  module

omit [SigmaCompactSpace M] in
theorem lowerScaleZerothSecondOrderTerms_eq_centered_commutator_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta) :
    let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let R0 := rhsDecomposition0Int (I := I) (M := M) g g_bg T
      hdelta_lt hdelta hdeltaZ
    let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
    let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
    let Q := fun U : SmoothCcTensor g 0 2 =>
      ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
        hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps
    let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
    let Cross :=
      operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
        operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
    let PairComm :=
      oneMinusConnLapSmooth (I := I) g 0 2 Z -
        operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
        operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
    let C := P2 - Φ0
    let B02 :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2 P2
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 LT))
    let J :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
        PairComm +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2 C
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          operatorFieldApply (I := I) (M := M) g 4 2 C
            (iteratedCovGrad (I := I) g 0 2 2 LT)) - Z
    B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT = J + Cross := by
  classical
  dsimp only
  have hraw := lowerScaleZerothSecondOrderTerms_eq_raw_commutator_decomposition (I := I) (M := M) g g_bg T hTsymm
    hdelta_lt hdelta hdeltaZ
  dsimp only at hraw
  rw [hraw]
  have hL_sub (X Y : SmoothCcTensor g 0 2) :
      oneMinusConnLapSmooth (I := I) g 0 2 (X - Y) =
        oneMinusConnLapSmooth (I := I) g 0 2 X -
          oneMinusConnLapSmooth (I := I) g 0 2 Y := by
    unfold oneMinusConnLapSmooth
    rw [rawTensorConnLapSmooth_sub]
    abel
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  have hL_lap :
      oneMinusConnLapSmooth (I := I) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T) =
        rawTensorConnLapSmooth (I := I) g 0 2 LT := by
    simp only [LT, oneMinusConnLapSmooth, rawTensorConnLapSmooth_sub]
  have htopT := principalCoefficientAction_decomposition (I := I) (M := M) g g T
  have htopLT := principalCoefficientAction_decomposition (I := I) (M := M) g g LT
  simp only [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    sub_self, operatorFieldApplication_zero_left, add_zero] at htopT htopLT
  rw [operatorFieldApplication_add_left, oneMinusConn_add (I := I) (M := M) g 0 2,
    operatorFieldApplication_sub_left, hL_sub, operatorFieldApplication_sub_left, htopT, htopLT,
    oneMinusConn_add (I := I) (M := M) g 0 2, hL_lap]
  module

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/LowerScalePathDecomposition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/CenteredPathPairing.lean ======
section


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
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
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem inner_oneMinusConnLap_pathIntegral_data
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((Φ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    let P := pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hΦ
    (Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 P) =
        ∫ t in (0 : ℝ)..1,
          Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (Φ t))) ∧
      IntervalIntegrable
        (fun t : ℝ =>
          Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (Φ t)))
        volume 0 1 := by
  dsimp only
  let LV := oneMinusConnLapSmooth (I := I) g 0 2 V
  let P := pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hΦ
  have hbase := DifferentialGeometry.Integral.L2.inner_pathIntegralCoeffField_eq_intervalIntegral
    (I := I) (M := M) g LV Φ S hS hSI hΦ
  have hbaseInt := DifferentialGeometry.Integral.L2.intervalIntegrable_inner_of_jointContMDiffOn
    (I := I) (M := M) g LV Φ S hS hSI hΦ
  have hmove : Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 P) =
      Inner.inner ℝ LV P := by
    calc
      Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 P) =
          Inner.inner ℝ (oneMinusConnLapSmooth (I := I) g 0 2 P) V := real_inner_comm _ _
      _ = Inner.inner ℝ P LV := by
        simpa only [SmoothCcTensor.inner_def, LV] using
          oneMinusConnLapSmooth_l2Inner_selfAdjoint (I := I) (M := M) g 0 2 P V
      _ = Inner.inner ℝ LV P := real_inner_comm _ _
  have hpoint : ∀ t : ℝ,
      Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (Φ t)) =
        Inner.inner ℝ LV (Φ t) := by
    intro t
    calc
      Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (Φ t)) =
          Inner.inner ℝ (oneMinusConnLapSmooth (I := I) g 0 2 (Φ t)) V := real_inner_comm _ _
      _ = Inner.inner ℝ (Φ t) LV := by
        simpa only [SmoothCcTensor.inner_def, LV] using
          oneMinusConnLapSmooth_l2Inner_selfAdjoint (I := I) (M := M) g 0 2 (Φ t) V
      _ = Inner.inner ℝ LV (Φ t) := real_inner_comm _ _
  have hfun : (fun t : ℝ =>
      Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (Φ t))) =
      fun t : ℝ => Inner.inner ℝ LV (Φ t) := by
    funext t
    exact hpoint t
  refine ⟨?_, ?_⟩
  · rw [hmove, show P = pathIntegralCoeffField (I := I) (M := M)
      g 0 2 Φ S hS hSI hΦ from rfl, hbase, hfun]
  · rw [hfun]
    exact hbaseInt

private theorem inner_centered_pathIntegral_data
    (g : SmoothRiemannianMetric I M) (V : SmoothCcTensor g 0 2)
    (A B C D : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1 ((A p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1 ((B p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hC : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1 ((C p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hD : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1 ((D p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    let PA := pathIntegralCoeffField (I := I) (M := M) g 0 2 A S hS hSI hA
    let PB := pathIntegralCoeffField (I := I) (M := M) g 0 2 B S hS hSI hB
    let PC := pathIntegralCoeffField (I := I) (M := M) g 0 2 C S hS hSI hC
    let PD := pathIntegralCoeffField (I := I) (M := M) g 0 2 D S hS hSI hD
    (Inner.inner ℝ V
        (oneMinusConnLapSmooth (I := I) g 0 2 PA +
          oneMinusConnLapSmooth (I := I) g 0 2 PB +
          oneMinusConnLapSmooth (I := I) g 0 2 PC - PD) =
      ∫ t in (0 : ℝ)..1, Inner.inner ℝ V
        (oneMinusConnLapSmooth (I := I) g 0 2 (A t) +
          oneMinusConnLapSmooth (I := I) g 0 2 (B t) +
          oneMinusConnLapSmooth (I := I) g 0 2 (C t) - D t)) ∧
      IntervalIntegrable (fun t : ℝ => Inner.inner ℝ V
        (oneMinusConnLapSmooth (I := I) g 0 2 (A t) +
          oneMinusConnLapSmooth (I := I) g 0 2 (B t) +
          oneMinusConnLapSmooth (I := I) g 0 2 (C t) - D t)) volume 0 1 := by
  dsimp only
  obtain ⟨hAe, hAi⟩ := inner_oneMinusConnLap_pathIntegral_data
    (I := I) (M := M) g V A S hS hSI hA
  obtain ⟨hBe, hBi⟩ := inner_oneMinusConnLap_pathIntegral_data
    (I := I) (M := M) g V B S hS hSI hB
  obtain ⟨hCe, hCi⟩ := inner_oneMinusConnLap_pathIntegral_data
    (I := I) (M := M) g V C S hS hSI hC
  have hDe := DifferentialGeometry.Integral.L2.inner_pathIntegralCoeffField_eq_intervalIntegral
    (I := I) (M := M) g V D S hS hSI hD
  have hDi := DifferentialGeometry.Integral.L2.intervalIntegrable_inner_of_jointContMDiffOn
    (I := I) (M := M) g V D S hS hSI hD
  refine ⟨?_, ?_⟩
  · rw [inner_sub_right, inner_add_right, inner_add_right, hAe, hBe, hCe, hDe]
    rw [← intervalIntegral.integral_add hAi hBi,
      ← intervalIntegral.integral_add (hAi.add hBi) hCi,
      ← intervalIntegral.integral_sub ((hAi.add hBi).add hCi) hDi]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [inner_sub_right, inner_add_right, inner_add_right]
  · have hi := ((hAi.add hBi).add hCi).sub hDi
    have hfun : (fun t : ℝ =>
        Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (A t)) +
          Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (B t)) +
          Inner.inner ℝ V (oneMinusConnLapSmooth (I := I) g 0 2 (C t)) -
          Inner.inner ℝ V (D t)) =
        fun t : ℝ => Inner.inner ℝ V
          (oneMinusConnLapSmooth (I := I) g 0 2 (A t) +
            oneMinusConnLapSmooth (I := I) g 0 2 (B t) +
            oneMinusConnLapSmooth (I := I) g 0 2 (C t) - D t) := by
      funext t
      rw [inner_sub_right, inner_add_right, inner_add_right]
    rw [← hfun]
    exact hi

theorem centeredPathPairing_eq_intervalIntegral_and_intervalIntegrable
    (g g_bg : SmoothRiemannianMetric I M) (T V : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w = ccTensorBilin (I := I) g T x w v)
    {delta : ℝ} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
    let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
    let HT := iteratedCovGrad (I := I) g 0 2 2 T
    let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
    let B02 := oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
    let Js := fun s : ℝ =>
      let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
      let R0s := rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s
      let Qs := fun U : SmoothCcTensor g 0 2 =>
        ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
          ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
      let Zs := operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) T
      let PairComms := oneMinusConnLapSmooth (I := I) g 0 2 Zs -
        operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T -
        operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT + Zs
      let Cs := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs - Φ0
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 (R0s + K0) T) +
        PairComms +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2 Cs HT) -
          operatorFieldApply (I := I) (M := M) g 4 2 Cs HLT) - Zs
    let Crosss := fun s : ℝ =>
      let Qs := fun U : SmoothCcTensor g 0 2 =>
        ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
          ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T +
        operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT
    (Inner.inner ℝ V (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT) =
        ∫ s in (0 : ℝ)..1, Inner.inner ℝ V (Js s + Crosss s)) ∧
      IntervalIntegrable (fun s : ℝ =>
        Inner.inner ℝ V (Js s + Crosss s)) volume 0 1 := by
  classical
  dsimp only
  let S : Set ℝ := metricPerturbationPathDomain (δ := delta) (δ' := delta)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let R : ℝ → SmoothCcTensor g 2 2 :=
    rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ
  let K0 : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
  let Φ : ℝ → SmoothCcTensor g 4 2 := fun s =>
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
  let Φ0 : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let Q : ℝ → SmoothCcTensor g 2 2 := fun s =>
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T T hdelta hdeltaZ
      ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
  let A0 : ℝ → SmoothCcTensor g 0 2 := fun s =>
    operatorFieldApply (I := I) (M := M) g 2 2 (R s + K0) T
  let Z0 : ℝ → SmoothCcTensor g 0 2 := fun s =>
    operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T
  let CHT : ℝ → SmoothCcTensor g 0 2 := fun s =>
    operatorFieldApply (I := I) (M := M) g 4 2 (Φ s - Φ0) HT
  let CHLT : ℝ → SmoothCcTensor g 0 2 := fun s =>
    operatorFieldApply (I := I) (M := M) g 4 2 (Φ s - Φ0) HLT
  have hR : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 R
      (δ := delta) (δ' := delta) := by
    simpa only [R] using rhsDecomposition0_joint (I := I) (M := M)
      g g_bg T hdelta hdeltaZ
  have hRK : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2
      (fun s => R s + K0) (δ := delta) (δ' := delta) :=
    covariantJetJoint_add (I := I) (M := M) g R (fun _ => K0) hR
      (covariantJetJoint_const (I := I) (M := M) g K0)
  have hA0 := operatorFieldApplication_fixed_jointContMDiffOn (I := I) (M := M)
    g (fun s => R s + K0) T S hRK
  have hQ : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 Q
      (δ := delta) (δ' := delta) := by
    rw [linearizedRicciCovariantJetJointSmoothness]
    simpa only [Q] using ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T T hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps
  have hZ0 := operatorFieldApplication_fixed_jointContMDiffOn (I := I) (M := M) g Q T S hQ
  have hC : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 4
      (fun s => Φ s - Φ0) (δ := delta) (δ' := delta) := by
    simpa only [Φ, Φ0] using phi_dev_joint (I := I) (M := M)
      g T (0 : SmoothCcTensor g 0 2) hdelta hdeltaZ
  have hCHT := operatorFieldApplication_fixed_jointContMDiffOn (I := I) (M := M)
    g (fun s => Φ s - Φ0) HT S hC
  have hCHLT := operatorFieldApplication_fixed_jointContMDiffOn (I := I) (M := M)
    g (fun s => Φ s - Φ0) HLT S hC
  have hRKInt : rhsDecomposition0Int (I := I) (M := M) g g_bg T
        hdelta_lt hdelta hdeltaZ + K0 =
      pathIntegralCoeffField (I := I) (M := M) g 2 2
        (fun s => R s + K0) S metricPerturbationPathDomain_isOpen hSI hRK := by
    change pathIntegralCoeffField (I := I) (M := M) g 2 2 R S
        metricPerturbationPathDomain_isOpen hSI hR + K0 = _
    simpa only [K0] using pathIntegralCoeffField_add_const
      (I := I) (M := M) g R K0 S metricPerturbationPathDomain_isOpen hSI hR hRK
  have hA0Int : operatorFieldApply (I := I) (M := M) g 2 2
        (rhsDecomposition0Int (I := I) (M := M) g g_bg T
          hdelta_lt hdelta hdeltaZ + K0) T =
      pathIntegralCoeffField (I := I) (M := M) g 0 2 A0 S
        metricPerturbationPathDomain_isOpen hSI (by
          simpa only [A0, operatorFieldComposition_zero_eq_operatorFieldApply] using hA0) := by
    rw [hRKInt]
    simpa only [A0, operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldApplication_pathIntegralCoeffField (I := I) (M := M) g
        (fun s => R s + K0) T S metricPerturbationPathDomain_isOpen hSI hRK
  have hZ0Int : operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt hdelta hdeltaZ
          ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps) T =
      pathIntegralCoeffField (I := I) (M := M) g 0 2 Z0 S
        metricPerturbationPathDomain_isOpen hSI (by
          simpa only [Z0, operatorFieldComposition_zero_eq_operatorFieldApply] using hZ0) := by
    simpa only [Z0, Q, S, operatorFieldComposition_zero_eq_operatorFieldApply] using
      ricciDeTurckTopOrderPathIntegralCoefficient_apply (I := I) (M := M) g T T T hdelta_lt hdelta hdeltaZ
        ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps
  have hCInt : rhsTopPathIntegral (I := I) (M := M) g T 0
        hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0 =
      pathIntegralCoeffField (I := I) (M := M) g 4 2
        (fun s => Φ s - Φ0) S metricPerturbationPathDomain_isOpen hSI hC := by
    have hΦlin := rhs_top_path_joint (I := I) (M := M)
      g T (0 : SmoothCcTensor g 0 2) hdelta hdeltaZ
    have hΦneg := covariantJetJoint_add (I := I) (M := M) g Φ (fun _ => -Φ0)
      (by simpa only [Φ] using hΦlin)
      (covariantJetJoint_const (I := I) (M := M) g (-Φ0))
    have hΦ := hΦlin
    have hΦneg' := hΦneg
    rw [linearizedRicciCovariantJetJointSmoothness] at hΦ hΦneg'
    unfold rhsTopPathIntegral
    simpa only [Φ, Φ0, S, sub_eq_add_neg] using
      pathIntegralCoeffField_add_const (I := I) (M := M)
        g Φ (-Φ0) S metricPerturbationPathDomain_isOpen hSI
          (by simpa only [Φ, S] using hΦ) (by simpa only [Φ, Φ0, S] using hΦneg')
  have hCHTInt : operatorFieldApply (I := I) (M := M) g 4 2
        (rhsTopPathIntegral (I := I) (M := M) g T 0
          hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0) HT =
      pathIntegralCoeffField (I := I) (M := M) g 0 2 CHT S
        metricPerturbationPathDomain_isOpen hSI (by
          simpa only [CHT, operatorFieldComposition_zero_eq_operatorFieldApply] using hCHT) := by
    rw [hCInt]
    simpa only [CHT, operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldApplication_pathIntegralCoeffField (I := I) (M := M) g
        (fun s => Φ s - Φ0) HT S metricPerturbationPathDomain_isOpen hSI hC
  have hCHLTInt : operatorFieldApply (I := I) (M := M) g 4 2
        (rhsTopPathIntegral (I := I) (M := M) g T 0
          hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0) HLT =
      pathIntegralCoeffField (I := I) (M := M) g 0 2 CHLT S
        metricPerturbationPathDomain_isOpen hSI (by
          simpa only [CHLT, operatorFieldComposition_zero_eq_operatorFieldApply] using hCHLT) := by
    rw [hCInt]
    simpa only [CHLT, operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldApplication_pathIntegralCoeffField (I := I) (M := M) g
        (fun s => Φ s - Φ0) HLT S metricPerturbationPathDomain_isOpen hSI hC
  have hpath := inner_centered_pathIntegral_data (I := I) (M := M)
    g V A0 Z0 CHT CHLT S metricPerturbationPathDomain_isOpen hSI
      (by simpa only [A0, operatorFieldComposition_zero_eq_operatorFieldApply] using hA0)
      (by simpa only [Z0, operatorFieldComposition_zero_eq_operatorFieldApply] using hZ0)
      (by simpa only [CHT, operatorFieldComposition_zero_eq_operatorFieldApply] using hCHT)
      (by simpa only [CHLT, operatorFieldComposition_zero_eq_operatorFieldApply] using hCHLT)
  rw [← hA0Int, ← hZ0Int, ← hCHTInt, ← hCHLTInt] at hpath
  have hcenter := lowerScaleZerothSecondOrderTerms_eq_centered_commutator_decomposition (I := I) (M := M)
    g g_bg T hTsymm hdelta_lt hdelta hdeltaZ
  dsimp only at hcenter
  have hInt :
      oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 2 2
              (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ) T) +
          (oneMinusConnLapSmooth (I := I) g 0 2
              (operatorFieldApply (I := I) (M := M) g 4 2
                (rhsTopPathIntegral (I := I) (M := M) g T 0
                  hdelta_lt hdelta hdelta_lt hdeltaZ) HT) -
            operatorFieldApply (I := I) (M := M) g 4 2
              (rhsTopPathIntegral (I := I) (M := M) g T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ) HLT) +
          operatorFieldApply (I := I) (M := M) g 2 2 K0 LT =
        oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 2 2
              (rhsDecomposition0Int (I := I) (M := M) g g_bg T
                hdelta_lt hdelta hdeltaZ + K0) T) +
          oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 2 2
              (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt hdelta hdeltaZ
                ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps) T) +
          oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2
              (rhsTopPathIntegral (I := I) (M := M) g T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0) HT) -
          operatorFieldApply (I := I) (M := M) g 4 2
            (rhsTopPathIntegral (I := I) (M := M) g T 0
              hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0) HLT := by
    rw [hcenter]
    module
  have hpoint : ∀ s : ℝ,
      (let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
       let R0s := rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s
       let Qs := fun U : SmoothCcTensor g 0 2 =>
         ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
           ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
       let Zs := operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) T
       let PairComms := oneMinusConnLapSmooth (I := I) g 0 2 Zs -
         operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T -
         operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT + Zs
       let Cs := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs - Φ0
       oneMinusConnLapSmooth (I := I) g 0 2
           (operatorFieldApply (I := I) (M := M) g 2 2 (R0s + K0) T) +
         PairComms +
         (oneMinusConnLapSmooth (I := I) g 0 2
             (operatorFieldApply (I := I) (M := M) g 4 2 Cs HT) -
           operatorFieldApply (I := I) (M := M) g 4 2 Cs HLT) - Zs) +
      (let Qs := fun U : SmoothCcTensor g 0 2 =>
         ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
           ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
       operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T +
         operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT) =
      oneMinusConnLapSmooth (I := I) g 0 2 (A0 s) +
        oneMinusConnLapSmooth (I := I) g 0 2 (Z0 s) +
        oneMinusConnLapSmooth (I := I) g 0 2 (CHT s) - CHLT s := by
    intro s
    dsimp only [A0, Z0, CHT, CHLT, R, K0, Q, Φ, Φ0]
    module
  refine ⟨?_, ?_⟩
  · calc
      Inner.inner ℝ V
        (oneMinusConnLapSmooth (I := I) g 0 2
              (operatorFieldApply (I := I) (M := M) g 2 2
                (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
                  hdelta_lt hdelta hdelta_lt hdeltaZ) T) +
            (oneMinusConnLapSmooth (I := I) g 0 2
                (operatorFieldApply (I := I) (M := M) g 4 2
                  (rhsTopPathIntegral (I := I) (M := M) g T 0
                    hdelta_lt hdelta hdelta_lt hdeltaZ) HT) -
              operatorFieldApply (I := I) (M := M) g 4 2
                (rhsTopPathIntegral (I := I) (M := M) g T 0
                  hdelta_lt hdelta hdelta_lt hdeltaZ) HLT) +
            operatorFieldApply (I := I) (M := M) g 2 2 K0 LT) =
        Inner.inner ℝ V
          (oneMinusConnLapSmooth (I := I) g 0 2
              (operatorFieldApply (I := I) (M := M) g 2 2
                (rhsDecomposition0Int (I := I) (M := M) g g_bg T
                  hdelta_lt hdelta hdeltaZ + K0) T) +
            oneMinusConnLapSmooth (I := I) g 0 2
              (operatorFieldApply (I := I) (M := M) g 2 2
                (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt
                  hdelta hdeltaZ ricciDecompositionQA ricciDecompositionQB
                    lieDecompositionQ lieDecompositionEps) T) +
            oneMinusConnLapSmooth (I := I) g 0 2
              (operatorFieldApply (I := I) (M := M) g 4 2
                (rhsTopPathIntegral (I := I) (M := M) g T 0
                  hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0) HT) -
            operatorFieldApply (I := I) (M := M) g 4 2
              (rhsTopPathIntegral (I := I) (M := M) g T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ - Φ0) HLT) :=
      congrArg (Inner.inner ℝ V) hInt
      _ = ∫ s in (0 : ℝ)..1, Inner.inner ℝ V
          (oneMinusConnLapSmooth (I := I) g 0 2 (A0 s) +
            oneMinusConnLapSmooth (I := I) g 0 2 (Z0 s) +
            oneMinusConnLapSmooth (I := I) g 0 2 (CHT s) - CHLT s) := hpath.1
      _ = _ := by
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        rw [hpoint s]
  · have hfun : (fun s : ℝ =>
        Inner.inner ℝ V
          ((let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
            let R0s := rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s
            let Qs := fun U : SmoothCcTensor g 0 2 =>
              ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
            let Zs := operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) T
            let PairComms := oneMinusConnLapSmooth (I := I) g 0 2 Zs -
              operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T -
              operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT + Zs
            let Cs := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs - Φ0
            oneMinusConnLapSmooth (I := I) g 0 2
                (operatorFieldApply (I := I) (M := M) g 2 2 (R0s + K0) T) +
              PairComms +
              (oneMinusConnLapSmooth (I := I) g 0 2
                  (operatorFieldApply (I := I) (M := M) g 4 2 Cs HT) -
                operatorFieldApply (I := I) (M := M) g 4 2 Cs HLT) - Zs) +
            (let Qs := fun U : SmoothCcTensor g 0 2 =>
              ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
             operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T +
               operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT))) =
      fun s : ℝ => Inner.inner ℝ V
        (oneMinusConnLapSmooth (I := I) g 0 2 (A0 s) +
          oneMinusConnLapSmooth (I := I) g 0 2 (Z0 s) +
          oneMinusConnLapSmooth (I := I) g 0 2 (CHT s) - CHLT s) := by
      funext s
      rw [hpoint s]
    rw [hfun]
    exact hpath.2

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/CenteredPathPairing.lean ======
