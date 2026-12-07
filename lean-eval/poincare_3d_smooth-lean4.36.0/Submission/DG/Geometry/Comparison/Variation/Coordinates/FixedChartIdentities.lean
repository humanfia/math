-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/BasisBracket.lean, DifferentialGeometry/Geometry/Comparison/Variation/Coordinates/FixedChartIdentities.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Geometry.Curvature.CurvatureOperator.Sections
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.Ricci
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Bundle.Frame
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.Constructions.SumProd
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Existence
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Curvature.Riemann.Defs
import Submission.DG.Geometry.Curvature.CurvatureOperator.Defs
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/BasisBracket.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma chartBasis_baseSet_eq_chartSource (x₀ : M) :
    (trivializationAt E (TangentSpace I) x₀).baseSet = (chartAt H x₀).source := by
  rfl

private lemma chartBasisVecFiber_symmL_apply (x₀ : M) (i : Fin (Module.finrank ℝ E)) (x : M) :
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x =
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := by
  rfl

private lemma chartBasisVecFiber_apply_of_mem {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x =
      (mfderiv[Set.range I] (extChartAt I x₀).symm (extChartAt I x₀ x))
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := by
  have hx_source : x ∈ (chartAt H x₀).source := by
    rwa [chartBasis_baseSet_eq_chartSource (I := I) x₀] at hx
  rw [chartBasisVecFiber_symmL_apply (I := I) x₀ i x]
  exact congrArg (fun L : E →L[ℝ] TangentSpace I x => L ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
    (TangentBundle.symmL_trivializationAt (I := I) (𝕜 := ℝ) hx_source)

private lemma chartBasisVecFiber_pullback_eq_const (x₀ : M) (i : Fin (Module.finrank ℝ E)) :
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i) (Set.range I)
      =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        fun _ : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i : E) := by
  have : IsManifold I (1 : WithTop ℕ∞) M :=
    IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
  simp only [VectorField.mpullbackWithin_apply]
  have hy_source : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hy
  have hy_base : (extChartAt I x₀).symm y ∈
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
    rwa [chartBasis_baseSet_eq_chartSource (I := I) x₀]
  rw [chartBasisVecFiber_apply_of_mem (I := I) hy_base i]
  rw [(extChartAt I x₀).right_inv hy]
  exact ContinuousLinearMap.IsInvertible.inverse_apply_self
    (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy)
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)

omit [FiniteDimensional ℝ E] in
private lemma lieBracketWithin_const_const {s : Set E} {x v w : E} :
    VectorField.lieBracketWithin ℝ (fun _ : E => v) (fun _ : E => w) s x = 0 := by
  simp [VectorField.lieBracketWithin]

theorem mlieBracket_chartBasisVec_self_eq_zero (x₀ : M)
    (j k : Fin (Module.finrank ℝ E)) :
    VectorField.mlieBracket I
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ k) x₀ = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  have hleft :
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j) (Set.range I)
        =ᶠ[𝓝[(extChartAt I x₀).symm ⁻¹' Set.univ ∩ Set.range I]
            (extChartAt I x₀ x₀)]
          fun _ : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j : E) := by
    simpa using chartBasisVecFiber_pullback_eq_const (I := I) x₀ j
  have hright :
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ k) (Set.range I)
        =ᶠ[𝓝[(extChartAt I x₀).symm ⁻¹' Set.univ ∩ Set.range I]
            (extChartAt I x₀ x₀)]
          fun _ : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k : E) := by
    simpa using chartBasisVecFiber_pullback_eq_const (I := I) x₀ k
  rw [Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_mem hleft hright (by simp)]
  rw [lieBracketWithin_const_const]
  exact ContinuousLinearMap.map_zero _

variable [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]


omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem exists_smooth_chartBasisExtension (x : M) :
    ∃ X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b,
      (∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (X i))) ∧
        (∀ᶠ b in 𝓝 x, ∀ i, X i b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i b) := by
  classical
  have hbase_open : IsOpen (trivializationAt E (TangentSpace I) x).baseSet :=
    (trivializationAt E (TangentSpace I) x).open_baseSet
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  have hs : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (T% (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i b))
        (trivializationAt E (TangentSpace I) x).baseSet := by
    intro i
    have h := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) x i
    change ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) x i)
      (trivializationAt E (TangentSpace I) x).baseSet
    exact h
  obtain ⟨s', hs'⟩ :=
    exists_contMDiffSection_eqOn_nhd (I := I) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      (s := fun i b => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i b) hs hbase_open hx_base
  refine ⟨fun i b => s' i b, fun i => (s' i).contMDiff, ?_⟩
  filter_upwards [hs'] with b hb i using hb i

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem LeviCivita_chartBasisVec_neighborhood_formula
    (g : SmoothRiemannianMetric I M) (x : M)
    {X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hX : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (X i)))
    (hXnhds : ∀ᶠ b in 𝓝 x, ∀ i, X i b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i b)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannOp (cov := LeviCivita (I := I) g) x
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) =
      (LeviCivita (I := I) g).toFun
          (DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X k)
            (X i)) x (X j x) -
        (LeviCivita (I := I) g).toFun
          (DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X j)
            (X i)) x (X k x) := by
  classical
  have hXx : ∀ i, X i x = (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i := by
    intro i
    have hb : ∀ i, X i x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x := hXnhds.self_of_nhds
    rw [hb i, chartBasisVecFiber_self (I := I) x i]
  have hsec : riemannOp (cov := LeviCivita (I := I) g) x
      ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)
      ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
      ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) =
      riemannSec (LeviCivita (I := I) g) (X j) (X k) (X i) x := by
    rw [show (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j = X j x from (hXx j).symm,
        show (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k = X k x from (hXx k).symm,
        show (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i = X i x from (hXx i).symm]
    exact riemannOp_apply_smooth (cov := LeviCivita (I := I) g) (hX j) (hX k) (hX i)
  rw [hsec, riemannSec_def]
  have hXj_eq : (X j) =ᶠ[𝓝 x] DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j := by
    filter_upwards [hXnhds] with b hb using hb j
  have hXk_eq : (X k) =ᶠ[𝓝 x] DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x k := by
    filter_upwards [hXnhds] with b hb using hb k
  have hbracket :
      VectorField.mlieBracket I (X j) (X k) x = 0 := by
    rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (I := I) hXj_eq hXk_eq]
    exact mlieBracket_chartBasisVec_self_eq_zero (I := I) x j k
  rw [hbracket]
  rw [ContinuousLinearMap.map_zero, sub_zero]

open DifferentialGeometry.Integral.DivergenceTheorem

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartE_section_repr_chartBasisVec_baseSet
    (x : M) (i : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    chartESectionRepr (I := I) x
        (fun y : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i y) b =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
  classical
  rw [chartE_section_repr_eq_trivToE]
  rw [show DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i b
        = trivFromE (I := I) x b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) from
      chartBasisVecFiber_symmL_apply (I := I) x i b]
  exact trivToE_trivFromE (I := I) x hb ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)

omit [InnerProductSpace ℝ E] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma LeviCivita_covApply_firstLayer_pointwise
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (i k : Fin (Module.finrank ℝ E))
    {Xi : Π b : M, TangentSpace I b} {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) x)
    (hXi_nhds : Xi =ᶠ[𝓝 b] (fun y : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i y))
    {vk : TangentSpace I b}
    (hvk : trivToE (I := I) x b vk = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) :
    (LeviCivita (I := I) g).toFun Xi b vk =
      trivFromE (I := I) x b
        (∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x k i m (extChartAt I x b) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m) := by
  classical
  have hbase : b ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hXi_at : MDiffAt (T% Xi) b := by
    have hcm := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) x i
    have hopen : IsOpen (trivializationAt E (TangentSpace I) x).baseSet :=
      (trivializationAt E (TangentSpace I) x).open_baseSet
    have hcb_at : MDiffAt (T% (fun y : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i y)) b :=
      ((hcm b hbase).contMDiffAt (hopen.mem_nhds hbase)).mdifferentiableAt (by simp)
    apply hcb_at.congr_of_eventuallyEq
    filter_upwards [hXi_nhds] with y hy
    change (TotalSpace.mk' E y (Xi y) : TangentBundle I M)
        = TotalSpace.mk' E y (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i y)
    rw [hy]
  rw [LeviCivita_chart_apply (I := I) g x hb hXi_at vk]
  rw [chartLeviCivita_apply (I := I) g x Xi hb vk]
  have hb_source_ext : b ∈ (extChartAt I x).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hfd0 :
      fderiv ℝ (chartESectionRepr (I := I) x Xi ∘ (extChartAt I x).symm)
          (extChartAt I x b) = 0 := by
    have hev : (chartESectionRepr (I := I) x Xi ∘ (extChartAt I x).symm)
        =ᶠ[𝓝 (extChartAt I x b)] (fun _ : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i : E)) := by
      obtain ⟨W', hW'_eq, hW'_open, hbW'⟩ := mem_nhds_iff.mp hXi_nhds
      set V : Set E :=
        (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹'
            ((trivializationAt E (TangentSpace I) x).baseSet ∩ W') with hV_def
      have hcont_symm : ContinuousOn (extChartAt I x).symm (extChartAt I x).target :=
        continuousOn_extChartAt_symm x
      have hV_open : IsOpen V :=
        hcont_symm.isOpen_inter_preimage (isOpen_extChartAt_target (I := I) x)
          ((trivializationAt E (TangentSpace I) x).open_baseSet.inter hW'_open)
      have hbtgt : extChartAt I x b ∈ (extChartAt I x).target :=
        (extChartAt I x).map_source hb_source_ext
      have hφV : extChartAt I x b ∈ V := by
        refine ⟨hbtgt, ?_⟩
        rw [Set.mem_preimage, (extChartAt I x).left_inv hb_source_ext]
        exact ⟨hbase, hbW'⟩
      filter_upwards [hV_open.mem_nhds hφV] with y hy
      obtain ⟨hy_target, hy_pre⟩ := hy
      rw [Set.mem_preimage] at hy_pre
      obtain ⟨hy_base, hy_W'⟩ := hy_pre
      simp only [Function.comp_apply, chartE_section_repr_eq_trivToE]
      rw [show Xi ((extChartAt I x).symm y) =
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i ((extChartAt I x).symm y) from
          hW'_eq hy_W']
      have := chartE_section_repr_chartBasisVec_baseSet (I := I) x i hy_base
      rw [chartE_section_repr_eq_trivToE] at this
      exact this
    rw [hev.fderiv_eq, fderiv_const_apply]
  rw [hfd0, zero_apply, zero_add]
  rw [show chartESectionRepr (I := I) x Xi b = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i from by
    rw [chartE_section_repr_eq_trivToE,
        show Xi b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i b from hXi_nhds.self_of_nhds]
    have := chartE_section_repr_chartBasisVec_baseSet (I := I) x i hbase
    rw [chartE_section_repr_eq_trivToE] at this
    exact this]
  congr 1
  rw [christoffelCorrection_apply (I := I) g x b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) vk, hvk]
  have hrepr_basis : ∀ (r s : Fin (Module.finrank ℝ E)),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r)) s =
        if r = s then (1 : ℝ) else 0 := by
    intro r s
    rw [Module.Basis.repr_self]
    by_cases h : r = s
    · subst h; simp
    · simp [h]
  rw [Finset.sum_eq_single k (fun p _ hp => ?_) (fun hk => ?_)]
  · rw [Finset.sum_eq_single i (fun q _ hq => ?_) (fun hi => ?_)]
    · rw [hrepr_basis k k, hrepr_basis i i, ite_eq_left rfl, ite_eq_left rfl]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [one_mul, one_mul]
    · refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [hrepr_basis i q, ite_eq_right (fun h => hq h.symm)]; simp
    · exact absurd (Finset.mem_univ i) hi
  · refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun r _ => ?_))
    rw [hrepr_basis k p, ite_eq_right (fun h => hp h.symm)]; simp
  · exact absurd (Finset.mem_univ k) hk

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma chartE_section_repr_covApply_eventuallyEq
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (i k : Fin (Module.finrank ℝ E))
    {X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hXnhds : ∀ᶠ b in 𝓝 x, ∀ p, X p b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p b) :
    (chartESectionRepr (I := I) x
        (DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X k) (X i)) ∘
          (extChartAt I x).symm)
      =ᶠ[𝓝 (extChartAt I x x)]
        (fun y : E =>
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x k i m y • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m) := by
  classical
  rw [Filter.eventually_iff_exists_mem] at hXnhds
  obtain ⟨W₀, hW₀_nhds, hW₀_eq⟩ := hXnhds
  obtain ⟨W, hWW₀, hW_open, hxW⟩ := mem_nhds_iff.mp hW₀_nhds
  have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) x) :=
    chartLeviCivitaGoodSet_isOpen (I := I) x
  set V : Set E :=
    (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (chartLeviCivitaGoodSet (I := I) x ∩ W) with hV_def
  have hcont_symm : ContinuousOn (extChartAt I x).symm (extChartAt I x).target :=
    continuousOn_extChartAt_symm x
  have hV_open : IsOpen V :=
    hcont_symm.isOpen_inter_preimage (isOpen_extChartAt_target (I := I) x)
      (hgood_open.inter hW_open)
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hxsrc_ext : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source]; exact mem_chart_source H x
  have hxtgt : extChartAt I x x ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc_ext
  have hφxV : extChartAt I x x ∈ V := by
    refine ⟨hxtgt, ?_⟩
    rw [Set.mem_preimage, (extChartAt I x).left_inv hxsrc_ext]
    exact ⟨hx_good, hxW⟩
  filter_upwards [hV_open.mem_nhds hφxV] with y hy
  obtain ⟨hy_target, hy_pre⟩ := hy
  rw [Set.mem_preimage] at hy_pre
  obtain ⟨hy_good, hy_W⟩ := hy_pre
  set b : M := (extChartAt I x).symm y with hb_def
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hy_good
  have hXp_nhds : ∀ p, X p =ᶠ[𝓝 b]
      (fun y' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p y') := by
    intro p
    filter_upwards [hW_open.mem_nhds hy_W] with b' hb'W using hW₀_eq _ (hWW₀ hb'W) p
  have hvk : trivToE (I := I) x b (X k b) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    rw [show X k b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x k b from (hXp_nhds k).self_of_nhds]
    have := chartE_section_repr_chartBasisVec_baseSet (I := I) x k hb_base
    rw [chartE_section_repr_eq_trivToE] at this
    exact this
  simp only [Function.comp_apply, chartE_section_repr_eq_trivToE,
    DifferentialGeometry.Geometry.Curvature.covApply_apply]
  rw [show (LeviCivita (I := I) g).toFun (X i) b (X k b) =
        trivFromE (I := I) x b
          (∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x k i m (extChartAt I x b) •
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m) from
      LeviCivita_covApply_firstLayer_pointwise (I := I) g x i k hy_good (hXp_nhds i) hvk]
  rw [trivToE_trivFromE (I := I) x hb_base]
  rw [hb_def, (extChartAt I x).right_inv hy_target]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_differentiableAt_self
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (k i m : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ (chartChristoffel (I := I) g x k i m) (extChartAt I x x) := by
  classical
  have hxsrc_ext : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source]; exact mem_chart_source H x
  have hxtgt : extChartAt I x x ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc_ext
  have hxint : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x hxtgt
  have hcd : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g x k i m)
      (interior (extChartAt I x).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g x k i m
  exact (hcd.differentiableOn (by norm_num)).differentiableAt
    (isOpen_interior.mem_nhds hxint)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_christoffelSum_apply
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    fderiv ℝ
        (fun y : E =>
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x k i m y • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)
        (extChartAt I x x) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
      ∑ m : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x k i m)
            (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m := by
  classical
  rw [fderiv_fun_sum (fun m _ =>
    (chartChristoffel_differentiableAt_self (I := I) g x k i m).smul_const
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m))]
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [fderiv_smul_const (chartChristoffel_differentiableAt_self (I := I) g x k i m)
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)]
  rw [ContinuousLinearMap.smulRight_apply]
  rfl

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma LeviCivita_covApply_secondLayer
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E))
    {X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hX : ∀ p, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (X p)))
    (hXnhds : ∀ᶠ b in 𝓝 x, ∀ p, X p b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p b) :
    (LeviCivita (I := I) g).toFun
        (DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X k) (X i)) x
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) =
      ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x k i l)
              (extChartAt I x x) +
            ∑ m : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g x j m l (extChartAt I x x) *
                chartChristoffel (I := I) g x k i m (extChartAt I x x)) •
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l := by
  classical
  set S : Π b : M, TangentSpace I b :=
    DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X k) (X i) with hS_def
  have hXi1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% (X i)) := by
    have h : ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) := by rw [ENat.coe_top_add_one]
    rw [h]; exact hX i
  have hS_at : MDiffAt (T% S) x :=
    DifferentialGeometry.Geometry.Curvature.covApply_mdifferentiableAt (cov := LeviCivita
      (I := I) g) (hX k) hXi1
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hxsrc_ext : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source]; exact mem_chart_source H x
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun m => chartChristoffel (I := I) g x k i m (extChartAt I x x) with hc_def
  have hrepr_sum : ∀ q : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (∑ m : Fin (Module.finrank ℝ E), c m • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)) q = c q := by
    intro q
    rw [map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q
      (fun m _ hm => by rw [Module.Basis.repr_self_apply, ite_eq_right hm, mul_zero])
      (fun hq => absurd (Finset.mem_univ q) hq)]
    rw [Module.Basis.repr_self_apply, ite_eq_left rfl, mul_one]
  rw [LeviCivita_chart_apply (I := I) g x hx_good hS_at
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)]
  rw [chartLeviCivita_apply (I := I) g x S hx_good
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)]
  have hev := chartE_section_repr_covApply_eventuallyEq (I := I) g x i k hXnhds
  rw [show trivToE (I := I) x x ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j by
    rw [trivToE_self_apply, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]]
  rw [hev.fderiv_eq, fderiv_christoffelSum_apply (I := I) g x i j k]
  have hSx_repr : chartESectionRepr (I := I) x S x =
      ∑ m : Fin (Module.finrank ℝ E), c m • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m := by
    have h0 := hev.self_of_nhds
    simp only [Function.comp_apply] at h0
    rw [(extChartAt I x).left_inv hxsrc_ext] at h0
    exact h0
  rw [hSx_repr]
  rw [christoffelCorrection_apply (I := I) g x x
    (∑ m : Fin (Module.finrank ℝ E), c m • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)]
  rw [show trivToE (I := I) x x ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j by
    rw [trivToE_self_apply, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]]
  have hrepr_ej : ∀ p : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) p = if j = p then (1 : ℝ) else 0 := by
    intro p; rw [Module.Basis.repr_self_apply]
  have hcorr :
      (∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ∑ r : Fin (Module.finrank ℝ E),
          (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) p *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                (∑ m : Fin (Module.finrank ℝ E), c m • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)) q *
              chartChristoffel (I := I) g x p q r (extChartAt I x x)) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r) =
        ∑ r : Fin (Module.finrank ℝ E),
          (∑ q : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x j q r (extChartAt I x x) * c q) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r := by
    rw [Finset.sum_eq_single j (fun p _ hp => ?_) (fun hj => ?_)]
    · rw [show (∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) j *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                  (∑ m : Fin (Module.finrank ℝ E), c m • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)) q *
                chartChristoffel (I := I) g x j q r (extChartAt I x x)) •
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r) =
          ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
            (c q * chartChristoffel (I := I) g x j q r (extChartAt I x x)) •
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r from ?_]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.sum_smul]
        refine congrArg (fun t => t • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r) ?_
        refine Finset.sum_congr rfl (fun q _ => ?_)
        ring
      · refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ => ?_))
        rw [hrepr_ej j, ite_eq_left rfl, hrepr_sum q, one_mul]
    · refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun r _ => ?_))
      rw [hrepr_ej p, ite_eq_right (fun h => hp h.symm), zero_mul, zero_mul, zero_smul]
    · exact absurd (Finset.mem_univ j) hj
  rw [hcorr]
  have hmerge :
      (∑ m : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x k i m)
            (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m) +
        (∑ r : Fin (Module.finrank ℝ E),
          (∑ q : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x j q r (extChartAt I x x) * c q) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r) =
      ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x k i l)
              (extChartAt I x x) +
            ∑ m : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g x j m l (extChartAt I x x) *
                chartChristoffel (I := I) g x k i m (extChartAt I x x)) •
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l := by
    simp only [hc_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [add_smul]
  rw [hmerge]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [(trivFromE (I := I) x x).map_smul]
  congr 1
  rw [trivFromE_self_apply, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply]

private lemma coord_sum_smul_basis
    {V ι : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι]
    {b : Module.Basis ι ℝ V} (c : ι → ℝ) (l : ι) :
    (b.repr (∑ l' : ι, c l' • b l')) l = c l := by
  classical
  rw [map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l
    (fun l' _ hl' => by rw [Module.Basis.repr_self_apply, ite_eq_right hl', mul_zero])
    (fun hl => absurd (Finset.mem_univ l) hl)]
  rw [Module.Basis.repr_self_apply, ite_eq_left rfl, mul_one]

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartRiemannBasisIdentity_LeviCivita [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M) :
    chartRiemannBasisIdentity (I := I) g x := by
  classical
  intro i j k l
  obtain ⟨X, hX, hXnhds⟩ := exists_smooth_chartBasisExtension (I := I) x
  have hXx : ∀ p, X p x = (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) p := by
    intro p
    rw [hXnhds.self_of_nhds p, chartBasisVecFiber_self (I := I) x p]
  have hvec :
      (LeviCivita (I := I) g).toFun
          (DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X k)
            (X i)) x (X j x) -
        (LeviCivita (I := I) g).toFun
          (DifferentialGeometry.Geometry.Curvature.covApply (LeviCivita (I := I) g) (X j)
            (X i)) x (X k x) =
      ∑ l' : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g x i j k l' (extChartAt I x x) •
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l' := by
    rw [hXx j, hXx k]
    rw [LeviCivita_covApply_secondLayer (I := I) g x i j k hX hXnhds]
    rw [LeviCivita_covApply_secondLayer (I := I) g x i k j hX hXnhds]
    refine Eq.trans (Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun l' : Fin (Module.finrank ℝ E) =>
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x k i l')
              (extChartAt I x x) +
            ∑ m : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g x j m l' (extChartAt I x x) *
                chartChristoffel (I := I) g x k i m (extChartAt I x x)) •
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l')
      (g := fun l' : Fin (Module.finrank ℝ E) =>
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g x j i l')
              (extChartAt I x x) +
            ∑ m : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g x k m l' (extChartAt I x x) *
                chartChristoffel (I := I) g x j i m (extChartAt I x x)) •
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l')).symm ?_
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    rw [← sub_smul]
    refine congrArg (fun t : ℝ => t • (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l') ?_
    rw [chartRiemannTensor_def]
    rw [show chartChristoffel (I := I) g x k i l' = chartChristoffel (I := I) g x i k l' from
      funext (fun y => chartChristoffel_symm (I := I) g x k i l' y)]
    rw [show chartChristoffel (I := I) g x j i l' = chartChristoffel (I := I) g x i j l' from
      funext (fun y => chartChristoffel_symm (I := I) g x j i l' y)]
    rw [show (∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x j m l' (extChartAt I x x) *
            chartChristoffel (I := I) g x k i m (extChartAt I x x)) =
        ∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x j m l' (extChartAt I x x) *
            chartChristoffel (I := I) g x i k m (extChartAt I x x) from
      Finset.sum_congr rfl (fun m _ => by
        rw [chartChristoffel_symm (I := I) g x k i m])]
    rw [show (∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x k m l' (extChartAt I x x) *
            chartChristoffel (I := I) g x j i m (extChartAt I x x)) =
        ∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x k m l' (extChartAt I x x) *
            chartChristoffel (I := I) g x i j m (extChartAt I x x) from
      Finset.sum_congr rfl (fun m _ => by
        rw [chartChristoffel_symm (I := I) g x j i m])]
    rw [Finset.sum_sub_distrib]
    ring
  rw [LeviCivita_chartBasisVec_neighborhood_formula (I := I) g x hX hXnhds i j k]
  rw [hvec]
  exact coord_sum_smul_basis (b := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x)
    (c := fun l' => chartRiemannTensor (I := I) g x i j k l' (extChartAt I x x)) l

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/BasisBracket.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Coordinates/FixedChartIdentities.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic

def IsSmoothVariation
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : ℝ → ℝ → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) (fun p : ℝ × ℝ => f p.1 p.2)

open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] in
def chartCoordCLM (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i |>.toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartCoordCLM_apply (i : Fin (Module.finrank ℝ E)) (v : E) :
    chartCoordCLM (E := E) i v = chartCoord (E := E) i v := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma hasDerivAt_chartCoord {P : ℝ → E} {P' : E} {s : ℝ} (hP : HasDerivAt P P' s)
    (i : Fin (Module.finrank ℝ E)) :
    HasDerivAt (fun u => chartCoord (E := E) i (P u)) (chartCoord (E := E) i P') s := by
  have h := (chartCoordCLM (E := E) i).hasFDerivAt.comp_hasDerivAt s hP
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

variable [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma partial_snd_apply_one (G : ℝ × ℝ → E) (u t : ℝ)
    (h : DifferentiableAt ℝ G (u, t)) :
    fderiv ℝ (fun v : ℝ => G (u, v)) t (1 : ℝ) = fderiv ℝ G (u, t) (0, 1) := by
  have hcomp : (fun v : ℝ => G (u, v)) = G ∘ (fun v : ℝ => (u, v)) := rfl
  have hincl : HasFDerivAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right u t
  have hG : HasFDerivAt G (fderiv ℝ G (u, t)) (u, t) := h.hasFDerivAt
  have hch := hG.comp t hincl
  rw [hcomp, hch.fderiv]
  simp [ContinuousLinearMap.inr]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma partial_fst_apply_one (G : ℝ × ℝ → E) (s v : ℝ)
    (h : DifferentiableAt ℝ G (s, v)) :
    fderiv ℝ (fun u : ℝ => G (u, v)) s (1 : ℝ) = fderiv ℝ G (s, v) (1, 0) := by
  have hcomp : (fun u : ℝ => G (u, v)) = G ∘ (fun u : ℝ => (u, v)) := rfl
  have hincl : HasFDerivAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s v
  have hG : HasFDerivAt G (fderiv ℝ G (s, v)) (s, v) := h.hasFDerivAt
  have hch := hG.comp s hincl
  rw [hcomp, hch.fderiv]
  simp [ContinuousLinearMap.inl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_jointFderiv_snd (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    deriv (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) s
      = fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1) := by
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hG.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hincl : HasFDerivAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s t
  have hcomp : HasFDerivAt (fun u : ℝ => fderiv ℝ G (u, t))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    hgdiff.hasFDerivAt.comp s hincl
  set L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ) with hL
  have hcomp2 : HasFDerivAt (fun u : ℝ => L (fderiv ℝ G (u, t)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) s :=
    L.hasFDerivAt.comp s hcomp
  have hderiv : HasDerivAt (fun u : ℝ => L (fderiv ℝ G (u, t)))
      ((L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 1) s :=
    hcomp2.hasDerivAt
  have heq : (fun u : ℝ => L (fderiv ℝ G (u, t))) =
      (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) := rfl
  rw [heq] at hderiv
  rw [hderiv.deriv]
  simp [hL, ContinuousLinearMap.inl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_jointFderiv_fst (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    deriv (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) t
      = fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) := by
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hG.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hincl : HasFDerivAt (fun v : ℝ => (s, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right s t
  have hcomp : HasFDerivAt (fun v : ℝ => fderiv ℝ G (s, v))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hgdiff.hasFDerivAt.comp t hincl
  set L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ) with hL
  have hcomp2 : HasFDerivAt (fun v : ℝ => L (fderiv ℝ G (s, v)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) t :=
    L.hasFDerivAt.comp t hcomp
  have hderiv : HasDerivAt (fun v : ℝ => L (fderiv ℝ G (s, v)))
      ((L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1) t :=
    hcomp2.hasDerivAt
  have heq : (fun v : ℝ => L (fderiv ℝ G (s, v))) =
      (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) := rfl
  rw [heq] at hderiv
  rw [hderiv.deriv]
  simp [hL, ContinuousLinearMap.inr]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eventually_diff_along_fst (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    ∀ᶠ u in nhds s, DifferentiableAt ℝ G (u, t) := by
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hG.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have hcont : Continuous (fun u : ℝ => (u, t)) := by continuity
  have h2 : Filter.Tendsto (fun u : ℝ => (u, t)) (nhds s) (nhds (s, t)) := by
    change ContinuousAt (fun u : ℝ => (u, t)) s
    exact hcont.continuousAt
  exact h2.eventually hdiffG

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eventually_diff_along_snd (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    ∀ᶠ v in nhds t, DifferentiableAt ℝ G (s, v) := by
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hG.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have hcont : Continuous (fun v : ℝ => (s, v)) := by continuity
  have h2 : Filter.Tendsto (fun v : ℝ => (s, v)) (nhds t) (nhds (s, t)) := by
    change ContinuousAt (fun v : ℝ => (s, v)) t
    exact hcont.continuousAt
  exact h2.eventually hdiffG

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_partialFderiv_snd (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    deriv (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (1, 0) (0, 1) := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hev : (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ))
      =ᶠ[nhds s] (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) := by
    filter_upwards [eventually_diff_along_fst G s t hF] with u hu
    have hFv : (fun v : ℝ => F u v) = (fun v : ℝ => G (u, v)) := rfl
    rw [hFv]; exact partial_snd_apply_one G u t hu
  rw [hev.deriv_eq]
  exact deriv_jointFderiv_snd G s t hF

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_partialFderiv_fst (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    deriv (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (0, 1) (1, 0) := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hev : (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ))
      =ᶠ[nhds t] (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) := by
    filter_upwards [eventually_diff_along_snd G s t hF] with v hv
    have hFu : (fun u : ℝ => F u v) = (fun u : ℝ => G (u, v)) := rfl
    rw [hFu]; exact partial_fst_apply_one G s v hv
  rw [hev.deriv_eq]
  exact deriv_jointFderiv_fst G s t hF

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma mixed_partialFderiv_comm (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    deriv (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
      = deriv (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t := by
  rw [deriv_partialFderiv_snd F s t hF, deriv_partialFderiv_fst F s t hF]
  have hsymm : IsSymmSndFDerivAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) := by
    refine ContDiffAt.isSymmSndFDerivAt hF ?_
    rw [minSmoothness_of_isRCLikeNormedField]
  exact hsymm (1, 0) (0, 1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartPulled_contDiffAt
    (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f) (s t : ℝ) :
    ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) := by
  have hext : ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I (f s t)) (f s t) :=
    (contMDiffAt_extChartAt (I := I) (x := f s t)).of_le (by exact_mod_cast le_top)
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (8 : ℕ)
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) :=
    hext.comp (s, t) hf.contMDiffAt
  have key : ContDiffAt ℝ (8 : ℕ)
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp
  exact key.of_le (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8))

omit [InnerProductSpace ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem commute_ds_dt_fixed_chart_C2
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (s t : ℝ)
    (hF2 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t)) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t)
      (fun u : ℝ => fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f u v)) t (1 : ℝ)) s
    = chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v)
      (fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u v)) s (1 : ℝ)) t := by
  classical
  set α : M := f s t with hα
  set F : ℝ → ℝ → E := fun u v => extChartAt I α (f u v) with hF_def
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def]
  have hsec :
      deriv (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
        = deriv (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t :=
    mixed_partialFderiv_comm F s t hF2
  have hcurveL : chartCurve (I := I) α (fun u : ℝ => f u t) s = F s t := rfl
  have hcurveR : chartCurve (I := I) α (fun v : ℝ => f s v) t = F s t := rfl
  have hXL : (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
      = fderiv ℝ (fun v : ℝ => F s v) t (1 : ℝ) := rfl
  have hXR : (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t
      = fderiv ℝ (fun u : ℝ => F u t) s (1 : ℝ) := rfl
  have hvelL : deriv (chartCurve (I := I) α (fun u : ℝ => f u t)) s
      = fderiv ℝ (fun u : ℝ => F u t) s (1 : ℝ) := by
    rw [← fderiv_apply_one_eq_deriv]; rfl
  have hvelR : deriv (chartCurve (I := I) α (fun v : ℝ => f s v)) t
      = fderiv ℝ (fun v : ℝ => F s v) t (1 : ℝ) := by
    rw [← fderiv_apply_one_eq_deriv]; rfl
  have hChristoffel :
      chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α (fun u : ℝ => f u t)) s)
          ((fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s)
          (chartCurve (I := I) α (fun u : ℝ => f u t) s)
        = chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α (fun v : ℝ => f s v)) t)
          ((fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t)
          (chartCurve (I := I) α (fun v : ℝ => f s v) t) := by
    rw [hvelL, hcurveL, hXL, hvelR, hcurveR, hXR]
    exact chartChristoffelContraction_symm (I := I) g α
      (fderiv ℝ (fun u : ℝ => F u t) s (1 : ℝ))
      (fderiv ℝ (fun v : ℝ => F s v) t (1 : ℝ)) (F s t)
  rw [hsec, hChristoffel]

omit [InnerProductSpace ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem commute_ds_dt_fixed_chart
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f)
    (s t : ℝ) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t)
      (fun u : ℝ => fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f u v)) t (1 : ℝ)) s
    = chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v)
      (fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u v)) s (1 : ℝ)) t :=
  commute_ds_dt_fixed_chart_C2 (I := I) g f s t
    (chartPulled_contDiffAt (I := I) f hf s t)

section FixedChartCurvatureHelpers
open DifferentialGeometry.Integral.DivergenceTheorem

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma hasDerivAt_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (α : M)
    {P Q R : ℝ → E} {P' Q' R' : E} {s : ℝ}
    (hP : HasDerivAt P P' s) (hQ : HasDerivAt Q Q' s) (hR : HasDerivAt R R' s)
    (hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) (R s)) :
    HasDerivAt (fun u => chartChristoffelContraction (I := I) g α (P u) (Q u) (R u))
      (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (chartChristoffel (I := I) g α i j k) (R s) R') *
              chartCoord (E := E) i (P s) * chartCoord (E := E) j (Q s)
            + chartChristoffel (I := I) g α i j k (R s) *
              chartCoord (E := E) i P' * chartCoord (E := E) j (Q s)
            + chartChristoffel (I := I) g α i j k (R s) *
              chartCoord (E := E) i (P s) * chartCoord (E := E) j Q')) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k) s := by
  classical
  have hfun : (fun u => chartChristoffelContraction (I := I) g α (P u) (Q u) (R u))
      = fun u => ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g α i j k (R u) *
              chartCoord (E := E) i (P u) * chartCoord (E := E) j (Q u)) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k := by
    funext u; rw [chartChristoffelContraction_def]
  rw [hfun]
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.smul_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hΓc : HasDerivAt (fun u => chartChristoffel (I := I) g α i j k (R u))
      (fderiv ℝ (chartChristoffel (I := I) g α i j k) (R s) R') s := by
    have h := (hΓ i j k).hasFDerivAt.comp_hasDerivAt s hR
    exact h
  have hPi : HasDerivAt (fun u => chartCoord (E := E) i (P u)) (chartCoord (E := E) i P') s :=
    hasDerivAt_chartCoord hP i
  have hQj : HasDerivAt (fun u => chartCoord (E := E) j (Q u)) (chartCoord (E := E) j Q') s :=
    hasDerivAt_chartCoord hQ j
  have h12 := hΓc.mul hPi
  have h123 := h12.mul hQj
  have hval :
      (fderiv ℝ (chartChristoffel (I := I) g α i j k) (R s) R') *
            chartCoord (E := E) i (P s) * chartCoord (E := E) j (Q s)
          + chartChristoffel (I := I) g α i j k (R s) *
            chartCoord (E := E) i P' * chartCoord (E := E) j (Q s)
          + chartChristoffel (I := I) g α i j k (R s) *
            chartCoord (E := E) i (P s) * chartCoord (E := E) j Q'
        = ((fderiv ℝ (chartChristoffel (I := I) g α i j k) (R s) R') *
              chartCoord (E := E) i (P s)
            + chartChristoffel (I := I) g α i j k (R s) * chartCoord (E := E) i P') *
            chartCoord (E := E) j (Q s)
          + chartChristoffel (I := I) g α i j k (R s) * chartCoord (E := E) i (P s) *
            chartCoord (E := E) j Q' := by ring
  rw [hval]
  exact h123

end FixedChartCurvatureHelpers

namespace TwoParameterDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma partial_snd_apply_one (G : ℝ × ℝ → E) (u t : ℝ)
    (h : DifferentiableAt ℝ G (u, t)) :
    fderiv ℝ (fun v : ℝ => G (u, v)) t (1 : ℝ) = fderiv ℝ G (u, t) (0, 1) := by
  have hcomp : (fun v : ℝ => G (u, v)) = G ∘ (fun v : ℝ => (u, v)) := rfl
  have hincl : HasFDerivAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right u t
  have hG : HasFDerivAt G (fderiv ℝ G (u, t)) (u, t) := h.hasFDerivAt
  have hch := hG.comp t hincl
  rw [hcomp, hch.fderiv]; simp [ContinuousLinearMap.inr]

lemma partial_fst_apply_one (G : ℝ × ℝ → E) (s v : ℝ)
    (h : DifferentiableAt ℝ G (s, v)) :
    fderiv ℝ (fun u : ℝ => G (u, v)) s (1 : ℝ) = fderiv ℝ G (s, v) (1, 0) := by
  have hcomp : (fun u : ℝ => G (u, v)) = G ∘ (fun u : ℝ => (u, v)) := rfl
  have hincl : HasFDerivAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s v
  have hG : HasFDerivAt G (fderiv ℝ G (s, v)) (s, v) := h.hasFDerivAt
  have hch := hG.comp s hincl
  rw [hcomp, hch.fderiv]; simp [ContinuousLinearMap.inl]

lemma hasDerivAt_partial_snd (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (1, 0) (0, 1)) s := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hF.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hincl : HasFDerivAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s t
  have hcomp : HasFDerivAt (fun u : ℝ => fderiv ℝ G (u, t))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    hgdiff.hasFDerivAt.comp s hincl
  set L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ) with hL
  have hcomp2 : HasFDerivAt (fun u : ℝ => L (fderiv ℝ G (u, t)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) s :=
    L.hasFDerivAt.comp s hcomp
  have hbase : HasDerivAt (fun u : ℝ => fderiv ℝ G (u, t) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1)) s := by
    have := hcomp2.hasDerivAt
    simpa [hL, ContinuousLinearMap.inl] using this
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hF.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have hcont : Continuous (fun u : ℝ => (u, t)) := by continuity
  have htend : Filter.Tendsto (fun u : ℝ => (u, t)) (nhds s) (nhds (s, t)) := by
    change ContinuousAt (fun u : ℝ => (u, t)) s
    exact hcont.continuousAt
  have hev : (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ))
      =ᶠ[nhds s] (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) := by
    filter_upwards [htend.eventually hdiffG] with u hu
    have hFv : (fun v : ℝ => F u v) = (fun v : ℝ => G (u, v)) := rfl
    rw [hFv]; exact partial_snd_apply_one G u t hu
  exact hbase.congr_of_eventuallyEq hev

lemma hasDerivAt_slice_fst (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun u : ℝ => F u t)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) (1, 0)) s := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hincl : HasFDerivAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s t
  have hGd : HasFDerivAt G (fderiv ℝ G (s, t)) (s, t) := hF.hasFDerivAt
  have hcomp : HasFDerivAt (G ∘ fun u : ℝ => (u, t))
      ((fderiv ℝ G (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    hGd.comp s hincl
  have := hcomp.hasDerivAt
  have hFeq : (fun u : ℝ => F u t) = (fun u : ℝ => G (u, t)) := rfl
  rw [hFeq]
  refine (this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  simp [ContinuousLinearMap.inl]

lemma hasDerivAt_slice_snd (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun v : ℝ => F s v)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) (0, 1)) t := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hincl : HasFDerivAt (fun v : ℝ => (s, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right s t
  have hGd : HasFDerivAt G (fderiv ℝ G (s, t)) (s, t) := hF.hasFDerivAt
  have hcomp : HasFDerivAt (G ∘ fun v : ℝ => (s, v))
      ((fderiv ℝ G (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hGd.comp t hincl
  have := hcomp.hasDerivAt
  have hFeq : (fun v : ℝ => F s v) = (fun v : ℝ => G (s, v)) := rfl
  rw [hFeq]
  refine (this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  simp [ContinuousLinearMap.inr]

lemma hasDerivAt_partial_fst (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (0, 1) (1, 0)) t := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hF.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hincl : HasFDerivAt (fun v : ℝ => (s, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right s t
  have hcomp : HasFDerivAt (fun v : ℝ => fderiv ℝ G (s, v))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hgdiff.hasFDerivAt.comp t hincl
  set L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ) with hL
  have hcomp2 : HasFDerivAt (fun v : ℝ => L (fderiv ℝ G (s, v)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) t :=
    L.hasFDerivAt.comp t hcomp
  have hbase : HasDerivAt (fun v : ℝ => fderiv ℝ G (s, v) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0)) t := by
    have := hcomp2.hasDerivAt
    simpa [hL, ContinuousLinearMap.inr] using this
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hF.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have hcont : Continuous (fun v : ℝ => (s, v)) := by continuity
  have htend : Filter.Tendsto (fun v : ℝ => (s, v)) (nhds t) (nhds (s, t)) := by
    change ContinuousAt (fun v : ℝ => (s, v)) t
    exact hcont.continuousAt
  have hev : (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ))
      =ᶠ[nhds t] (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) := by
    filter_upwards [htend.eventually hdiffG] with v hv
    have hFu : (fun u : ℝ => F u v) = (fun u : ℝ => G (u, v)) := rfl
    rw [hFu]
    have hcomp' : (fun u : ℝ => G (u, v)) = G ∘ (fun u : ℝ => (u, v)) := rfl
    have hincl' : HasFDerivAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      hasFDerivAt_prodMk_left s v
    have hGd : HasFDerivAt G (fderiv ℝ G (s, v)) (s, v) := hv.hasFDerivAt
    have hch := hGd.comp s hincl'
    rw [hcomp', hch.fderiv]; simp [ContinuousLinearMap.inl]
  exact hbase.congr_of_eventuallyEq hev

end TwoParameterDerivative

namespace ChristoffelRegularity
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma chartChristoffel_differentiableAt_self
    (g : SmoothRiemannianMetric I M) (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) (extChartAt I α α) := by
  have hx_target : extChartAt I α α ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source (mem_extChartAt_source (I := I) α)
  have hx_int : extChartAt I α α ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  have hcd : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
      (interior (extChartAt I α).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g α i j k
  have hat : ContDiffAt ℝ ∞ (chartChristoffel (I := I) g α i j k) (extChartAt I α α) :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hx_int)
  exact hat.differentiableAt (by decide)

end ChristoffelRegularity

namespace TwoParameterCovariantDerivative
open DifferentialGeometry.Integral.DivergenceTheorem
open TwoParameterDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma innerW_eq (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (t : ℝ) :
    (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v) (fun v : ℝ => Y u v) t)
      = fun u => fderiv ℝ (fun v : ℝ => Y u v) t (1 : ℝ)
          + chartChristoffelContraction (I := I) g α
              (fderiv ℝ (fun v : ℝ => extChartAt I α (f u v)) t (1 : ℝ))
              (Y u t)
              (extChartAt I α (f u t)) := by
  funext u
  rw [chartCovDerivAlong_def]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma hasDerivAt_innerW
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t))
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t))
    (hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))) :
    HasDerivAt
      (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v) (fun v : ℝ => Y u v) t)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (1, 0) (0, 1)
        + (∑ k : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ((fderiv ℝ (chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))
                    (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (1, 0))) *
                  chartCoord (E := E) i (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ))
                  * chartCoord (E := E) j (Y s t)
                + chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i
                    (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (1, 0)
                      (0, 1))
                  * chartCoord (E := E) j (Y s t)
                + chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ))
                  * chartCoord (E := E) j (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0)))) •
              DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) s := by
  rw [innerW_eq]
  have hterm1 : HasDerivAt (fun u => fderiv ℝ (fun v : ℝ => Y u v) t (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (1, 0) (0, 1)) s :=
    hasDerivAt_partial_snd Y s t hY
  have hP : HasDerivAt (fun u => fderiv ℝ (fun v : ℝ => extChartAt I α (f u v)) t (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (1, 0) (0, 1)) s :=
    hasDerivAt_partial_snd (fun u v => extChartAt I α (f u v)) s t hF
  have hQ : HasDerivAt (fun u => Y u t)
      (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0)) s :=
    hasDerivAt_slice_fst Y s t (hY.differentiableAt two_ne_zero)
  have hR : HasDerivAt (fun u => extChartAt I α (f u t))
      (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (1, 0)) s :=
    hasDerivAt_slice_fst (fun u v => extChartAt I α (f u v)) s t (hF.differentiableAt two_ne_zero)
  have hRs : (fun u => extChartAt I α (f u t)) s = extChartAt I α (f s t) := rfl
  have hΓ' : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) ((fun u => extChartAt I α (f u t)) s)
        := hΓ
  have hterm2 := hasDerivAt_chartChristoffelContraction (I := I) g α hP hQ hR hΓ'
  exact hterm1.add hterm2

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma nabla_s_nabla_t_eq
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ) :
    chartCovDerivAlong (I := I) g α (fun u : ℝ => f u t)
        (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v) (fun v : ℝ => Y u v) t) s
      = deriv (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v)
              (fun v : ℝ => Y u v) t) s
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ))
            (chartCovDerivAlong (I := I) g α (fun v : ℝ => f s v) (fun v : ℝ => Y s v) t)
            (extChartAt I α (f s t)) := by
  rw [chartCovDerivAlong_def]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma hasDerivAt_innerW_snd
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t))
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t))
    (hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))) :
    HasDerivAt
      (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v) (fun u : ℝ => Y u v) s)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0)
        + (∑ k : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ((fderiv ℝ (chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))
                    (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (0, 1))) *
                  chartCoord (E := E) i (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ))
                  * chartCoord (E := E) j (Y s t)
                + chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i
                    (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (0, 1)
                      (1, 0))
                  * chartCoord (E := E) j (Y s t)
                + chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ))
                  * chartCoord (E := E) j (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1)))) •
              DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) t := by
  have hinnerW_eq : (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v)
        (fun u : ℝ => Y u v) s)
      = fun v => fderiv ℝ (fun u : ℝ => Y u v) s (1 : ℝ)
          + chartChristoffelContraction (I := I) g α
              (fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) s (1 : ℝ))
              (Y s v)
              (extChartAt I α (f s v)) := by
    funext v; rw [chartCovDerivAlong_def]; rfl
  rw [hinnerW_eq]
  have hterm1 : HasDerivAt (fun v => fderiv ℝ (fun u : ℝ => Y u v) s (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0)) t :=
    TwoParameterDerivative.hasDerivAt_partial_fst Y s t hY
  have hP : HasDerivAt (fun v => fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) s (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (0, 1) (1, 0)) t :=
    TwoParameterDerivative.hasDerivAt_partial_fst (fun u v => extChartAt I α (f u v)) s t hF
  have hQ : HasDerivAt (fun v => Y s v)
      (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1)) t :=
    TwoParameterDerivative.hasDerivAt_slice_snd Y s t (hY.differentiableAt two_ne_zero)
  have hR : HasDerivAt (fun v => extChartAt I α (f s v))
      (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (0, 1)) t :=
    TwoParameterDerivative.hasDerivAt_slice_snd (fun u v => extChartAt I α (f u v)) s t
      (hF.differentiableAt two_ne_zero)
  have hΓ' : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) ((fun v => extChartAt I α (f s v)) t)
        := hΓ
  have hterm2 := hasDerivAt_chartChristoffelContraction (I := I) g α hP hQ hR hΓ'
  exact hterm1.add hterm2

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma nabla_t_nabla_s_eq
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ) :
    chartCovDerivAlong (I := I) g α (fun v : ℝ => f s v)
        (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v) (fun u : ℝ => Y u v) s) t
      = deriv (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v)
              (fun u : ℝ => Y u v) s) t
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ))
            (chartCovDerivAlong (I := I) g α (fun u : ℝ => f u t) (fun u : ℝ => Y u t) s)
            (extChartAt I α (f s t)) := by
  rw [chartCovDerivAlong_def]; rfl

end TwoParameterCovariantDerivative

namespace ChartCoordinateExpansion
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma fderiv_eq_sum_partialDeriv (u : E → ℝ) (y v : E) :
    fderiv ℝ u y v =
      ∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k v * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k u y := by
  classical
  have hv : v = ∑ k : Fin (Module.finrank ℝ E),
      chartCoord (E := E) k v • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, smul_eq_mul]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartCoord_basis (b s : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) s (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E b) = if b = s then 1 else 0 := by
  rw [chartCoord]; exact (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply b s

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartCoord_sum_smul_basis (c : Fin (Module.finrank ℝ E) → ℝ)
    (s : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) s (∑ m, c m • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) = c s := by
  classical
  rw [← chartCoordCLM_apply, map_sum]
  rw [Finset.sum_eq_single s]
  · rw [map_smul, chartCoordCLM_apply, chartCoord_basis, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [map_smul, chartCoordCLM_apply, chartCoord_basis, ite_eq_right hb, smul_eq_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

end ChartCoordinateExpansion

namespace CurvatureCoordinateExpansion
open DifferentialGeometry.Integral.DivergenceTheorem

open ChartCoordinateExpansion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma chartCoord_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (x : M) (v w y : E) (l : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) l (chartChristoffelContraction (I := I) g x v w y)
      = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x i j l y *
            chartCoord (E := E) i v * chartCoord (E := E) j w := by
  classical
  rw [chartChristoffelContraction_def]
  rw [ChartCoordinateExpansion.chartCoord_sum_smul_basis (E := E)
      (fun l => ∑ i, ∑ j, chartChristoffel (I := I) g x i j l y *
        chartCoord (E := E) i v * chartCoord (E := E) j w) l]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma partialDeriv_chartChristoffel_symm
    (g : SmoothRiemannianMetric I M) (x : M) (i j l d : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g x i j l) y
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g x j i l) y := by
  have hfun : chartChristoffel (I := I) g x i j l = chartChristoffel (I := I) g x j i l := by
    funext y'; exact chartChristoffel_symm (I := I) g x i j l y'
  rw [hfun]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma curvPart_eq_chartRiemannCLM
    (g : SmoothRiemannianMetric I M) (x : M) (D₁ D₂ Yv : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (chartChristoffel (I := I) g x i j k) (extChartAt I x x) D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv
            - (fderiv ℝ (chartChristoffel (I := I) g x i j k) (extChartAt I x x) D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
      + (chartChristoffelContraction (I := I) g x D₁
            (chartChristoffelContraction (I := I) g x D₂ Yv (extChartAt I x x))
            (extChartAt I x x)
          - chartChristoffelContraction (I := I) g x D₂
            (chartChristoffelContraction (I := I) g x D₁ Yv (extChartAt I x x))
            (extChartAt I x x))
      = DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x
          (chartRiemannCLM (I := I) g x
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm D₁)
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm D₂)
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm Yv)) := by
  classical
  set y₀ : E := extChartAt I x x with hy₀
  set d₁ : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i D₁ with hd₁
  set d₂ : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i D₂ with hd₂
  set yc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i Yv with hyc
  have hfd₁ : ∀ i j k, fderiv ℝ (chartChristoffel (I := I) g x i j k) y₀ D₁
      = ∑ d, d₁ d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g x i j k) y₀ :=
    fun i j k => ChartCoordinateExpansion.fderiv_eq_sum_partialDeriv _ y₀ D₁
  have hfd₂ : ∀ i j k, fderiv ℝ (chartChristoffel (I := I) g x i j k) y₀ D₂
      = ∑ d, d₂ d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g x i j k) y₀ :=
    fun i j k => ChartCoordinateExpansion.fderiv_eq_sum_partialDeriv _ y₀ D₂
  have hAA₁ : chartChristoffelContraction (I := I) g x D₁
        (chartChristoffelContraction (I := I) g x D₂ Yv y₀) y₀
      = ∑ l, (∑ i, ∑ j, chartChristoffel (I := I) g x i j l y₀ * d₁ i *
          (∑ p, ∑ q, chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l := by
    rw [chartChristoffelContraction_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show chartCoord (E := E) j
          (chartChristoffelContraction (I := I) g x D₂ Yv y₀)
        = ∑ p, ∑ q, chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q from
      chartCoord_chartChristoffelContraction (I := I) g x D₂ Yv y₀ j]
  have hAA₂ : chartChristoffelContraction (I := I) g x D₂
        (chartChristoffelContraction (I := I) g x D₁ Yv y₀) y₀
      = ∑ l, (∑ i, ∑ j, chartChristoffel (I := I) g x i j l y₀ * d₂ i *
          (∑ p, ∑ q, chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l := by
    rw [chartChristoffelContraction_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show chartCoord (E := E) j
          (chartChristoffelContraction (I := I) g x D₁ Yv y₀)
        = ∑ p, ∑ q, chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q from
      chartCoord_chartChristoffelContraction (I := I) g x D₁ Yv y₀ j]
  have hRHS : DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x
        (chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm D₁)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm D₂)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm Yv))
      = ∑ l, (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
          chartRiemannTensor (I := I) g x i j k l y₀) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l := by
    rw [chart_riemann_clm_model_apply]
    rw [show (∑ i, ∑ j, ∑ k, ∑ l,
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l : E))
          = ∑ i, ∑ j, ∑ l, ∑ k,
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l : E) from by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]]
    rw [show (∑ i, ∑ j, ∑ l, ∑ k,
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l : E))
          = ∑ i, ∑ l, ∑ j, ∑ k,
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l : E) from by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  rw [hAA₁, hAA₂, hRHS]
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sub_smul, ← add_smul]
  congr 1
  have hR_split : (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
        chartRiemannTensor (I := I) g x i j k l y₀)
      = (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x i k l) y₀
              - DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g x i j l) y₀))
        + (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
            (∑ m, (chartChristoffel (I := I) g x j m l y₀ *
                  chartChristoffel (I := I) g x i k m y₀
                - chartChristoffel (I := I) g x k m l y₀ *
                  chartChristoffel (I := I) g x i j m y₀))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chartRiemannTensor_def]; ring
  rw [hR_split]
  congr 1
  · have hLHS : (∑ i, ∑ j,
          ((fderiv ℝ (chartChristoffel (I := I) g x i j l) y₀ D₁) * d₂ i * yc j
            - (fderiv ℝ (chartChristoffel (I := I) g x i j l) y₀ D₂) * d₁ i * yc j))
        = (∑ i, ∑ j, ∑ d,
            d₁ d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g x i j l) y₀ * d₂ i * yc j)
          - (∑ i, ∑ j, ∑ d,
            d₂ d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffel (I := I) g x i j l) y₀ * d₁ i * yc
              j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hfd₁ i j l, hfd₂ i j l, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hLHS]
    have hRHS' : (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x i k l) y₀
            - DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g x i j l) y₀))
        = (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g x i k l) y₀)
          - (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g x i j l) y₀) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hRHS']
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_chartChristoffel_symm (I := I) g x i j l d]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [partialDeriv_chartChristoffel_symm (I := I) g x i j l d]
      ring
  · have hAA1c : (∑ i, ∑ j, chartChristoffel (I := I) g x i j l y₀ * d₁ i *
            (∑ p, ∑ q, chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q))
        = ∑ i, ∑ j, ∑ p, ∑ q,
            chartChristoffel (I := I) g x i j l y₀ * d₁ i *
              chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hAA2c : (∑ i, ∑ j, chartChristoffel (I := I) g x i j l y₀ * d₂ i *
            (∑ p, ∑ q, chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q))
        = ∑ i, ∑ j, ∑ p, ∑ q,
            chartChristoffel (I := I) g x i j l y₀ * d₂ i *
              chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hAA1c, hAA2c]
    have hBsplit : (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
          (∑ m, (chartChristoffel (I := I) g x j m l y₀ *
                chartChristoffel (I := I) g x i k m y₀
              - chartChristoffel (I := I) g x k m l y₀ *
                chartChristoffel (I := I) g x i j m y₀)))
        = (∑ i, ∑ j, ∑ k, ∑ m, yc i * d₁ j * d₂ k *
              (chartChristoffel (I := I) g x j m l y₀ *
                chartChristoffel (I := I) g x i k m y₀))
          - (∑ i, ∑ j, ∑ k, ∑ m, yc i * d₁ j * d₂ k *
              (chartChristoffel (I := I) g x k m l y₀ *
                chartChristoffel (I := I) g x i j m y₀)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hBsplit]
    have hcollapse : ∀ F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
        (∑ a, ∑ b, ∑ c, ∑ d, F a b c d)
          = ∑ w : (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ×
              (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)),
            F w.1.1 w.1.2 w.2.1 w.2.2 := by
      intro F
      simp only [Fintype.sum_prod_type]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [hcollapse (fun i j p q => chartChristoffel (I := I) g x i j l y₀ * d₁ i *
          chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q)]
      rw [hcollapse (fun i j k m => yc i * d₁ j * d₂ k *
          (chartChristoffel (I := I) g x j m l y₀ * chartChristoffel (I := I) g x i k m y₀))]
      refine Finset.sum_nbij'
        (i := fun w => ((w.2.2, w.1.1), (w.2.1, w.1.2)))
        (j := fun w => ((w.1.2, w.2.2), (w.2.1, w.1.1))) ?_ ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w _; exact Finset.mem_univ _
      · intro w _; rfl
      · intro w _; rfl
      · intro w _
        dsimp only
        rw [chartChristoffel_symm (I := I) g x w.2.1 w.2.2 w.1.2 y₀]
        ring
    · rw [hcollapse (fun i j p q => chartChristoffel (I := I) g x i j l y₀ * d₂ i *
          chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q)]
      rw [hcollapse (fun i j k m => yc i * d₁ j * d₂ k *
          (chartChristoffel (I := I) g x k m l y₀ * chartChristoffel (I := I) g x i j m y₀))]
      refine Finset.sum_nbij'
        (i := fun w => ((w.2.2, w.2.1), (w.1.1, w.1.2)))
        (j := fun w => ((w.2.1, w.2.2), (w.1.2, w.1.1))) ?_ ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w _; exact Finset.mem_univ _
      · intro w _; rfl
      · intro w _; rfl
      · intro w _
        dsimp only
        rw [chartChristoffel_symm (I := I) g x w.2.1 w.2.2 w.1.2 y₀]
        ring

end CurvatureCoordinateExpansion

namespace CovariantDerivativeCommutator
open DifferentialGeometry.Integral.DivergenceTheorem

open TwoParameterCovariantDerivative CurvatureCoordinateExpansion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma commutator_eq_chartRiemannCLM
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t))
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t)) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t) (fun u : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f u v)
          (fun v : ℝ => Y u v) t) s
      - chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v) (fun v : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u v)
          (fun u : ℝ => Y u v) s) t
      = DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)
          (chartRiemannCLM (I := I) g (f s t)
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)).symm
              (fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u t)) s (1 : ℝ)))
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)).symm
              (fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f s v)) t (1 : ℝ)))
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)).symm (Y s t))) := by
  classical
  set α : M := f s t with hα
  set y₀ : E := extChartAt I α (f s t) with hy₀
  have hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffel (I := I) g α i j k) y₀ := by
    intro i j k
    have := ChristoffelRegularity.chartChristoffel_differentiableAt_self (I := I) g α i j k
    rwa [show extChartAt I α α = y₀ from by rw [hy₀, hα]] at this
  rw [nabla_s_nabla_t_eq (I := I) g α f Y s t,
      nabla_t_nabla_s_eq (I := I) g α f Y s t]
  rw [(hasDerivAt_innerW (I := I) g α f Y s t hF hY hΓ).deriv,
      (hasDerivAt_innerW_snd (I := I) g α f Y s t hF hY hΓ).deriv]
  have hWs : chartCovDerivAlong (I := I) g α (fun v : ℝ => f s v) (fun v : ℝ => Y s v) t
      = fderiv ℝ (fun v : ℝ => Y s v) t (1 : ℝ)
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ)) (Y s t) y₀ := by
    rw [chartCovDerivAlong_def]; rfl
  have hWt : chartCovDerivAlong (I := I) g α (fun u : ℝ => f u t) (fun u : ℝ => Y u t) s
      = fderiv ℝ (fun u : ℝ => Y u t) s (1 : ℝ)
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ)) (Y s t) y₀ := by
    rw [chartCovDerivAlong_def]; rfl
  rw [hWs, hWt]
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2) with hG
  set D₁ : E := fderiv ℝ G (s, t) (1, 0) with hD₁
  set D₂ : E := fderiv ℝ G (s, t) (0, 1) with hD₂
  set Yv : E := Y s t with hYv
  have hGdiff : DifferentiableAt ℝ G (s, t) := hF.differentiableAt two_ne_zero
  have hpf₁ : fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ) = D₁ :=
    TwoParameterDerivative.partial_fst_apply_one (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) s t hGdiff
  have hpf₂ : fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ) = D₂ :=
    TwoParameterDerivative.partial_snd_apply_one (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) s t hGdiff
  have hSchwarzF : fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1)
      = fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) := by
    have hsymm : IsSymmSndFDerivAt ℝ G (s, t) := by
      refine ContDiffAt.isSymmSndFDerivAt hF ?_
      rw [minSmoothness_of_isRCLikeNormedField]
    exact hsymm (1, 0) (0, 1)
  have hSchwarzY : fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (1, 0) (0, 1)
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0) := by
    have hsymm : IsSymmSndFDerivAt ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) := by
      refine ContDiffAt.isSymmSndFDerivAt hY ?_
      rw [minSmoothness_of_isRCLikeNormedField]
    exact hsymm (1, 0) (0, 1)
  simp only [hpf₁, hpf₂]
  rw [← curvPart_eq_chartRiemannCLM (I := I) g α D₁ D₂ Yv]
  simp only [hSchwarzF]
  rw [← hy₀]
  rw [ChartChristoffel.contraction_add_right (g := g) (α := α) (y := y₀) D₁
        (fderiv ℝ (fun v : ℝ => Y s v) t (1 : ℝ))
        (chartChristoffelContraction (I := I) g α D₂ Yv y₀),
      ChartChristoffel.contraction_add_right (g := g) (α := α) (y := y₀) D₂
        (fderiv ℝ (fun u : ℝ => Y u t) s (1 : ℝ))
        (chartChristoffelContraction (I := I) g α D₁ Yv y₀)]
  have hYpf₁ : fderiv ℝ (fun u : ℝ => Y u t) s (1 : ℝ)
      = fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0) :=
    TwoParameterDerivative.partial_fst_apply_one (fun p : ℝ × ℝ => Y p.1 p.2) s t (hY.differentiableAt two_ne_zero)
  have hYpf₂ : fderiv ℝ (fun v : ℝ => Y s v) t (1 : ℝ)
      = fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1) :=
    TwoParameterDerivative.partial_snd_apply_one (fun p : ℝ × ℝ => Y p.1 p.2) s t (hY.differentiableAt two_ne_zero)
  rw [hYpf₁, hYpf₂, hSchwarzY]
  set mY : E := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0) with hmY
  set mF : E := fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) with hmF
  set DY₁ : E := fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0) with hDY₁
  set DY₂ : E := fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1) with hDY₂
  have hsplit_st : (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv
            + chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i mF * chartCoord (E := E) j Yv
            + chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j DY₁)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
      = (∑ k, (∑ i, ∑ j,
            (fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
        + chartChristoffelContraction (I := I) g α mF Yv y₀
        + chartChristoffelContraction (I := I) g α D₂ DY₁ y₀ := by
    rw [chartChristoffelContraction_def (v := mF), chartChristoffelContraction_def (v := D₂)
      (w := DY₁)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [Finset.sum_add_distrib]
  have hsplit_ts : (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv
            + chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i mF * chartCoord (E := E) j Yv
            + chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j DY₂)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
      = (∑ k, (∑ i, ∑ j,
            (fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
        + chartChristoffelContraction (I := I) g α mF Yv y₀
        + chartChristoffelContraction (I := I) g α D₁ DY₂ y₀ := by
    rw [chartChristoffelContraction_def (v := mF), chartChristoffelContraction_def (v := D₁)
      (w := DY₂)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [Finset.sum_add_distrib]
  have hdGcomb : (∑ k, (∑ i, ∑ j,
          (fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₁) *
            chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
        - (∑ k, (∑ i, ∑ j,
          (fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₂) *
            chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
      = ∑ k, (∑ i, ∑ j,
          ((fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv
            - (fderiv ℝ (chartChristoffel (I := I) g α i j k) y₀ D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv)) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsplit_st, hsplit_ts]
  rw [← hdGcomb]
  abel_nf

end CovariantDerivativeCommutator

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartCovDerivAlong_commutator_eq_riemannOp_on_variation
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f)
    (Y : ℝ → ℝ → E) (s t : ℝ)
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t)) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t) (fun u : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f u v)
          (fun v : ℝ => Y u v) t) s
      - chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v) (fun v : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u v)
          (fun u : ℝ => Y u v) s) t
    = DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita
            (I := I) g) (f s t))
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)).symm
            (fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u t)) s (1 : ℝ)))
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)).symm
            (fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f s v)) t (1 : ℝ)))
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (f s t)).symm (Y s t))) := by
  have hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) :=
    chartPulled_contDiffAt (I := I) f hf s t
  rw [CovariantDerivativeCommutator.commutator_eq_chartRiemannCLM (I := I) g f Y s t hF hY,
    ← DifferentialGeometry.Geometry.Connection.riemannOp_eq_chartRiemannCLM_apply_of_basis_identity
      (I := I) g (f s t)
      (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita
        (I := I) g (f s t))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem mixed_partialFderivWithin_comm (Φ : ℝ × ℝ → E) (x t : ℝ) {J : Set ℝ}
    (huniqJ : UniqueDiffOn ℝ J) (htJ : t ∈ J) (hcl : t ∈ closure (interior J))
    (hΦ : ∀ᶠ z in 𝓝[univ ×ˢ J] (x, t), ContDiffWithinAt ℝ 2 Φ (univ ×ˢ J) z) :
    derivWithin (fun v => fderiv ℝ (fun u => Φ (u, v)) x 1) J t
      = deriv (fun u => fderivWithin ℝ (fun v => Φ (u, v)) J t 1) x := by
  set S : Set (ℝ × ℝ) := univ ×ˢ J with hS
  have hSuniq : UniqueDiffOn ℝ S := by
    rw [hS]; exact UniqueDiffOn.prod uniqueDiffOn_univ huniqJ
  have hxS : (x, t) ∈ S := by rw [hS]; exact ⟨mem_univ x, htJ⟩
  have hclS : (x, t) ∈ closure (interior S) := by
    rw [hS, interior_prod_eq, closure_prod_eq]
    exact ⟨by simp, hcl⟩
  have hmem : ∀ u v : ℝ, v ∈ J → (u, v) ∈ S := fun u v hv => by
    rw [hS]; exact ⟨mem_univ u, hv⟩
  have hSdef : S = univ ×ˢ J := hS
  have htendR : Tendsto (fun v : ℝ => ((x, v) : ℝ × ℝ)) (𝓝[J] t)
      (𝓝[univ ×ˢ J] ((x, t) : ℝ × ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact ((hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact hmem x v hv
  have htendL : Tendsto (fun u : ℝ => ((u, t) : ℝ × ℝ)) (𝓝 x)
      (𝓝[univ ×ˢ J] ((x, t) : ℝ × ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).continuousAt.tendsto
    · exact Eventually.of_forall (fun u => hmem u t htJ)
  have hΦt : ContDiffWithinAt ℝ 2 Φ S (x, t) := by
    rw [hSdef]; exact hΦ.self_of_nhdsWithin hxS
  have hsymm : IsSymmSndFDerivWithinAt ℝ Φ S (x, t) :=
    ContDiffWithinAt.isSymmSndFDerivWithinAt hΦt
      (by rw [minSmoothness_of_isRCLikeNormedField]) hSuniq hclS hxS
  have hDd : DifferentiableWithinAt ℝ (fderivWithin ℝ Φ S) S (x, t) :=
    (hΦt.fderivWithin_right hSuniq (m := 1) (by norm_num) hxS).differentiableWithinAt
      (by norm_num)
  set D : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] E) :=
    fderivWithin ℝ (fderivWithin ℝ Φ S) S (x, t) with hD
  have hsym : D (1, 0) (0, 1) = D (0, 1) (1, 0) := by
    rw [hD]; exact hsymm (1, 0) (0, 1)
  set ev₁ : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ)) with hev₁
  set ev₂ : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ)) with hev₂
  have hev₁_apply : ∀ L : (ℝ × ℝ) →L[ℝ] E, ev₁ L = L (1, 0) := by
    intro L; simp [hev₁]
  have hev₂_apply : ∀ L : (ℝ × ℝ) →L[ℝ] E, ev₂ L = L (0, 1) := by
    intro L; simp [hev₂]
  have hPid : ∀ᶠ v in 𝓝[J] t, fderiv ℝ (fun u => Φ (u, v)) x 1
      = fderivWithin ℝ Φ S (x, v) (1, 0) := by
    filter_upwards [self_mem_nhdsWithin, htendR.eventually hΦ] with v hv hcv
    have hd : DifferentiableWithinAt ℝ Φ S (x, v) := hcv.differentiableWithinAt (by norm_num)
    have hι : HasFDerivWithinAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) univ x :=
      (hasFDerivAt_prodMk_left x v).hasFDerivWithinAt
    have hmap : MapsTo (fun u : ℝ => (u, v)) univ S := fun u _ => hmem u v hv
    have hcomp := HasFDerivWithinAt.comp (x := x) hd.hasFDerivWithinAt hι hmap
    have h1 : fderivWithin ℝ (fun u : ℝ => Φ (u, v)) univ x
        = (fderivWithin ℝ Φ S (x, v)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      hcomp.fderivWithin uniqueDiffWithinAt_univ
    rw [fderivWithin_univ] at h1
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    simpa using h2
  have hQid : ∀ᶠ u in 𝓝 x, fderivWithin ℝ Φ S (u, t) (0, 1)
      = fderivWithin ℝ (fun v => Φ (u, v)) J t 1 := by
    filter_upwards [htendL.eventually hΦ] with u hcu
    have hd : DifferentiableWithinAt ℝ Φ S (u, t) := hcu.differentiableWithinAt (by norm_num)
    have hι : HasFDerivWithinAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) J t :=
      (hasFDerivAt_prodMk_right u t).hasFDerivWithinAt
    have hmap : MapsTo (fun v : ℝ => (u, v)) J S := fun v hv => hmem u v hv
    have hcomp := HasFDerivWithinAt.comp (x := t) hd.hasFDerivWithinAt hι hmap
    have h1 : fderivWithin ℝ (fun v : ℝ => Φ (u, v)) J t
        = (fderivWithin ℝ Φ S (u, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      hcomp.fderivWithin (huniqJ t htJ)
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    simpa using h2.symm
  have hPderiv : derivWithin (fun v => fderivWithin ℝ Φ S (x, v) (1, 0)) J t
      = D (0, 1) (1, 0) := by
    have hP : HasFDerivWithinAt (fun z : ℝ × ℝ => fderivWithin ℝ Φ S z (1, 0))
        (ev₁.comp D) S (x, t) :=
      HasFDerivAt.comp_hasFDerivWithinAt (x := (x, t))
        (ContinuousLinearMap.hasFDerivAt ev₁) hDd.hasFDerivWithinAt
    have hι : HasFDerivWithinAt (fun v : ℝ => (x, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) J t :=
      (hasFDerivAt_prodMk_right x t).hasFDerivWithinAt
    have hmap : MapsTo (fun v : ℝ => (x, v)) J S := fun v hv => hmem x v hv
    have hcomp := HasFDerivWithinAt.comp (x := t) hP hι hmap
    have h1 : fderivWithin ℝ (fun v : ℝ => fderivWithin ℝ Φ S (x, v) (1, 0)) J t
        = (ev₁.comp D).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := hcomp.fderivWithin (huniqJ t htJ)
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [derivWithin, h2]
    simp only [hev₁_apply]
    rfl
  have hQderiv : deriv (fun u => fderivWithin ℝ Φ S (u, t) (0, 1)) x = D (1, 0) (0, 1) := by
    have hQ : HasFDerivWithinAt (fun z : ℝ × ℝ => fderivWithin ℝ Φ S z (0, 1))
        (ev₂.comp D) S (x, t) :=
      HasFDerivAt.comp_hasFDerivWithinAt (x := (x, t))
        (ContinuousLinearMap.hasFDerivAt ev₂) hDd.hasFDerivWithinAt
    have hι : HasFDerivWithinAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) univ x :=
      (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
    have hmap : MapsTo (fun u : ℝ => (u, t)) univ S := fun u _ => hmem u t htJ
    have hcomp := HasFDerivWithinAt.comp (x := x) (f := fun u : ℝ => (u, t)) hQ hι hmap
    have h1 : fderivWithin ℝ (fun u : ℝ => fderivWithin ℝ Φ S (u, t) (0, 1)) univ x
        = (ev₂.comp D).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      hcomp.fderivWithin uniqueDiffWithinAt_univ
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [deriv, ← fderivWithin_univ, h2]
    simp only [hev₂_apply]
    rfl
  have e1 : derivWithin (fun v => fderiv ℝ (fun u => Φ (u, v)) x 1) J t
      = D (0, 1) (1, 0) := by
    have hx_eq : (fderiv ℝ (fun u => Φ (u, t)) x 1)
        = fderivWithin ℝ Φ S (x, t) (1, 0) :=
      hPid.self_of_nhdsWithin htJ
    exact (Filter.EventuallyEq.derivWithin_eq hPid hx_eq).trans hPderiv
  have e2 : deriv (fun u => fderivWithin ℝ (fun v => Φ (u, v)) J t 1) x
      = D (1, 0) (0, 1) := by
    have hQid' : (fun u => fderivWithin ℝ Φ S (u, t) (0, 1))
        =ᶠ[𝓝 x] (fun u => fderivWithin ℝ (fun v => Φ (u, v)) J t 1) := hQid
    rw [← hQid'.deriv_eq, hQderiv]
  rw [e1, e2, hsym]

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Coordinates/FixedChartIdentities.lean ======
