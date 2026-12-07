-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/PouComponentBound/CutoffChartComponentMemWkp.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/ChristoffelLimit.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnityLeibniz.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnityChartComponent.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnitySobolevRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransitionTransport
import Submission.DG.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBound
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedIntegrability
import Submission.DG.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartWeakIdentity
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.ChartIdentity
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.WeakPartials
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightLimit
import Submission.DG.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapSource

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/PouComponentBound/CutoffChartComponentMemWkp.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open Analysis.Laplacian.SmoothFChartResidualBilinearBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma memWkp_finsetSum
    {d k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ι : Type*} (T : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ i ∈ T, MemWkp (d := d) k p (F i) Ω) :
    MemWkp (d := d) k p (fun y => ∑ i ∈ T, F i y) Ω := by
  classical
  induction T using Finset.induction with
  | empty =>
      simpa using MemWkp_zero_fun (d := d) (k := k) (p := p) hp hΩ
  | insert a s ha ih =>
      have hF_a : MemWkp (d := d) k p (F a) Ω :=
        hF a (Finset.mem_insert_self a s)
      have hF_s : ∀ i ∈ s, MemWkp (d := d) k p (F i) Ω :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have h_sum_s : MemWkp (d := d) k p (fun y => ∑ i ∈ s, F i y) Ω := ih hF_s
      have h_add : MemWkp (d := d) k p
          (fun y => F a y + ∑ i ∈ s, F i y) Ω :=
        MemWkp.add (d := d) hp hΩ hF_a h_sum_s
      have h_eq : (fun y => ∑ i ∈ insert a s, F i y) =
          fun y => F a y + ∑ i ∈ s, F i y := by
        funext y
        rw [Finset.sum_insert ha]
      rw [h_eq]
      exact h_add

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tsupport_chartPushedRaw_subset_chartImage
    (α : M) {u : M → ℝ}
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    tsupport (chartPushedRaw (I := I) (M := M) α u) ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' (tsupport u) := by
  classical
  have h_image_compact :
      IsCompact ((fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
        (tsupport u)) :=
    chartImage_isCompact_of_compact_in_source (I := I) (M := M) α
      (isClosed_tsupport u).isCompact hu_support
  refine closure_minimal ?_ h_image_compact.isClosed
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hy_off
  have hy_off' : y ∉ (toEuclidean (E := E)) '' ((extChartAt I α) '' (tsupport u)) := by
    intro hy_in
    apply hy_off
    obtain ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩ := hy_in
    exact ⟨x, hx_support, by rw [← hzy, ← hxz]⟩
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · exact hy (chartPushedRaw_eq_zero_off_image_tsupport
      (I := I) (M := M) (u := u) α hy_target hy_off')
  · exact hy (chartPushedRaw_apply_of_notMem (I := I) (M := M) α u hy_target)

omit [CompleteSpace E] in
private lemma chartTransitionTransportCLM_memWkp
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) (k : ℕ)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β))
    (hf : MemWkp (d := Module.finrank ℝ E) k 2
      (fun y => (f : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) k 2
      (fun y => ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set d : ℕ := Module.finrank ℝ E with hd_def
  set cM : M → ℝ := transportCoeffManifold (I := I) (M := M) r s β α P₀ Q
    with hcM_def
  set cE : EuclN → ℝ := chartPushedRaw (I := I) (M := M) α cM with hcE_def
  set T : EuclN → ℝ := fun y => (f : EuclN → ℝ) y with hT_def
  set Tα : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hTα_def
  set Tβ : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hTβ_def
  have hTα_open : IsOpen Tα := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hTβ_open : IsOpen Tβ := chartTargetEuclid_isOpen (I := I) (M := M) β
  have hcM_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ cM :=
    contMDiff_transportCoeffManifold (I := I) (M := M) r s β α P₀ Q
  have hcM_support_α : tsupport cM ⊆ (chartAt H α).source :=
    tsupport_transportCoeffManifold_subset_sourceα (I := I) (M := M) r s β α P₀ Q
  have hcM_support_β : tsupport cM ⊆ (chartAt H β).source :=
    tsupport_transportCoeffManifold_subset_sourceβ (I := I) (M := M) r s β α P₀ Q
  set Kc : Set M := tsupport cM with hKc_def
  have hKc_compact : IsCompact Kc := (isClosed_tsupport cM).isCompact
  have hKc_in_α : Kc ⊆ (chartAt H α).source := hcM_support_α
  have hKc_in_β : Kc ⊆ (chartAt H β).source := hcM_support_β
  have hcE_smooth : ContDiff ℝ ∞ cE :=
    Analysis.Laplacian.SmoothFChartResidualBilinearBound.chartPushedRaw_contDiff
      (I := I) (M := M) hcM_smooth hcM_support_α
  have hcE_smooth' : ContDiff ℝ (⊤ : ℕ∞) cE := hcE_smooth
  have hcE_compact : HasCompactSupport cE :=
    chartPushedRaw_smooth_hasCompactSupport_local
      (I := I) (M := M) hcM_support_α
  obtain ⟨Ccoeff, _hCcoeff_nn, hCcoeff_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := d) hcE_smooth' hcE_compact k
  have hcE_tsupp_subset :
      tsupport cE ⊆ (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' Kc :=
    tsupport_chartPushedRaw_subset_chartImage (I := I) (M := M) α hcM_support_α
  obtain ⟨Ωαβ, Ωβα, hΩαβ_open, hΩβα_open, hΩαβ_subset_target,
    hΩβα_subset_target, _hΩαβ_overlap, _hΩβα_overlap, hKc_image_in_Ωαβ, Φ,
    hΦ_eq, _hΦ_inv_eq⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) (M := M)
      α β hKc_compact hKc_in_α hKc_in_β k
  set KEα : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' Kc with hKEα_def
  have hKEα_compact : IsCompact KEα :=
    chartImage_isCompact_of_compact_in_source (I := I) (M := M) α hKc_compact hKc_in_α
  have hKEα_in_Ωαβ : KEα ⊆ Ωαβ := hKc_image_in_Ωαβ
  have hcE_tsupp_Ωαβ : tsupport cE ⊆ Ωαβ := hcE_tsupp_subset.trans hKEα_in_Ωαβ
  set KEβ : Set EuclN := Φ.toFun '' KEα with hKEβ_def
  have hKEβ_compact : IsCompact KEβ :=
    hKEα_compact.image Φ.continuous_toFun
  have hKEβ_in_Ωβα : KEβ ⊆ Ωβα := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hz
    have hy_Ωαβ : y ∈ Ωαβ := hKEα_in_Ωαβ hy
    rw [← hyz]
    exact Φ.bijOn.mapsTo hy_Ωαβ
  set Uβ : Set EuclN := Ωβα ∩ Tβ with hUβ_def
  have hUβ_open : IsOpen Uβ := hΩβα_open.inter hTβ_open
  have hKEβ_in_Uβ : KEβ ⊆ Uβ :=
    Set.subset_inter hKEβ_in_Ωβα (hKEβ_in_Ωβα.trans hΩβα_subset_target)
  obtain ⟨δ, χ, _hδ_pos, _hδ_subset, hχ_smooth, hχ_compact, _hχ_range,
    hχ_one, hχ_support⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := d) hKEβ_compact hUβ_open hKEβ_in_Uβ
  have hχ_support_Ωβα : tsupport χ ⊆ Ωβα := fun y hy => (hχ_support hy).1
  have hχ_support_Tβ : tsupport χ ⊆ Tβ := fun y hy => (hχ_support hy).2
  set v : EuclN → ℝ := fun y => χ y * T y with hv_def
  have hv_support_χ : tsupport v ⊆ tsupport χ :=
    tsupport_smul_subset_left χ T
  have hv_support_Ωβα : tsupport v ⊆ Ωβα := hv_support_χ.trans hχ_support_Ωβα
  have hv_compact : HasCompactSupport v := hχ_compact.mul_right
  obtain ⟨Cχ, _hCχ_nn, hCχ_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := d) (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) hχ_compact k
  have hv_memWkp_Tβ : MemWkp (d := d) k 2 v Tβ :=
    MemWkp.smul_smooth_bounded (d := d) k (by norm_num) hTβ_open
      (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
      (fun j hj y _ => hCχ_bound y j hj) hf
  have hv_memWkp_Ωβα : MemWkp (d := d) k 2 v Ωβα :=
    MemWkp.mono_set (d := d) (by norm_num) hΩβα_open
      hΩβα_subset_target hv_memWkp_Tβ
  have hv_comp_memWkp_Ωαβ : MemWkp (d := d) k 2 (fun y => v (Φ.toFun y)) Ωαβ :=
    MemWkp.comp_smoothDiffeoBoundedAtOrder (d := d) k (le_refl k)
      (by norm_num) (by norm_num) hΩαβ_open hΩβα_open Φ
      hv_memWkp_Ωβα hv_compact hv_support_Ωβα
  set w : EuclN → ℝ := fun y => cE y * v (Φ.toFun y) with hw_def
  have hw_memWkp_Ωαβ : MemWkp (d := d) k 2 w Ωαβ :=
    MemWkp.smul_smooth_bounded (d := d) k (by norm_num) hΩαβ_open
      hcE_smooth' (fun j hj y _ => hCcoeff_bound y j hj) hv_comp_memWkp_Ωαβ
  have hw_support_cE : tsupport w ⊆ tsupport cE := by
    refine closure_mono ?_
    intro y hy
    rw [Function.mem_support] at hy
    have hcE_ne : cE y ≠ 0 := by
      intro h0
      apply hy
      simp only [hw_def, h0, zero_mul]
    exact Function.mem_support.mpr hcE_ne
  have hw_support_Ωαβ : tsupport w ⊆ Ωαβ := hw_support_cE.trans hcE_tsupp_Ωαβ
  have hw_compact : HasCompactSupport w :=
    hcE_compact.of_isClosed_subset (isClosed_tsupport w) hw_support_cE
  have hw_memWkp_Tα : MemWkp (d := d) k 2 w Tα :=
    MemWkp.extend_zero (d := d) (by norm_num)
      hΩαβ_open hTα_open hΩαβ_subset_target hw_memWkp_Ωαβ hw_support_Ωαβ hw_compact
  have h_coeFn : (fun y => ((chartTransitionTransportCLM
        (I := I) (M := M) r s β α P₀ Q f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Tα]
      (fun y => cE y *
        (f : EuclN → ℝ) (chartTransitionEuclid (I := I) (M := M) α β y)) :=
    chartTransitionTransportCLM_coeFn_aeEq
      (I := I) (M := M) r s β α P₀ Q f
  have h_pointwise : (fun y => cE y *
        (f : EuclN → ℝ) (chartTransitionEuclid (I := I) (M := M) α β y)) = w := by
    funext y
    by_cases hcE_zero : cE y = 0
    · simp only [hw_def, hcE_zero, zero_mul]
    · have hy_tsupp_cE : y ∈ tsupport cE :=
        subset_tsupport cE (Function.mem_support.mpr hcE_zero)
      have hy_KEα : y ∈ KEα := hcE_tsupp_subset hy_tsupp_cE
      have hy_Ωαβ : y ∈ Ωαβ := hKEα_in_Ωαβ hy_KEα
      have hT_eq : chartTransitionEuclid (I := I) (M := M) α β y = Φ.toFun y :=
        (hΦ_eq y hy_Ωαβ).symm
      have hΦy_KEβ : Φ.toFun y ∈ KEβ := ⟨y, hy_KEα, rfl⟩
      have hχ_Φy : χ (Φ.toFun y) = 1 :=
        hχ_one (Φ.toFun y) (Metric.self_subset_cthickening KEβ hΦy_KEβ)
      have hv_Φy : v (Φ.toFun y) =
          (f : EuclN → ℝ) (Φ.toFun y) := by
        simp only [hv_def, hT_def, hχ_Φy, one_mul]
      simp only [hw_def, hT_eq, hv_Φy]
  have h_ae : (fun y => ((chartTransitionTransportCLM
        (I := I) (M := M) r s β α P₀ Q f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Tα] w := by
    refine h_coeFn.trans ?_
    rw [h_pointwise]
  exact (MemWkp_congr_ae (d := d) (by norm_num) hTα_open h_ae).mpr hw_memWkp_Tα

omit [CompleteSpace E] in
theorem tensorL2ChartComponentCutoff_memWkp_of_pou
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (k : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) k 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s u β Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) k 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set d : ℕ := Module.finrank ℝ E with hd_def
  set Tα : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hTα_def
  have hTα_open : IsOpen Tα := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_decomp : (fun y => ((tensorL2ChartComponentCutoff
        (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Tα]
      (fun y => ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
              (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) :=
    tensorL2ChartComponentCutoff_ae_eq_pou_transport_sum
      (I := I) (M := M) g r s u α P₀
  refine (MemWkp_congr_ae (d := d) (by norm_num) hTα_open h_decomp).mpr ?_
  refine memWkp_finsetSum (d := d) (by norm_num) hTα_open
    (transportChartCenters (I := I) (M := M) α)
    (fun β y => ∑ Q : TensorCompIdx (E := E) r s,
      ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
          (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
    (fun β _ => ?_)
  refine memWkp_finsetSum (d := d) (by norm_num) hTα_open
    (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun Q y =>
      ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
          (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
    (fun Q _ => ?_)
  exact chartTransitionTransportCLM_memWkp (I := I) (M := M) r s β α P₀ Q k
    (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) (h_pou β Q)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/PouComponentBound/CutoffChartComponentMemWkp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/ChristoffelLimit.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma covDerivLowerOrderTerm_pouSmul_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s
        (pouSmul (I := I) (M := M) g r s α S) α m Idx Jdx y =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
          tensorChartComponent (I := I) (M := M) g r s S α p.1 p.2 y := by
  classical
  rw [covDerivLowerOrderTerm_def]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [tensorChartComponentRaw_pouSmul_eq_tensorChartComponentPou
    (I := I) (M := M) g r s α S p.1 p.2,
    tensorChartComponent_def,
    chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (tensorChartComponentPou (I := I) (M := M) g r s S α p.1 p.2) hy]

omit [CompleteSpace E] in
theorem covDerivLowerOrderTerm_pouSmul_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    MemLp
      (covDerivLowerOrderTerm (I := I) (M := M) g r s
        (pouSmul (I := I) (M := M) g r s α
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) α k P₀.1 P₀.2) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  refine (memLp_finsetSum (μ := chartLebesgueMeasure (I := I) (M := M) α)
    (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun p _ =>
      memLp_factor_mul_componentAtom (I := I) (M := M) g r s i α p n
        (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
          g r s α k P₀.1 p.1 P₀.2 p.2))).ae_eq ?_
  refine Filter.EventuallyEq.symm ?_
  rw [chartLebesgueMeasure]
  refine (ae_restrict_iff'
    (chartTargetEuclid_measurableSet (I := I) (M := M) α)).mpr ?_
  exact Filter.Eventually.of_forall (fun y hy =>
    covDerivLowerOrderTerm_pouSmul_eqOn (I := I) (M := M) g r s α
      (eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor k P₀.1 P₀.2 hy)

open DifferentialGeometry.Analysis.Spectral in
noncomputable def covGradChristoffelLimit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    ∑ p : TensorCompIdx (E := E) r s,
      Set.indicator (chartPouKernel (I := I) (M := M) α)
          (covDerivLowerOrderCoeff (I := I) (M := M)
            g r s α k P₀.1 p.1 P₀.2 p.2) y *
        (tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α p :
          EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem covGradChristoffelLimit_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemLp (covGradChristoffelLimit (I := I) (M := M)
        g r s i α P₀ k) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  unfold covGradChristoffelLimit
  exact memLp_finsetSum (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun p _ => memLp_indicatorFactor_mul_lp (I := I) (M := M) α
      (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
        g r s α k P₀.1 p.1 P₀.2 p.2)
      (tensorL2ChartComponent (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) α p))

private noncomputable def covGradChristoffelUnscaledLimit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    ∑ p : TensorCompIdx (E := E) r s,
      Set.indicator (chartPouKernel (I := I) (M := M) α)
          (covDerivLowerOrderCoeff (I := I) (M := M)
            g r s α k P₀.1 p.1 P₀.2 p.2) y *
        (componentLpLimit (I := I) (M := M) g r s i α p :
          EuclN → ℝ) y

omit [CompleteSpace E] in
private theorem covGradChristoffelUnscaledLimit_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemLp (covGradChristoffelUnscaledLimit (I := I) (M := M)
        g r s i α P₀ k) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  unfold covGradChristoffelUnscaledLimit
  exact memLp_finsetSum (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun p _ => memLp_indicatorFactor_mul_lp (I := I) (M := M) α
      (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
        g r s α k P₀.1 p.1 P₀.2 p.2)
      (componentLpLimit (I := I) (M := M) g r s i α p))

omit [CompleteSpace E] in
private theorem covDerivLowerOrderTerm_pouSmul_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => (covDerivLowerOrderTerm_pouSmul_memLp (I := I) (M := M)
        g r s i α P₀ k n).toLp _)
      atTop
      (𝓝 ((covGradChristoffelUnscaledLimit_memLp (I := I) (M := M)
        g r s i α P₀ k).toLp _)) := by
  classical
  have hf : ∀ (p : TensorCompIdx (E := E) r s) (n : ℕ),
      MemLp (fun y => covDerivLowerOrderCoeff (I := I) (M := M)
            g r s α k P₀.1 p.1 P₀.2 p.2 y *
          tensorChartComponent (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α p.1 p.2 y) 2
        (chartLebesgueMeasure (I := I) (M := M) α) := fun p n =>
    memLp_factor_mul_componentAtom (I := I) (M := M) g r s i α p n
      (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
        g r s α k P₀.1 p.1 P₀.2 p.2)
  have hflim : ∀ p : TensorCompIdx (E := E) r s,
      MemLp (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α)
            (covDerivLowerOrderCoeff (I := I) (M := M)
              g r s α k P₀.1 p.1 P₀.2 p.2) y *
          (componentLpLimit (I := I) (M := M) g r s i α p :
            EuclN → ℝ) y) 2
        (chartLebesgueMeasure (I := I) (M := M) α) := fun p =>
    memLp_indicatorFactor_mul_lp (I := I) (M := M) α
      (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
        g r s α k P₀.1 p.1 P₀.2 p.2)
      (componentLpLimit (I := I) (M := M) g r s i α p)
  have h_tendsto : ∀ p : TensorCompIdx (E := E) r s,
      Filter.Tendsto (fun n => (hf p n).toLp _) atTop
        (𝓝 ((hflim p).toLp _)) := fun p =>
    tendsto_componentSummand (I := I) (M := M) g r s i α p
      (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
        g r s α k P₀.1 p.1 P₀.2 p.2)
      (fun n => hf p n) (hflim p)
  have hFn_eq : ∀ n : ℕ,
      covDerivLowerOrderTerm (I := I) (M := M) g r s
          (pouSmul (I := I) (M := M) g r s α
            (eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor) α k P₀.1 P₀.2
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
        fun y => ∑ p : TensorCompIdx (E := E) r s,
          covDerivLowerOrderCoeff (I := I) (M := M)
              g r s α k P₀.1 p.1 P₀.2 p.2 y *
            tensorChartComponent (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor α p.1 p.2 y := by
    intro n
    rw [chartLebesgueMeasure]
    refine (ae_restrict_iff'
      (chartTargetEuclid_measurableSet (I := I) (M := M) α)).mpr ?_
    exact Filter.Eventually.of_forall (fun y hy =>
      covDerivLowerOrderTerm_pouSmul_eqOn (I := I) (M := M) g r s α
        (eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor k P₀.1 P₀.2 hy)
  have hFlim_eq :
      covGradChristoffelUnscaledLimit (I := I) (M := M)
          g r s i α P₀ k
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
        fun y => ∑ p : TensorCompIdx (E := E) r s,
          Set.indicator (chartPouKernel (I := I) (M := M) α)
              (covDerivLowerOrderCoeff (I := I) (M := M)
                g r s α k P₀.1 p.1 P₀.2 p.2) y *
            (componentLpLimit (I := I) (M := M) g r s i α p :
              EuclN → ℝ) y :=
    Filter.EventuallyEq.rfl
  exact tendsto_toLp_finsetSum (I := I) (M := M) α Finset.univ
    hf hflim h_tendsto
    (fun n => covDerivLowerOrderTerm_pouSmul_memLp (I := I) (M := M)
      g r s i α P₀ k n)
    (covGradChristoffelUnscaledLimit_memLp (I := I) (M := M)
      g r s i α P₀ k)
    hFn_eq hFlim_eq

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma smul_componentLpLimit_coeFn_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (p : TensorCompIdx (E := E) r s) :
    (fun y : EuclN => (i.fst.val)⁻¹ *
        (componentLpLimit (I := I) (M := M) g r s i α p :
          EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y : EuclN =>
        (tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α p :
          EuclN → ℝ) y) := by
  classical
  have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
  have h_lp_eq :
      (i.fst.val)⁻¹ • componentLpLimit (I := I) (M := M)
          g r s i α p =
        tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α p := by
    rw [componentLpLimit, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
  refine (Lp.coeFn_smul (i.fst.val)⁻¹
    (componentLpLimit (I := I) (M := M) g r s i α p)).symm.trans ?_
  exact Filter.EventuallyEq.of_eq
    (congrArg (fun z : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) =>
      (z : EuclN → ℝ)) h_lp_eq)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma smul_unscaledLimit_toLp_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    (i.fst.val)⁻¹ •
        (covGradChristoffelUnscaledLimit_memLp (I := I) (M := M)
          g r s i α P₀ k).toLp _ =
      (covGradChristoffelLimit_memLp (I := I) (M := M)
        g r s i α P₀ k).toLp _ := by
  classical
  apply Lp.ext
  refine (Lp.coeFn_smul (i.fst.val)⁻¹
    ((covGradChristoffelUnscaledLimit_memLp (I := I) (M := M)
      g r s i α P₀ k).toLp _)).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (MemLp.coeFn_toLp (covGradChristoffelLimit_memLp (I := I) (M := M)
      g r s i α P₀ k)).symm
  have h_all : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      ∀ p : TensorCompIdx (E := E) r s,
        (i.fst.val)⁻¹ *
            (componentLpLimit (I := I) (M := M) g r s i α p :
              EuclN → ℝ) y =
          (tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α p :
            EuclN → ℝ) y :=
    (ae_all_iff).mpr (fun p =>
      smul_componentLpLimit_coeFn_ae (I := I) (M := M)
        g r s i α p)
  filter_upwards [MemLp.coeFn_toLp (covGradChristoffelUnscaledLimit_memLp
    (I := I) (M := M) g r s i α P₀ k), h_all] with y hy hy_all
  rw [Pi.smul_apply, hy]
  rw [covGradChristoffelUnscaledLimit,
    covGradChristoffelLimit, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [mul_left_comm, hy_all p]

omit [CompleteSpace E] in
theorem covGradChristoffel_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        ((covDerivLowerOrderTerm_pouSmul_memLp (I := I) (M := M)
          g r s i α P₀ k n).toLp
          (covDerivLowerOrderTerm (I := I) (M := M) g r s
            (pouSmul (I := I) (M := M) g r s α
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor) α k P₀.1 P₀.2) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)))
      atTop
      (𝓝 ((covGradChristoffelLimit_memLp (I := I) (M := M)
        g r s i α P₀ k).toLp
        (covGradChristoffelLimit (I := I) (M := M)
          g r s i α P₀ k))) := by
  classical
  have h_smul :=
    (covDerivLowerOrderTerm_pouSmul_tendsto (I := I) (M := M)
      g r s i α P₀ k).const_smul (i.fst.val)⁻¹
  rwa [smul_unscaledLimit_toLp_eq (I := I) (M := M)
    g r s i α P₀ k] at h_smul

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/ChristoffelLimit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnityLeibniz.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev EuclN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx y =
      chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y *
        chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) y := by
  classical
  rw [tensorChartComponent_def (I := I) (M := M) g r s S α Idx Jdx]
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx) hy,
    chartPushedRaw_apply_of_mem (I := I) (M := M) α
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) hy,
    chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem tensorChartComponent_eventuallyEq_chartPushedRaw_pou_mul_chartPushedRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx =ᶠ[nhds y]
      (fun z : EuclN E =>
        chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
          chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M)
              g r s S α Idx Jdx) z) := by
  classical
  refine Filter.eventually_of_mem
    ((chartTargetEuclid_isOpen (I := I) (M := M) α).mem_nhds hy) ?_
  intro z hz
  exact tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (I := I) (M := M) g r s S α Idx Jdx hz

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushedRaw_chartAtlasPOU_contDiffOn (α : M) :
    ContDiffOn ℝ ∞
      (chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hPOU_global : ContMDiff I 𝓘(ℝ, ℝ) ∞
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have hPOU_source : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
      ((chartAt H α).source) :=
    hPOU_global.contMDiffOn
  exact chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hPOU_source

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem differentiableAt_chartPushedRaw_chartAtlasPOU
    (α : M) {y : EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentiableAt ℝ
      (chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y := by
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcontDiffAt : ContDiffAt ℝ ∞
      (chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y :=
    (chartPushedRaw_chartAtlasPOU_contDiffOn (I := I) (M := M) α y hy).contDiffAt
      (hopen.mem_nhds hy)
  exact hcontDiffAt.differentiableAt (by decide)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem differentiableAt_chartPushedRaw_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentiableAt ℝ
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y := by
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcontDiffAt : ContDiffAt ℝ ∞
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y :=
    (chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s S α Idx Jdx y hy).contDiffAt (hopen.mem_nhds hy)
  exact hcontDiffAt.differentiableAt (by decide)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem chartPushedRaw_pou_mul_euclidPartial_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) {y : EuclN E}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y
        * euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α Idx Jdx)) y =
      euclidPartial (E := E) k
          (tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) y
        - euclidPartial (E := E) k
              (chartPushedRaw I α
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y
            * chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S α Idx Jdx) y := by
  classical
  set P : EuclN E → ℝ :=
    chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hP_def
  set R : EuclN E → ℝ :=
    chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) with hR_def
  have h_component_deriv :
      euclidPartial (E := E) k
          (tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) y =
        euclidPartial (E := E) k (fun z : EuclN E => P z * R z) y := by
    rw [euclidPartial_def, euclidPartial_def]
    congr 1
    exact Filter.EventuallyEq.fderiv_eq
      (tensorChartComponent_eventuallyEq_chartPushedRaw_pou_mul_chartPushedRaw
        (I := I) (M := M) g r s S α Idx Jdx hy)
  have hP_diff : DifferentiableAt ℝ P y :=
    differentiableAt_chartPushedRaw_chartAtlasPOU (I := I) (M := M) α hy
  have hR_diff : DifferentiableAt ℝ R y :=
    differentiableAt_chartPushedRaw_tensorChartComponentRaw
      (I := I) (M := M) g r s S α Idx Jdx hy
  have h_leibniz :
      euclidPartial (E := E) k (fun z : EuclN E => P z * R z) y =
        euclidPartial (E := E) k P y * R y +
          P y * euclidPartial (E := E) k R y :=
    euclidPartial_mul (E := E) k hP_diff hR_diff
  rw [h_component_deriv, h_leibniz]
  ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnityLeibniz.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnityChartComponent.lean ======
section


open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedRaw_chartAtlasPOU_eq_zero_off_chartPouKernel
    (β : M) {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) β) :
    chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) y = 0 := by
  classical
  by_cases htar : y ∈ chartTargetEuclid (I := I) (M := M) β
  · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ htar]
    refine image_eq_zero_of_notMem_tsupport (fun hb => hy ?_)
    have hmem : (toEuclidean (E := E)).symm y ∈ (extChartAt I β).target :=
      DifferentialGeometry.Analysis.Laplacian.MetricExtension.toEuclidean_symm_mem_target
        (I := I) (M := M) htar
    refine ⟨(toEuclidean (E := E)).symm y,
      ⟨(extChartAt I β).symm ((toEuclidean (E := E)).symm y), hb, ?_⟩, ?_⟩
    · exact (extChartAt I β).right_inv hmem
    · exact toEuclidean.apply_symm_apply y
  · exact chartPushedRaw_apply_of_notMem (I := I) (M := M) β _ htar

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma euclidPartial_chartPushedRaw_chartAtlasPOU_eq_zero_off_chartPouKernel
    (β : M) (k : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) β) :
    euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y =
      0 := by
  classical
  have hsupp : Function.support
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) ⊆
      chartPouKernel (I := I) (M := M) β := by
    intro z hz
    by_contra hzk
    exact hz (chartPushedRaw_chartAtlasPOU_eq_zero_off_chartPouKernel
      (I := I) (M := M) β hzk)
  have htsupp : tsupport
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) ⊆
      chartPouKernel (I := I) (M := M) β :=
    closure_minimal hsupp
      (chartPouKernel_isCompact (I := I) (M := M) β).isClosed
  have hy_compl : y ∈ (tsupport
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))ᶜ :=
    fun hc => hy (htsupp hc)
  have hopen : IsOpen (tsupport
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  have hevt :
      chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)
        =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hy_compl)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  rw [euclidPartial_def, hevt.fderiv_eq]
  simp

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma contDiffOn_euclidPartial_chartPushedRaw_chartAtlasPOU
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) β) :=
    chartTargetEuclid_isOpen (I := I) (M := M) β
  have hbase : ContDiffOn ℝ ∞
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) β) :=
    chartPushedRaw_chartAtlasPOU_contDiffOn (I := I) (M := M) β
  intro y hy
  have hcontDiffAt : ContDiffAt ℝ ∞
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y :=
    (hbase y hy).contDiffAt (hopen.mem_nhds hy)
  have hfderiv : ContDiffAt ℝ ∞
      (fderiv ℝ (chartPushedRaw I β
        ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))) y :=
    hcontDiffAt.fderiv_right (m := ∞) le_rfl
  have heval : ContDiffAt ℝ ∞
      (fun z : EuclN => fderiv ℝ (chartPushedRaw I β
          ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z
        (EuclideanSpace.single k 1)) y := by
    have h := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k 1)).contDiff.comp_contDiffAt y hfderiv
    change ContDiffAt ℝ ∞
      (fun z : EuclN => fderiv ℝ (chartPushedRaw I β
        ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z
          (EuclideanSpace.single k 1)) y at h
    exact h
  refine (heval.contDiffWithinAt).congr ?_ ?_
  · intro z _; rw [euclidPartial_def]
  · rw [euclidPartial_def]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_euclidPartial_chartPushedRaw_chartAtlasPOU
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ chartPouKernel (I := I) (M := M) β,
      ‖euclidPartial (E := E) k
        (chartPushedRaw I β
          ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y‖ ≤ C :=
  exists_bound_on_chartPouKernel (I := I) (M := M) β
    (contDiffOn_euclidPartial_chartPushedRaw_chartAtlasPOU (I := I) (M := M) β k)

private def crossMultiplier
    (β : M) (k : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  Set.indicator (chartPouKernel (I := I) (M := M) β)
    (euclidPartial (E := E) k
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma crossMultiplier_eq
    (β : M) (k : Fin (Module.finrank ℝ E)) (y : EuclN) :
    crossMultiplier (I := I) (M := M) β k y =
      euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y := by
  classical
  unfold crossMultiplier
  by_cases hy : y ∈ chartPouKernel (I := I) (M := M) β
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact (euclidPartial_chartPushedRaw_chartAtlasPOU_eq_zero_off_chartPouKernel
      (I := I) (M := M) β k hy).symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_crossMultiplier
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclN,
      ‖crossMultiplier (I := I) (M := M) β k y‖ ≤ C := by
  classical
  obtain ⟨C, hC0, hC⟩ :=
    exists_bound_euclidPartial_chartPushedRaw_chartAtlasPOU (I := I) (M := M) β k
  refine ⟨C, hC0, fun y => ?_⟩
  unfold crossMultiplier
  by_cases hy : y ∈ chartPouKernel (I := I) (M := M) β
  · rw [Set.indicator_of_mem hy]; exact hC y hy
  · rw [Set.indicator_of_notMem hy, norm_zero]; exact hC0

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma aestronglyMeasurable_crossMultiplier
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    AEStronglyMeasurable (crossMultiplier (I := I) (M := M) β k)
      (chartLebesgueMeasure (I := I) (M := M) β) :=
  aestronglyMeasurable_indicator_mul (I := I) (M := M) β
    (contDiffOn_euclidPartial_chartPushedRaw_chartAtlasPOU (I := I) (M := M) β k)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma crossMultiplier_mul_chartPushedRaw_eq_cutoffComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (β : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      chartPushedRaw I β
        (tensorChartComponentRaw (I := I) (M := M) g r s S β Idx Jdx) y =
    euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      cutoffComponentEuclid (I := I) (M := M) g r s S β Idx Jdx y := by
  classical
  set b : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y) with hb_def
  by_cases hker : y ∈ chartPouKernel (I := I) (M := M) β
  · have hb_support : b ∈ tsupport
        (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
      obtain ⟨e, ⟨z, hz_support, hz_eq⟩, he_eq⟩ := hker
      have hz_source : z ∈ (extChartAt I β).source := by
        rw [extChartAt_source]
        exact (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate
          I M) β hz_support
      have hb_z : b = z := by
        rw [hb_def, ← he_eq, toEuclidean.symm_apply_apply, ← hz_eq,
          (extChartAt I β).left_inv hz_source]
      rw [hb_z]; exact hz_support
    have hcut_one :
        ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) b = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) β hb_support
    have hcomp_eq :
        chartPushedRaw I β
            (tensorChartComponentRaw (I := I) (M := M) g r s S β Idx Jdx) y =
          cutoffComponentEuclid (I := I) (M := M) g r s S β Idx Jdx y := by
      rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy,
        cutoffComponentEuclid_apply_of_mem (I := I) (M := M) g r s S β Idx Jdx hy]
      unfold cutoffComponentScalar
      rw [← hb_def, hcut_one, one_mul]
    rw [hcomp_eq]
  · rw [euclidPartial_chartPushedRaw_chartAtlasPOU_eq_zero_off_chartPouKernel
      (I := I) (M := M) β k hker, zero_mul, zero_mul]

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_covDerivLowerOrderTerm_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (β : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) y *
        covDerivLowerOrderTerm (I := I) (M := M) g r s S β m Idx Jdx y =
      covDerivLowerOrderTerm (I := I) (M := M) g r s
        (pouSmul (I := I) (M := M) g r s β S) β m Idx Jdx y := by
  classical
  rw [covDerivLowerOrderTerm_def, covDerivLowerOrderTerm_def,
    chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [tensorChartComponentRaw_smul_pou (I := I) (M := M) g r s β S p.1 p.2]
  ring

open DifferentialGeometry.Analysis.Spectral in
noncomputable def covGradPouLeibnizCrossLimit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) β P₀ :
        EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem covGradPouLeibnizCrossLimit_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemLp (covGradPouLeibnizCrossLimit (I := I) (M := M)
        g r s i β P₀ k) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_crossMultiplier (I := I) (M := M) β k
  refine (memLp_bdd_mul (I := I) (M := M) β hC0 hC
    (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
    (Lp.memLp (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
      (tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i) β P₀))).ae_eq ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  change crossMultiplier (I := I) (M := M) β k y *
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) β P₀ :
        EuclN → ℝ) y =
    covGradPouLeibnizCrossLimit (I := I) (M := M) g r s i β P₀ k y
  unfold covGradPouLeibnizCrossLimit
  rw [crossMultiplier_eq (I := I) (M := M) β k y]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma cutoffComponent_smoothApprox_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s) :
    Filter.Tendsto
      (fun n => tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (((eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) : TensorL2 r s g) β P₀)
      atTop
      (𝓝 (i.fst.val •
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) β P₀)) := by
  classical
  have h_l2 :=
    ((TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous.tendsto _).comp
      (eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h_clm :=
    ((tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s β P₀).continuous.tendsto
      _).comp h_l2
  have h_term : ∀ n : ℕ,
      tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s β P₀
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (smoothToTensorH1Compl (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M) g r s i n))) =
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (((eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) : TensorL2 r s g) β P₀ := by
    intro n
    rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe (I := I) (M := M)
      g r s (eigenvectorSmoothApprox (I := I) (M := M) g r s i n),
      tensorL2ChartComponentCutoffCLM_apply]
  have h_lim :
      tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s β P₀
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) =
        i.fst.val •
          tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β P₀ := by
    have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
    have h_shadow :
        TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i) =
          i.fst.val •
            tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i := by
      have h_eq :=
        eigenvector_eq_resolvent_smul (I := I) (M := M) g r s i
      rw [h_eq, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
    rw [h_shadow, map_smul, tensorL2ChartComponentCutoffCLM_apply]
  simp only [Function.comp_def] at h_clm
  rw [h_lim] at h_clm
  exact h_clm.congr (fun n => h_term n)

private def crossTermApprox
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) : EuclN → ℝ :=
  fun y =>
    euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      chartPushedRaw I β
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor β P₀.1 P₀.2) y

private def crossTermCutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) : EuclN → ℝ :=
  fun y =>
    crossMultiplier (I := I) (M := M) β k y *
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (((eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) : TensorL2 r s g) β P₀ :
        EuclN → ℝ) y

omit [CompleteSpace E] in
private lemma crossTermCutoff_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    MemLp (crossTermCutoff (I := I) (M := M) g r s i β P₀ k n) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_crossMultiplier (I := I) (M := M) β k
  exact memLp_bdd_mul (I := I) (M := M) β hC0 hC
    (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
    (Lp.memLp (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
      (((eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor) : TensorL2 r s g) β P₀))

omit [CompleteSpace E] in
private lemma crossTermApprox_ae_eq_crossTermCutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    crossTermApprox (I := I) (M := M) g r s i β P₀ k n
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      crossTermCutoff (I := I) (M := M) g r s i β P₀ k n := by
  classical
  have h_coeFn :=
    tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn (I := I) (M := M)
      g r s (eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor β P₀
  have h_mem : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) β),
      y ∈ chartTargetEuclid (I := I) (M := M) β := by
    rw [chartLebesgueMeasure]
    exact ae_restrict_mem (chartTargetEuclid_measurableSet (I := I) (M := M) β)
  filter_upwards [h_coeFn, h_mem] with y hy_coe hy
  unfold crossTermApprox crossTermCutoff
  rw [crossMultiplier_mul_chartPushedRaw_eq_cutoffComponent
    (I := I) (M := M) g r s
    (eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    β P₀.1 P₀.2 k hy, crossMultiplier_eq (I := I) (M := M) β k y, hy_coe]

omit [CompleteSpace E] in
private lemma crossTermApprox_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    MemLp (crossTermApprox (I := I) (M := M) g r s i β P₀ k n) 2
      (chartLebesgueMeasure (I := I) (M := M) β) :=
  (crossTermCutoff_memLp (I := I) (M := M) g r s i β P₀ k n).ae_eq
    (crossTermApprox_ae_eq_crossTermCutoff (I := I) (M := M)
      g r s i β P₀ k n).symm

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem covGradPouLeibnizCrossLimit_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        ((crossTermApprox_memLp (I := I) (M := M)
          g r s i β P₀ k n).toLp
          (crossTermApprox (I := I) (M := M)
            g r s i β P₀ k n) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)))
      atTop
      (𝓝 ((covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β P₀ k).toLp
        (covGradPouLeibnizCrossLimit (I := I) (M := M)
          g r s i β P₀ k))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_crossMultiplier (I := I) (M := M) β k
  have h_smul :=
    (tendsto_bdd_mul (I := I) (M := M) β hC0 hC
      (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
      (cutoffComponent_smoothApprox_tendsto (I := I) (M := M)
        g r s i β P₀)).const_smul (i.fst.val)⁻¹
  have h_lim :
      (i.fst.val)⁻¹ •
          (memLp_bdd_mul (I := I) (M := M) β hC0 hC
            (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
            (Lp.memLp (i.fst.val •
              tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                (tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) β P₀))).toLp
            (fun y => crossMultiplier (I := I) (M := M) β k y *
              ((i.fst.val •
                tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                  (tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i) β P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y) =
        (covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
          g r s i β P₀ k).toLp
          (covGradPouLeibnizCrossLimit (I := I) (M := M)
            g r s i β P₀ k) := by
    apply Lp.ext
    refine (Lp.coeFn_smul (i.fst.val)⁻¹ _).trans ?_
    refine Filter.EventuallyEq.trans ?_
      (MemLp.coeFn_toLp (covGradPouLeibnizCrossLimit_memLp
        (I := I) (M := M) g r s i β P₀ k)).symm
    filter_upwards [MemLp.coeFn_toLp (memLp_bdd_mul (I := I) (M := M) β hC0 hC
      (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
      (Lp.memLp (i.fst.val •
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) β P₀))),
      Lp.coeFn_smul (i.fst.val)
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) β P₀)] with y hy_toLp hy_smul
    rw [Pi.smul_apply, hy_toLp, crossMultiplier_eq (I := I) (M := M) β k y,
      hy_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold covGradPouLeibnizCrossLimit
    have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
    field_simp
  rw [h_lim] at h_smul
  refine h_smul.congr' (Filter.Eventually.of_forall (fun n => ?_))
  congr 1
  exact (MemLp.toLp_congr _ _
    (crossTermApprox_ae_eq_crossTermCutoff (I := I) (M := M)
      g r s i β P₀ k n)).symm

omit [CompleteSpace E] in
private lemma covGrad_chartComponent_ae_decompose
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1)) (n : ℕ) :
    tensorChartComponent (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β Q'.1 Q'.2
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      fun y =>
        euclidPartial (E := E) (Q'.2 0)
            (tensorChartComponent (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor β Q'.1
              (Matrix.vecTail Q'.2)) y
          - crossTermApprox (I := I) (M := M) g r s i β
              (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n y
          + covDerivLowerOrderTerm (I := I) (M := M) g r s
              (pouSmul (I := I) (M := M) g r s β
                (eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor) β (Q'.2 0) Q'.1
              (Matrix.vecTail Q'.2) y := by
  classical
  rw [chartLebesgueMeasure]
  refine (ae_restrict_iff'
    (chartTargetEuclid_measurableSet (I := I) (M := M) β)).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  set S : SmoothCcTensor g r s :=
    (eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    with hS_def
  rw [tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s S) β
    Q'.1 Q'.2 hy]
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β
      (tensorChartComponentRaw (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s S) β Q'.1 Q'.2) hy,
    tensorChartComponentRaw_covGrad (I := I) (M := M) g r s S β
      Q'.1 Q'.2 hy, mul_add]
  rw [chartPushedRaw_pou_mul_euclidPartial_eq (I := I) (M := M) g r s S β
    Q'.1 (Matrix.vecTail Q'.2) (Q'.2 0) hy]
  rw [chartPushedRaw_pou_mul_covDerivLowerOrderTerm_eq (I := I) (M := M)
    g r s S β (Q'.2 0) Q'.1 (Matrix.vecTail Q'.2) hy]
  simp only [crossTermApprox]
  ring

omit [CompleteSpace E] in
private lemma principalTerm_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1))
    (hf : ∀ n : ℕ, MemLp
      (euclidPartial (E := E) (Q'.2 0)
        (tensorChartComponent (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor β Q'.1
          (Matrix.vecTail Q'.2))) 2
      (chartLebesgueMeasure (I := I) (M := M) β)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ • (hf n).toLp _)
      atTop
      (𝓝 (eigenvectorChartPartialLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))) := by
  classical
  refine (eigenvectorChartPartialLp_tendsto (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).congr'
    (Filter.Eventually.of_forall (fun n => ?_))
  rw [eigenvectorChartPartialLp_approx_eq (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n]
  congr 1
  exact MemLp.toLp_congr _ _
    (chosenWeakPartialOrZero_tensorChartComponent_ae_eq (I := I) (M := M)
      g r s (eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor β Q'.1 (Matrix.vecTail Q'.2)
      (Q'.2 0))

omit [CompleteSpace E] in
private lemma christoffelTerm_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1))
    (hf : ∀ n : ℕ, MemLp
      (covDerivLowerOrderTerm (I := I) (M := M) g r s
        (pouSmul (I := I) (M := M) g r s β
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β (Q'.2 0) Q'.1
        (Matrix.vecTail Q'.2)) 2
      (chartLebesgueMeasure (I := I) (M := M) β)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ • (hf n).toLp _)
      atTop
      (𝓝 ((covGradChristoffelLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
        (covGradChristoffelLimit (I := I) (M := M)
          g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))) := by
  classical
  refine (covGradChristoffel_tendsto (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).congr'
    (Filter.Eventually.of_forall (fun n => ?_))
  congr 1

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma covGrad_chartComponent_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          ((covGrad (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor :
            SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g) β Q')
      atTop
      (𝓝 ((i.fst.val)⁻¹ •
        tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M)
              g r s i)) β Q')) := by
  classical
  have h1 :=
    ((tensorCovGradL2Compl (I := I) (M := M) g r s).continuous.tendsto _).comp
      (eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h2 :=
    ((tensorL2ChartComponentCLM (I := I) (M := M) g r (s + 1) β Q').continuous.tendsto
      _).comp h1
  have h_smul := h2.const_smul (i.fst.val)⁻¹
  simp only [Function.comp_def] at h_smul
  refine h_smul.congr (fun n => ?_)
  rw [tensorL2ChartComponentCLM_apply,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe (I := I) (M := M)
      g r s (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorCovGrad_pou_chartComponent_ae_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1)) :
    (((i.fst.val)⁻¹ •
        tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M)
              g r s i)) β Q' :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y =>
        eigenvectorChartWeakPartial (I := I) (M := M) g r s i β
            (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) y
          - covGradPouLeibnizCrossLimit (I := I) (M := M) g r s i β
              (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) y
          + covGradChristoffelLimit (I := I) (M := M) g r s i β
              (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) y) := by
  classical
  have hf1 : ∀ n : ℕ, MemLp
      (euclidPartial (E := E) (Q'.2 0)
        (tensorChartComponent (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor β Q'.1
          (Matrix.vecTail Q'.2))) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    (chosenWeakPartialOrZero_tensorChartComponent_memLp (I := I) (M := M) g r s
      (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
      β Q'.1 (Matrix.vecTail Q'.2) (Q'.2 0)).ae_eq
      (chosenWeakPartialOrZero_tensorChartComponent_ae_eq (I := I) (M := M)
        g r s (eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor β Q'.1 (Matrix.vecTail Q'.2)
        (Q'.2 0))
  have hf2 : ∀ n : ℕ, MemLp
      (crossTermApprox (I := I) (M := M) g r s i β
        (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    crossTermApprox_memLp (I := I) (M := M) g r s i β
      (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n
  have hf3 : ∀ n : ℕ, MemLp
      (covDerivLowerOrderTerm (I := I) (M := M) g r s
        (pouSmul (I := I) (M := M) g r s β
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β (Q'.2 0) Q'.1
        (Matrix.vecTail Q'.2)) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    covDerivLowerOrderTerm_pouSmul_memLp (I := I) (M := M) g r s i β
      (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n
  have hfA : ∀ n : ℕ, MemLp
      (tensorChartComponent (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β Q'.1 Q'.2) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    tensorChartComponent_memLp (I := I) (M := M) g r (s + 1)
      (covGrad (I := I) (M := M) g r s
        (eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) β Q'.1 Q'.2
  have h_tendsto_A :=
    covGrad_chartComponent_tendsto (I := I) (M := M) g r s i β Q'
  have h_term : ∀ n : ℕ,
      (i.fst.val)⁻¹ •
          tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
            ((covGrad (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor :
              SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g) β Q' =
        ((i.fst.val)⁻¹ • (hf1 n).toLp _ -
            (i.fst.val)⁻¹ • (hf2 n).toLp _) +
          (i.fst.val)⁻¹ • (hf3 n).toLp _ := by
    intro n
    apply Lp.ext
    have h_decomp := covGrad_chartComponent_ae_decompose (I := I) (M := M)
      g r s i β Q' n
    have h_lhs :
        (((i.fst.val)⁻¹ •
            tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
              ((covGrad (I := I) (M := M) g r s
                (eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor :
                SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g) β Q' :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
          =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
          fun y => (i.fst.val)⁻¹ •
            tensorChartComponent (I := I) (M := M) g r (s + 1)
              (covGrad (I := I) (M := M) g r s
                (eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor) β Q'.1 Q'.2 y := by
      filter_upwards [Lp.coeFn_smul (i.fst.val)⁻¹
          (tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
            ((covGrad (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor :
              SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g) β Q'),
        tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M)
          g r (s + 1) (covGrad (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor) β Q'] with y hy_smul hy_comp
      rw [hy_smul, Pi.smul_apply, hy_comp]
    have h_rhs :
        ((((i.fst.val)⁻¹ • (hf1 n).toLp _ -
              (i.fst.val)⁻¹ • (hf2 n).toLp _) +
            (i.fst.val)⁻¹ • (hf3 n).toLp _ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
          =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
          fun y => (i.fst.val)⁻¹ •
            ((euclidPartial (E := E) (Q'.2 0)
                  (tensorChartComponent (I := I) (M := M) g r s
                    (eigenvectorSmoothApprox (I := I) (M := M)
                      g r s i n).toCcTensor β Q'.1
                    (Matrix.vecTail Q'.2)) y -
                crossTermApprox (I := I) (M := M) g r s i β
                  (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n y) +
              covDerivLowerOrderTerm (I := I) (M := M) g r s
                (pouSmul (I := I) (M := M) g r s β
                  (eigenvectorSmoothApprox (I := I) (M := M)
                    g r s i n).toCcTensor) β (Q'.2 0) Q'.1
                (Matrix.vecTail Q'.2) y) := by
      filter_upwards [Lp.coeFn_add ((i.fst.val)⁻¹ • (hf1 n).toLp _ -
          (i.fst.val)⁻¹ • (hf2 n).toLp _) ((i.fst.val)⁻¹ • (hf3 n).toLp _),
        Lp.coeFn_sub ((i.fst.val)⁻¹ • (hf1 n).toLp _)
          ((i.fst.val)⁻¹ • (hf2 n).toLp _),
        Lp.coeFn_smul (i.fst.val)⁻¹ ((hf1 n).toLp _),
        Lp.coeFn_smul (i.fst.val)⁻¹ ((hf2 n).toLp _),
        Lp.coeFn_smul (i.fst.val)⁻¹ ((hf3 n).toLp _),
        MemLp.coeFn_toLp (hf1 n), MemLp.coeFn_toLp (hf2 n),
        MemLp.coeFn_toLp (hf3 n)]
        with y ha hs hm1 hm2 hm3 ht1 ht2 ht3
      rw [ha, Pi.add_apply, hs, Pi.sub_apply, hm1, hm2, hm3, Pi.smul_apply,
        Pi.smul_apply, Pi.smul_apply, ht1, ht2, ht3]
      simp only [smul_eq_mul]
      ring
    refine h_lhs.trans (Filter.EventuallyEq.trans ?_ h_rhs.symm)
    filter_upwards [h_decomp] with y hy_decomp
    rw [hy_decomp]
  rw [show (fun n => (i.fst.val)⁻¹ •
        tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          ((covGrad (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor :
            SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g) β Q') =
      (fun n => ((i.fst.val)⁻¹ • (hf1 n).toLp _ -
          (i.fst.val)⁻¹ • (hf2 n).toLp _) +
        (i.fst.val)⁻¹ • (hf3 n).toLp _) from funext h_term] at h_tendsto_A
  have h_lim1 := principalTerm_tendsto (I := I) (M := M)
    g r s i β Q' hf1
  have h_lim2 := covGradPouLeibnizCrossLimit_tendsto (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)
  have h_lim3 := christoffelTerm_tendsto (I := I) (M := M)
    g r s i β Q' hf3
  have h_lim2' : Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ • (hf2 n).toLp _) atTop
      (𝓝 ((covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
        (covGradPouLeibnizCrossLimit (I := I) (M := M)
          g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))) := by
    refine h_lim2.congr (fun n => ?_)
    congr 1
  have h_lim_sum :
      Filter.Tendsto
        (fun n => ((i.fst.val)⁻¹ • (hf1 n).toLp _ -
            (i.fst.val)⁻¹ • (hf2 n).toLp _) +
          (i.fst.val)⁻¹ • (hf3 n).toLp _) atTop
        (𝓝 ((eigenvectorChartPartialLp (I := I) (M := M)
              g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) -
            (covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
              g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
              (covGradPouLeibnizCrossLimit (I := I) (M := M)
                g r s i β (Q'.1, Matrix.vecTail Q'.2)
                (Q'.2 0))) +
          (covGradChristoffelLimit_memLp (I := I) (M := M)
            g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
            (covGradChristoffelLimit (I := I) (M := M)
              g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))) :=
    (h_lim1.sub h_lim2').add h_lim3
  have h_eq := tendsto_nhds_unique h_tendsto_A h_lim_sum
  apply Lp.ext_iff.mp at h_eq
  refine h_eq.trans ?_
  have h_w := MemLp.coeFn_toLp (covGradPouLeibnizCrossLimit_memLp
    (I := I) (M := M) g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))
  have h_c := MemLp.coeFn_toLp (covGradChristoffelLimit_memLp
    (I := I) (M := M) g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))
  filter_upwards [Lp.coeFn_add
      (eigenvectorChartPartialLp (I := I) (M := M) g r s i β
        (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) -
      (covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp _)
      ((covGradChristoffelLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp _),
    Lp.coeFn_sub
      (eigenvectorChartPartialLp (I := I) (M := M) g r s i β
        (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))
      ((covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp _),
    h_w, h_c] with y hy_add hy_sub hy_w hy_c
  rw [hy_add, Pi.add_apply, hy_sub, Pi.sub_apply, hy_w, hy_c]
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnityChartComponent.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnitySobolevRegularity.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open Analysis.Laplacian.SmoothFChartResidualBilinearBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_of_hasWeakPartialDeriv
    {K : ℕ} {Ω : Set EuclN} (hΩ : IsOpen Ω)
    {k : Fin (Module.finrank ℝ E)} {gfun u : EuclN → ℝ}
    (hg_weak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k gfun u Ω)
    (hg_local : LocallyIntegrable gfun ((volume : Measure EuclN).restrict Ω))
    (hu : MemWkp (d := Module.finrank ℝ E) (K + 1) 2 u Ω) :
    MemWkp (d := Module.finrank ℝ E) K 2 gfun Ω := by
  classical
  have hu_W1 : DeGiorgi.MemW1p 2 u Ω := hu.memW1p
  have h_chosen_weak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k u Ω) u Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem (d := Module.finrank ℝ E) hu_W1 k
  have h_chosen_local : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k u Ω)
      ((volume : Measure EuclN).restrict Ω) :=
    (chosenWeakPartialOrZero_memLp_of_mem (d := Module.finrank ℝ E) hu_W1 k).locallyIntegrable
      (by norm_num)
  have h_ae : gfun =ᵐ[(volume : Measure EuclN).restrict Ω]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k u Ω :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq (d := Module.finrank ℝ E) hΩ
      hg_weak h_chosen_weak hg_local h_chosen_local
  have h_chosen_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k u Ω) Ω :=
    hu.chosenWeakPartial_mem k
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ h_ae).mpr h_chosen_memWkp

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_coef_mul_factor
    (β : M) (K : ℕ)
    {coef factor : EuclN → ℝ}
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) β))
    (hfactor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 factor
      (chartTargetEuclid (I := I) (M := M) β))
    (hfactor_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) β),
      y ∉ chartPouKernel (I := I) (M := M) β → factor y = 0) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) β
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  set Kβ : Set EuclN := chartPouKernel (I := I) (M := M) β with hKβ_def
  have hKβ_compact : IsCompact Kβ := chartPouKernel_isCompact (I := I) (M := M) β
  have hKβ_in_Ω : Kβ ⊆ Ω :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) β
  obtain ⟨δ, χ, hδ_pos, hδ_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      hKβ_compact hΩ_open hKβ_in_Ω
  have hχ_coef_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * coef y) := by
    have h_open_compl : IsOpen ((tsupport χ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_support : y ∈ tsupport χ
    · have hy_chart : y ∈ Ω := hχ_tsupp hy_support
      exact hχ_smooth.contDiffAt.mul
        ((hcoef_chart y hy_chart).contDiffAt (hΩ_open.mem_nhds hy_chart))
    · have h_eq_zero : (fun y => χ y * coef y)
          =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [h_open_compl.mem_nhds hy_support] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h_eq_zero
  have hχ_coef_cs : HasCompactSupport (fun y => χ y * coef y) :=
    HasCompactSupport.mul_right hχ_cs
  obtain ⟨C, _hC_nn, hC_bd⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hχ_coef_smooth hχ_coef_cs K
  have h_prod_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (χ y * coef y) * factor y) Ω :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hχ_coef_smooth
      (fun j _hj y _hy => hC_bd y j _hj) hfactor_memWkp
  set Cδ : Set EuclN := Metric.cthickening δ Kβ with hCδ_def
  have hCδ_closed : IsClosed Cδ := Metric.isClosed_cthickening
  have hCδ_meas : MeasurableSet Cδ := hCδ_closed.measurableSet
  have hfactor_ae_zero' : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
      y ∉ Kβ → factor y = 0 := by
    have h := hfactor_ae_zero
    rw [chartLebesgueMeasure] at h
    exact h
  have h_eq_on_inter : (fun y => (χ y * coef y) * factor y)
      =ᵐ[(volume : Measure EuclN).restrict (Ω ∩ Cδ)]
      (fun y => coef y * factor y) := by
    refine (ae_restrict_iff' (hΩ_meas.inter hCδ_meas)).mpr ?_
    refine Filter.Eventually.of_forall fun y hy => ?_
    have hχy : χ y = 1 := hχ_one y hy.2
    change (χ y * coef y) * factor y = coef y * factor y
    rw [hχy]; ring
  have hKβ_in_Cδ : Kβ ⊆ Cδ := Metric.self_subset_cthickening _
  have h_eq_on_diff : (fun y => (χ y * coef y) * factor y)
      =ᵐ[(volume : Measure EuclN).restrict (Ω \ Cδ)]
      (fun y => coef y * factor y) := by
    have h_diff_in_Ω : (volume : Measure EuclN).restrict (Ω \ Cδ) ≤
        (volume : Measure EuclN).restrict Ω :=
      Measure.restrict_mono Set.sdiff_subset le_rfl
    have h_factor_diff : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Cδ)),
        factor y = 0 := by
      have h_lift : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Cδ)),
          y ∉ Kβ → factor y = 0 :=
        (Measure.absolutelyContinuous_of_le h_diff_in_Ω).ae_le hfactor_ae_zero'
      have h_off : ∀ᵐ _y ∂((volume : Measure EuclN).restrict (Ω \ Cδ)),
          _y ∈ Ω \ Cδ := ae_restrict_mem (hΩ_meas.diff hCδ_meas)
      filter_upwards [h_lift, h_off] with y hy hy_mem
      exact hy (fun hyK => hy_mem.2 (hKβ_in_Cδ hyK))
    filter_upwards [h_factor_diff] with y hy
    show (χ y * coef y) * factor y = coef y * factor y
    rw [hy]; ring
  have h_diff_meas : MeasurableSet (Ω \ Cδ) := hΩ_meas.diff hCδ_meas
  have h_cover : Ω = (Ω ∩ Cδ) ∪ (Ω \ Cδ) := by
    ext y; constructor
    · intro hy
      by_cases h : y ∈ Cδ
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have h_disj : Disjoint (Ω ∩ Cδ) (Ω \ Cδ) :=
    Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
  have h_ae_eq : (fun y => (χ y * coef y) * factor y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => coef y * factor y) := by
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Cδ) ∪ (Ω \ Cδ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, Measure.restrict_union h_disj h_diff_meas]
    exact (ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).mp h_prod_memWkp

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma eigenvectorVec_pou_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (N : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) N 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (Q : TensorCompIdx (E := E) r s) :
    MemWkp (d := Module.finrank ℝ E) N 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) β
  have h_res : MemWkp (d := Module.finrank ℝ E) N 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω :=
    h_pou_phi β Q
  have h_chart_eq := eigenvector_chartComponent_eq (I := I) (M := M)
    g r s i β Q
  have h_ae : (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          i) β Q :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => (i.fst.val)⁻¹ *
        ((tensorL2ChartComponent (I := I) (M := M) g r s
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) := by
    have h_smul := Lp.coeFn_smul (i.fst.val)⁻¹
      (tensorL2ChartComponent (I := I) (M := M) g r s
        (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q)
    have h_smul' : (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
        (fun y => (i.fst.val)⁻¹ •
          ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) := by
      rw [h_chart_eq]
      exact h_smul
    have h_smul'' : (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        =ᵐ[(volume : Measure EuclN).restrict Ω]
        (fun y => (i.fst.val)⁻¹ •
          ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
            EuclN → ℝ) y) := h_smul'
    filter_upwards [h_smul''] with y hy
    rw [hy, smul_eq_mul]
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae).mpr
    (MemWkp.const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_res (i.fst.val)⁻¹)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma eigenvectorChartWeakPartial_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartWeakPartial (I := I) (M := M) g r s i β P k)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) β
  have hu : MemWkp (d := Module.finrank ℝ E) (K + 1) 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω :=
    eigenvectorVec_pou_memWkp (I := I) (M := M) g r s i (K + 1)
      h_pou_phi β P
  have hg_weak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
      (eigenvectorChartWeakPartial (I := I) (M := M) g r s i β P k)
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω :=
    eigenvectorChartWeakPartial_hasWeakPartialDeriv (I := I) (M := M)
      g r s i β P k
  have hg_local : LocallyIntegrable
      (eigenvectorChartWeakPartial (I := I) (M := M) g r s i β P k)
      ((volume : Measure EuclN).restrict Ω) := by
    have h_memLp : MemLp (eigenvectorChartWeakPartial (I := I)
        (M := M) g r s i β P k) 2
        ((volume : Measure EuclN).restrict Ω) := by
      rw [eigenvectorChartWeakPartial]
      exact Lp.memLp _
    exact h_memLp.locallyIntegrable (by norm_num)
  exact memWkp_of_hasWeakPartialDeriv (K := K) hΩ_open hg_weak hg_local hu

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma covGradPouLeibnizCrossLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (covGradPouLeibnizCrossLimit (I := I) (M := M) g r s i β P k)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) β
  have hpou_support : tsupport
      ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H β).source :=
    chartAtlasPOU_isSubordinate I M β
  have hpou_pushed_smooth : ContDiff ℝ ∞
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :=
    Analysis.Laplacian.SmoothFChartResidualBilinearBound.chartPushedRaw_contDiff
      (I := I) (M := M)
      (chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯).contMDiff hpou_support
  have hpou_pushed_cs : HasCompactSupport
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :=
    chartPushedRaw_smooth_hasCompactSupport_local
      (I := I) (M := M) hpou_support
  have hmult_smooth : ContDiff ℝ ∞
      (euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))) :=
    euclidPartial_contDiff (E := E) hpou_pushed_smooth k
  have hmult_smooth' : ContDiff ℝ (⊤ : ℕ∞)
      (euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))) :=
    hmult_smooth
  have hmult_cs : HasCompactSupport
      (euclidPartial (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))) := by
    apply HasCompactSupport.of_support_subset_isCompact hpou_pushed_cs
    intro y hy
    by_contra hy_off
    exact hy (by
      have h := euclidPartial_def (E := E) k
        (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y
      have hopen : IsOpen ((tsupport
          (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl
      have hevt : (chartPushedRaw I β
            ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))
          =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hy_off)
          (fun z hz => image_eq_zero_of_notMem_tsupport hz)
      rw [h, hevt.fderiv_eq]
      simp)
  obtain ⟨C, _hC_nn, hC_bd⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hmult_smooth' hmult_cs K
  have hcutoff_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω :=
    tensorL2ChartComponentCutoff_memWkp_of_pou (I := I) (M := M) g r s
      (tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
      β P K
      (fun β' Q' => eigenvectorVec_pou_memWkp (I := I) (M := M)
        g r s i K
        (fun β'' Q'' => (h_pou_phi β'' Q'').le_of_le (Nat.le_succ K)) β' Q')
  have h_prod : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        euclidPartial (E := E) k
            (chartPushedRaw I β
              ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
          ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hmult_smooth'
      (fun j _hj y _hy => hC_bd y j _hj) hcutoff_memWkp
  change MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        euclidPartial (E := E) k
            (chartPushedRaw I β
              ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
          ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω
  exact h_prod

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma covGradChristoffelLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (covGradChristoffelLimit (I := I) (M := M) g r s i β P k)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) β
  have h_summand : ∀ p : TensorCompIdx (E := E) r s,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y =>
          Set.indicator (chartPouKernel (I := I) (M := M) β)
              (covDerivLowerOrderCoeff (I := I) (M := M)
                g r s β k P.1 p.1 P.2 p.2) y *
            (tensorL2ChartComponent (I := I) (M := M) g r s
              (tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β p :
              EuclN → ℝ) y) Ω := by
    intro p
    have hfactor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω :=
      eigenvectorVec_pou_memWkp (I := I) (M := M)
        g r s i K
        (fun β' Q' => (h_pou_phi β' Q').le_of_le (Nat.le_succ K)) β p
    have hfactor_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) β),
        y ∉ chartPouKernel (I := I) (M := M) β →
          (tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β p :
            EuclN → ℝ) y = 0 :=
      tensorL2ChartComponent_ae_zero_off_chartPouKernel (I := I) (M := M)
        g r s (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) β p
    have h_no_indicator : MemWkp (d := Module.finrank ℝ E) K 2
        (fun y =>
          covDerivLowerOrderCoeff (I := I) (M := M)
              g r s β k P.1 p.1 P.2 p.2 y *
            (tensorL2ChartComponent (I := I) (M := M) g r s
              (tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β p :
              EuclN → ℝ) y) Ω :=
      memWkp_coef_mul_factor (I := I) (M := M) β K
        (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
          g r s β k P.1 p.1 P.2 p.2)
        hfactor_memWkp hfactor_ae_zero
    have h_ae : (fun y =>
          covDerivLowerOrderCoeff (I := I) (M := M)
              g r s β k P.1 p.1 P.2 p.2 y *
            (tensorL2ChartComponent (I := I) (M := M) g r s
              (tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β p :
              EuclN → ℝ) y)
        =ᵐ[(volume : Measure EuclN).restrict Ω]
        (fun y =>
          Set.indicator (chartPouKernel (I := I) (M := M) β)
              (covDerivLowerOrderCoeff (I := I) (M := M)
                g r s β k P.1 p.1 P.2 p.2) y *
            (tensorL2ChartComponent (I := I) (M := M) g r s
              (tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β p :
              EuclN → ℝ) y) := by
      have hfactor_ae_zero' : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
          y ∉ chartPouKernel (I := I) (M := M) β →
            (tensorL2ChartComponent (I := I) (M := M) g r s
              (tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β p :
              EuclN → ℝ) y = 0 := hfactor_ae_zero
      filter_upwards [hfactor_ae_zero'] with y hy
      by_cases hyK : y ∈ chartPouKernel (I := I) (M := M) β
      · rw [Set.indicator_of_mem hyK]
      · rw [Set.indicator_of_notMem hyK, zero_mul, hy hyK, mul_zero]
    exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae).mp h_no_indicator
  have h_sum : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ p : TensorCompIdx (E := E) r s,
        Set.indicator (chartPouKernel (I := I) (M := M) β)
            (covDerivLowerOrderCoeff (I := I) (M := M)
              g r s β k P.1 p.1 P.2 p.2) y *
          (tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β p :
            EuclN → ℝ) y) Ω := by
    classical
    induction (Finset.univ : Finset (TensorCompIdx (E := E) r s))
        using Finset.induction with
    | empty =>
        simpa using MemWkp_zero_fun (d := Module.finrank ℝ E)
          (k := K) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open
    | insert a t ha ih =>
        have h_eq : (fun y => ∑ p ∈ insert a t,
              Set.indicator (chartPouKernel (I := I) (M := M) β)
                  (covDerivLowerOrderCoeff (I := I) (M := M)
                    g r s β k P.1 p.1 P.2 p.2) y *
                (tensorL2ChartComponent (I := I) (M := M) g r s
                  (tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i)
                  β p : EuclN → ℝ) y) =
            (fun y =>
              (Set.indicator (chartPouKernel (I := I) (M := M) β)
                  (covDerivLowerOrderCoeff (I := I) (M := M)
                    g r s β k P.1 a.1 P.2 a.2) y *
                (tensorL2ChartComponent (I := I) (M := M) g r s
                  (tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i)
                  β a : EuclN → ℝ) y) +
              ∑ p ∈ t,
                Set.indicator (chartPouKernel (I := I) (M := M) β)
                    (covDerivLowerOrderCoeff (I := I) (M := M)
                      g r s β k P.1 p.1 P.2 p.2) y *
                  (tensorL2ChartComponent (I := I) (M := M) g r s
                    (tensorResolventEigenbasisVec (I := I) (M := M)
                      (tensorResolventL2_isCompactOperator (I := I)
                        (M := M) g r s) i)
                    β p : EuclN → ℝ) y) := by
          funext y
          rw [Finset.sum_insert ha]
        rw [h_eq]
        exact MemWkp.add (d := Module.finrank ℝ E)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open (h_summand a) ih
  change MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ p : TensorCompIdx (E := E) r s,
        Set.indicator (chartPouKernel (I := I) (M := M) β)
            (covDerivLowerOrderCoeff (I := I) (M := M)
              g r s β k P.1 p.1 P.2 p.2) y *
          (tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β p :
            EuclN → ℝ) y) Ω
  exact h_sum

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorCovGrad_pou_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q' :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) β with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) β
  set P : TensorCompIdx (E := E) r s := (Q'.1, Matrix.vecTail Q'.2) with hP_def
  have h1 : MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartWeakPartial (I := I) (M := M)
        g r s i β P (Q'.2 0)) Ω :=
    eigenvectorChartWeakPartial_memWkp (I := I) (M := M)
      g r s i K h_pou_phi β P (Q'.2 0)
  have h2 : MemWkp (d := Module.finrank ℝ E) K 2
      (covGradPouLeibnizCrossLimit (I := I) (M := M)
        g r s i β P (Q'.2 0)) Ω :=
    covGradPouLeibnizCrossLimit_memWkp (I := I) (M := M)
      g r s i K h_pou_phi β P (Q'.2 0)
  have h3 : MemWkp (d := Module.finrank ℝ E) K 2
      (covGradChristoffelLimit (I := I) (M := M)
        g r s i β P (Q'.2 0)) Ω :=
    covGradChristoffelLimit_memWkp (I := I) (M := M)
      g r s i K h_pou_phi β P (Q'.2 0)
  have h_sum : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        eigenvectorChartWeakPartial (I := I) (M := M)
            g r s i β P (Q'.2 0) y
          - covGradPouLeibnizCrossLimit (I := I) (M := M)
              g r s i β P (Q'.2 0) y
          + covGradChristoffelLimit (I := I) (M := M)
              g r s i β P (Q'.2 0) y) Ω :=
    MemWkp.add (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open
      (MemWkp.sub (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h1 h2) h3
  have h_ae := eigenvectorCovGrad_pou_chartComponent_ae_eq
    (I := I) (M := M) g r s i β Q'
  have h_smul := Lp.coeFn_smul (i.fst.val)⁻¹
    (tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
      (tensorCovGradL2Compl (I := I) (M := M) g r s
        (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q')
  have h_scaled : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (i.fst.val)⁻¹ *
        ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q' :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) Ω := by
    refine (MemWkp_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open ?_).mpr h_sum
    have h_combined : (fun y => (i.fst.val)⁻¹ *
          ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
            (tensorCovGradL2Compl (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q' : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
            EuclN → ℝ) y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
        (fun y =>
          eigenvectorChartWeakPartial (I := I) (M := M)
              g r s i β P (Q'.2 0) y
            - covGradPouLeibnizCrossLimit (I := I) (M := M)
                g r s i β P (Q'.2 0) y
            + covGradChristoffelLimit (I := I) (M := M)
                g r s i β P (Q'.2 0) y) := by
      filter_upwards [h_smul, h_ae] with y hy_smul hy_ae
      rw [← hy_ae, hy_smul, Pi.smul_apply, smul_eq_mul]
    exact h_combined
  have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
  have h_rescaled : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => i.fst.val * ((i.fst.val)⁻¹ *
        ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q' :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)) Ω :=
    MemWkp.const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_scaled i.fst.val
  have h_final_eq : (fun y => i.fst.val * ((i.fst.val)⁻¹ *
        ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q' :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)) =
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q' :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) := by
    funext y
    rw [mul_inv_cancel_left₀ hμ_ne]
  rw [h_final_eq] at h_rescaled
  exact h_rescaled

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/PartitionOfUnitySobolevRegularity.lean ======
