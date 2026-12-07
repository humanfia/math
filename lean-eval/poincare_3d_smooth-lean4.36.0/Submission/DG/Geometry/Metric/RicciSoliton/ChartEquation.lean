-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/ContDiff/AffineDerivative.lean, DifferentialGeometry/Analysis/Calculus/ContDiff/AffineHessian.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartRegularity.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Basis.Bilinear
import Submission.DG.Geometry.Metric.RicciSoliton.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/ContDiff/AffineDerivative.lean ======
section



namespace DifferentialGeometry.Analysis.Calculus

open scoped ContDiff

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem contDiffOn_succ_of_fderiv_eq_add_clm_apply
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn 𝕜 f U)
    {A : E → E →L[𝕜] F} {Γ : E → F →L[𝕜] E →L[𝕜] F}
    (heq : Set.EqOn (fderiv 𝕜 f) (fun x => A x + Γ x (f x)) U)
    (n : ℕ) (hA : ContDiffOn 𝕜 n A U) (hΓ : ContDiffOn 𝕜 n Γ U) :
    ContDiffOn 𝕜 (n + 1) f U := by
  revert hA hΓ
  induction n with
  | zero =>
    intro hA hΓ
    have hfzero : ContDiffOn 𝕜 0 f U := contDiffOn_zero.mpr hf.continuousOn
    have hdf : ContDiffOn 𝕜 0 (fderiv 𝕜 f) U :=
      (hA.add (hΓ.clm_apply hfzero)).congr heq
    exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hf, by simp, hdf⟩
  | succ n ih =>
    intro hA hΓ
    have hfprev : ContDiffOn 𝕜 (n + 1) f U :=
      ih (hA.of_le (by exact_mod_cast Nat.le_succ n))
        (hΓ.of_le (by exact_mod_cast Nat.le_succ n))
    have hdf : ContDiffOn 𝕜 (n + 1) (fderiv 𝕜 f) U :=
      (hA.add (hΓ.clm_apply hfprev)).congr heq
    exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hf, by simp, hdf⟩

theorem contDiffOn_of_fderiv_eq_add_clm_apply
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn 𝕜 f U)
    {A : E → E →L[𝕜] F} {Γ : E → F →L[𝕜] E →L[𝕜] F}
    (heq : Set.EqOn (fderiv 𝕜 f) (fun x => A x + Γ x (f x)) U)
    (hA : ContDiffOn 𝕜 ∞ A U) (hΓ : ContDiffOn 𝕜 ∞ Γ U) :
    ContDiffOn 𝕜 ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  cases n with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ n =>
    exact contDiffOn_succ_of_fderiv_eq_add_clm_apply hU hf heq n
      (contDiffOn_infty.mp hA n) (contDiffOn_infty.mp hΓ n)

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/ContDiff/AffineDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/ContDiff/AffineHessian.lean ======
section



namespace DifferentialGeometry.Analysis.Calculus

open scoped ContDiff

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_of_affine_hessian_components
    (b : Module.Basis ι ℝ E) {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : DifferentiableOn ℝ u U)
    (hdu : DifferentiableOn ℝ (fderiv ℝ u) U)
    {A : ι → ι → E → ℝ} {Γ : ι → ι → ι → E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U)
    (heq : ∀ y ∈ U, ∀ i j,
      fderiv ℝ (fderiv ℝ u) y (b i) (b j) =
        A i j y + ∑ k, Γ i j k y * fderiv ℝ u y (b k)) :
    ContDiffOn ℝ ∞ u U := by
  classical
  let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup
      ((E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ
      ((E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let c : ι → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let q : ι → ι → E →L[ℝ] E →L[ℝ] ℝ := fun i j =>
    (c i).smulRight (c j)
  let r : ι → ι → ι → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    fun i j k => (ContinuousLinearMap.apply ℝ ℝ (b k)).smulRight (q i j)
  let a : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun y => ∑ i, ∑ j, A i j y • q i j
  let γ : E → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    fun y => ∑ i, ∑ j, ∑ k, Γ i j k y • r i j k
  have hq : ∀ i j, ContDiffOn ℝ ∞ (fun _ : E => q i j) U :=
    fun i j => contDiffOn_const
  have hr : ∀ i j k, ContDiffOn ℝ ∞ (fun _ : E => r i j k) U :=
    fun i j k => contDiffOn_const
  have ha : ContDiffOn ℝ ∞ a U := by
    dsimp only [a]
    exact ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun j _ => (hA i j).smul (hq i j)
  have hγ : ContDiffOn ℝ ∞ γ U := by
    dsimp only [γ]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ContDiffOn.sum fun k _ => (hΓ i j k).smul (hr i j k)
  have hc_apply (i p : ι) : c i (b p) = if p = i then 1 else 0 := by
    simp [c, Module.Basis.coord_apply, Finsupp.single_apply]
  have hA_apply (y : E) (i j : ι) : a y (b i) (b j) = A i j y := by
    simp [a, q, c, sum_apply, smul_apply, hc_apply, smul_eq_mul, mul_ite]
  have hΓ_apply (y : E) (v : E →L[ℝ] ℝ) (i j : ι) :
      γ y v (b i) (b j) = ∑ k, Γ i j k y * v (b k) := by
    simp [γ, r, q, c, sum_apply, smul_apply, hc_apply, smul_eq_mul, mul_ite]
  have hderiv : Set.EqOn (fderiv ℝ (fderiv ℝ u))
      (fun y => a y + γ y (fderiv ℝ u y)) U := by
    intro y hy
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change fderiv ℝ (fderiv ℝ u) y (b i) (b j) =
      (a y + γ y (fderiv ℝ u y)) (b i) (b j)
    simpa only [add_apply, hA_apply, hΓ_apply] using heq y hy i j
  have hdu_smooth : ContDiffOn ℝ ∞ (fderiv ℝ u) U :=
    contDiffOn_of_fderiv_eq_add_clm_apply hU hdu hderiv ha hγ
  exact (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr ⟨hu, hdu_smooth⟩

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/ContDiff/AffineHessian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartRegularity.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry

open Set
open Curvature Connection Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contDiffOn_of_chart_ricci_soliton_equation
    (g : SmoothRiemannianMetric I M) (α : M) (sigma : ℝ)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I α).target)
    {u : E → ℝ} (hu : DifferentiableOn ℝ u U)
    (hdu : DifferentiableOn ℝ (fderiv ℝ u) U)
    (heq : ∀ y ∈ U, ∀ i j : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ u) y (chartModelBasis E i) (chartModelBasis E j) =
        (sigma / 2) * chartGramOnE g α i j y - chartRicciTensor g α i j y +
          ∑ k, chartChristoffel g α i j k y * fderiv ℝ u y (chartModelBasis E k)) :
    ContDiffOn ℝ ∞ u U := by
  have hUi : U ⊆ interior (extChartAt I α).target := interior_maximal hUt hU
  apply DifferentialGeometry.Analysis.Calculus.contDiffOn_of_affine_hessian_components
    (chartModelBasis E) hU hu hdu
    (A := fun i j y => (sigma / 2) * chartGramOnE g α i j y -
      chartRicciTensor g α i j y)
    (Γ := fun i j k y => chartChristoffel g α i j k y)
  · intro i j
    exact (contDiffOn_const.mul ((chartGramOnE_contDiffOn g α i j).mono hUt)).sub
      ((chartRicciTensor_contDiffOn_interior g α i j).mono hUi)
  · intro i j k
    exact (chartChristoffel_contDiffOn_interior g α i j k).mono hUi
  · exact heq

theorem contDiffOn_of_intrinsic_ricci_soliton_chart_equation
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M) (sigma : ℝ)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I α).target)
    {u : E → ℝ} (hu : DifferentiableOn ℝ u U)
    (hdu : DifferentiableOn ℝ (fderiv ℝ u) U)
    (heq : ∀ y ∈ U, ∀ i j : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ u) y (chartModelBasis E i) (chartModelBasis E j) =
        (sigma / 2) * g.inner ((extChartAt I α).symm y)
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α j ((extChartAt I α).symm y)) -
        ricciTensor g ((extChartAt I α).symm y)
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α j ((extChartAt I α).symm y)) +
        ∑ k, chartChristoffel g α i j k y * fderiv ℝ u y (chartModelBasis E k)) :
    ContDiffOn ℝ ∞ u U := by
  apply contDiffOn_of_chart_ricci_soliton_equation g α sigma hU hUt hu hdu
  intro y hy i j
  have hgood : (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I α).map_target (hUt hy)
  have h := heq y hy i j
  rw [ricciTensor_chartBasisVec_alpha_eq g α i j hgood,
    (extChartAt I α).right_inv (hUt hy)] at h
  simpa only [chartGramOnE_def, chartGramMatrix_apply] using h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartEquation.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open Curvature Connection Operator
open DifferentialGeometry.Tensor.Coordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem gradientRicciSoliton_of_chart_second_derivative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (sigma : ℝ)
    (hcoord : ∀ x : M, ∀ i j : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
          (chartModelBasis E i) (chartModelBasis E j) =
        (sigma / 2) * g.inner x
            (centeredChartTangentBasis (I := I) x i)
            (centeredChartTangentBasis (I := I) x j) -
          ricciTensor (I := I) g x
            (centeredChartTangentBasis (I := I) x i)
            (centeredChartTangentBasis (I := I) x j) +
          ∑ k : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x i j k (extChartAt I x x) *
              fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x x)
                (chartModelBasis E k)) :
    gradientRicciSoliton (I := I) g f sigma := by
  intro x v w
  have hu : ContDiffAt ℝ ∞ (scalarOnE (I := I) x f) (extChartAt I x x) :=
    (scalarOnE_contDiffOn (I := I) x f.contMDiff).contDiffAt
      (extChartAt_target_mem_nhds (I := I) x)
  have hdu : DifferentiableAt ℝ (fderiv ℝ (scalarOnE (I := I) x f))
      (extChartAt I x x) :=
    (hu.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hsecond (i j : Fin (Module.finrank ℝ E)) :
      chartIteratedPartialDeriv (I := I) x f i j (extChartAt I x x) =
        fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
          (chartModelBasis E i) (chartModelBasis E j) := by
    unfold chartIteratedPartialDeriv partialDeriv
    rw [fderiv_clm_apply hdu (differentiableAt_const _)]
    simp [ContinuousLinearMap.flip_apply]
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    centeredChartTangentBasis (I := I) x
  have hbilin :
      (ricciTensor (I := I) g x).toBilinForm + hessFun (I := I) g f x =
        (sigma / 2) • (g.inner x).toBilinForm := by
    apply LinearMap.ext_basis B B
    intro i j
    change ricciTensor (I := I) g x
          (centeredChartTangentBasis (I := I) x i)
          (centeredChartTangentBasis (I := I) x j) +
        hessFun (I := I) g f x
          (centeredChartTangentBasis (I := I) x i)
          (centeredChartTangentBasis (I := I) x j) =
      (sigma / 2) * g.inner x
        (centeredChartTangentBasis (I := I) x i)
        (centeredChartTangentBasis (I := I) x j)
    rw [hessFun_basis_apply, chartHessianTensor_def, hsecond, hcoord]
    unfold partialDeriv
    ring
  have hvw := congrArg
    (fun q : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ => q v w) hbilin
  exact hvw

theorem exists_gradientRicciSoliton_of_local_chart_second_derivative
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (sigma : ℝ)
    (hlocal : ∀ x : M, ∃ V : Set E,
      IsOpen V ∧ extChartAt I x x ∈ V ∧
      ContDiffOn ℝ ∞ (scalarOnE (I := I) x f) V)
    (hcoord : ∀ x : M, ∀ i j : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
          (chartModelBasis E i) (chartModelBasis E j) =
        (sigma / 2) * g.inner x
            (centeredChartTangentBasis (I := I) x i)
            (centeredChartTangentBasis (I := I) x j) -
          ricciTensor (I := I) g x
            (centeredChartTangentBasis (I := I) x i)
            (centeredChartTangentBasis (I := I) x j) +
          ∑ k : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g x i j k (extChartAt I x x) *
              fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x x)
                (chartModelBasis E k)) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ f,
      gradientRicciSoliton (I := I) g ⟨f, hf⟩ sigma := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := by
    intro x
    obtain ⟨V, hV, hxV, hfV⟩ := hlocal x
    apply contMDiffAt_iff_source.mpr
    exact (hfV.contDiffAt (hV.mem_nhds hxV)).contMDiffAt.contMDiffWithinAt
  exact ⟨hf, gradientRicciSoliton_of_chart_second_derivative g ⟨f, hf⟩ sigma hcoord⟩

theorem exists_gradientRicciSoliton_of_local_chart_equation
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (sigma : ℝ)
    (hlocal : ∀ α : M, ∃ U : Set E,
      IsOpen U ∧ extChartAt I α α ∈ U ∧ U ⊆ (extChartAt I α).target ∧
      DifferentiableOn ℝ (scalarOnE (I := I) α f) U ∧
      DifferentiableOn ℝ (fderiv ℝ (scalarOnE (I := I) α f)) U ∧
      ∀ y ∈ U, ∀ i j : Fin (Module.finrank ℝ E),
        fderiv ℝ (fderiv ℝ (scalarOnE (I := I) α f)) y
            (chartModelBasis E i) (chartModelBasis E j) =
          (sigma / 2) * chartGramOnE g α i j y - chartRicciTensor g α i j y +
            ∑ k : Fin (Module.finrank ℝ E),
              chartChristoffel g α i j k y *
                fderiv ℝ (scalarOnE (I := I) α f) y (chartModelBasis E k)) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ f,
      gradientRicciSoliton (I := I) g ⟨f, hf⟩ sigma := by
  have hlocalSmooth : ∀ α : M, ∃ U : Set E,
      IsOpen U ∧ extChartAt I α α ∈ U ∧
      ContDiffOn ℝ ∞ (scalarOnE (I := I) α f) U := by
    intro α
    obtain ⟨U, hU, hcenter, hUt, hu, hdu, heq⟩ := hlocal α
    exact ⟨U, hU, hcenter,
      contDiffOn_of_chart_ricci_soliton_equation g α sigma hU hUt hu hdu heq⟩
  apply exists_gradientRicciSoliton_of_local_chart_second_derivative
    g f sigma hlocalSmooth
  intro x i j
  obtain ⟨U, _, hcenter, _, _, _, heq⟩ := hlocal x
  have hgood : x ∈ chartLeviCivitaGoodSet (I := I) x := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact mem_extChartAt_source x
  have hric :
      ricciTensor (I := I) g x
          (centeredChartTangentBasis (I := I) x i)
          (centeredChartTangentBasis (I := I) x j) =
        chartRicciTensor g x i j (extChartAt I x x) := by
    simpa only [chartBasisVecFiber_self] using
      (ricciTensor_chartBasisVec_alpha_eq g x i j hgood)
  have hgram : chartGramOnE g x i j (extChartAt I x x) =
      g.inner x (centeredChartTangentBasis (I := I) x i)
        (centeredChartTangentBasis (I := I) x j) := by
    rw [chartGramOnE_def, extChartAt_to_inv, chartGramMatrix_apply,
      chartBasisVecFiber_self, chartBasisVecFiber_self]
  have h := heq (extChartAt I x x) hcenter i j
  rw [hgram, ← hric] at h
  exact h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartEquation.lean ======
