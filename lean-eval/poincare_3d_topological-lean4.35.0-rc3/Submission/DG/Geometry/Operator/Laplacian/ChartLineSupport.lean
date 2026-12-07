-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/AffineLineSecond.lean, DifferentialGeometry/Geometry/Coordinates/Fields/LocalScalarRegularity.lean, DifferentialGeometry/Geometry/Operator/Laplacian/LocalVossWeyl.lean, DifferentialGeometry/Geometry/Operator/Laplacian/UpperSupportDrift.lean, DifferentialGeometry/Geometry/Operator/Laplacian/ChartLineSupport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Submission.DG.Geometry.Coordinates.Fields.Scalar
import Submission.DG.Geometry.Operator.Laplacian.VossWeylFormula
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Bundle.SmoothScalarGerm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Submission.DG.Geometry.Operator.Laplacian.ChartPrincipalPart
import Submission.DG.Analysis.Calculus.Derivative.RankOneContraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/AffineLineSecond.lean ======
section



noncomputable section

namespace DifferentialGeometry.Analysis

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem deriv_deriv_comp_affine_line
    {f : E → F} {y v : E} {t : 𝕜}
    (hf : ContDiffAt 𝕜 2 f (y + t • v)) :
    deriv (deriv (fun r : 𝕜 => f (y + r • v))) t =
      iteratedFDeriv 𝕜 2 f (y + t • v) ![v, v] := by
  have hline (r : 𝕜) : HasDerivAt (fun s : 𝕜 => y + s • v) v r := by
    have h :=
      HasDerivAt.add (hasDerivAt_const r y) ((hasDerivAt_id r).smul_const v)
    simp only [id_eq, one_smul, zero_add] at h
    have heq : ((fun _ : 𝕜 => y) + fun s : 𝕜 => s • v) =
        (fun s : 𝕜 => y + s • v) := by
      funext s
      rfl
    rw [heq] at h
    exact h
  have hlineDeriv : deriv (fun s : 𝕜 => y + s • v) = fun _ => v :=
    funext fun r => (hline r).deriv
  have hlineSecond : iteratedDeriv 2 (fun s : 𝕜 => y + s • v) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hlineDeriv]
    exact deriv_const t v
  have hlineSmooth : ContDiffAt 𝕜 2 (fun r : 𝕜 => y + r • v) t := by
    simpa only [id_eq] using contDiffAt_const.add (contDiffAt_id.smul_const v)
  have htuple : (fun _ : Fin 2 => v) = ![v, v] :=
    funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have hcomp := iteratedDeriv_vcomp_two hf hlineSmooth
  calc
    deriv (deriv (fun r : 𝕜 => f (y + r • v))) t =
        iteratedDeriv 2 (f ∘ fun r : 𝕜 => y + r • v) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      rfl
    _ = iteratedFDeriv 𝕜 2 f (y + t • v) (fun _ => deriv
          (fun r : 𝕜 => y + r • v) t) +
        fderiv 𝕜 f (y + t • v) (iteratedDeriv 2 (fun r : 𝕜 => y + r • v) t) := hcomp
    _ = iteratedFDeriv 𝕜 2 f (y + t • v) ![v, v] := by
      rw [hlineDeriv, hlineSecond]
      simp only [map_zero, add_zero, htuple]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/AffineLineSecond.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Fields/LocalScalarRegularity.lean ======
section



noncomputable section

open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold I n M]

theorem scalarOnE_contDiffOn_of_contMDiffOn
    (x₀ : M) {f : M → ℝ} {U : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ) n f U) :
    ContDiffOn ℝ n (scalarOnE (I := I) x₀ f)
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) := by
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I n (extChartAt I x₀).symm
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) :=
    (contMDiffOn_extChartAt_symm (I := I) x₀).mono inter_subset_left
  exact (hf.comp hsymm (fun _ hy => hy.2)).contDiffOn

theorem scalarOnE_contDiffAt_of_contMDiffOn
    [I.Boundaryless] (x₀ : M) {f : M → ℝ} {U : Set M} {y : E}
    (hf : ContMDiffOn I 𝓘(ℝ) n f U) (hU : IsOpen U)
    (hy : y ∈ (extChartAt I x₀).target)
    (hyU : (extChartAt I x₀).symm y ∈ U) :
    ContDiffAt ℝ n (scalarOnE (I := I) x₀ f) y := by
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x₀).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) x₀).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  exact ((hf.contMDiffAt (hU.mem_nhds hyU)).comp y hsymm).contDiffAt

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Fields/LocalScalarRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/LocalVossWeyl.lean ======
section


noncomputable section

open Filter Set
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

omit [I.Boundaryless] in
theorem chartVossWeylLaplacian_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (a : M) {f h : M → ℝ} {x : M}
    (hx : x ∈ (extChartAt I a).source) (heq : f =ᶠ[𝓝 x] h) :
    chartVossWeylLaplacian g a f x = chartVossWeylLaplacian g a h x := by
  have hsymm : Tendsto (extChartAt I a).symm (𝓝 (extChartAt I a x)) (𝓝 x) := by
    simpa only [(extChartAt I a).left_inv hx] using
      (continuousAt_extChartAt_symm' (I := I) hx).tendsto
  have hs : scalarOnE (I := I) a f =ᶠ[𝓝 (extChartAt I a x)]
      scalarOnE (I := I) a h := heq.comp_tendsto hsymm
  have hi (i : Fin (Module.finrank ℝ E)) :
      chartVossWeylIntegrand g a f i =ᶠ[𝓝 (extChartAt I a x)]
        chartVossWeylIntegrand g a h i := by
    filter_upwards [hs.fderiv (𝕜 := ℝ)] with y hy
    simp only [chartVossWeylIntegrand, gradChartCoeffOnE, partialDeriv, hy]
  unfold chartVossWeylLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDeriv
  rw [(hi i).fderiv_eq]

theorem laplacian_eq_chartVossWeyl_of_contMDiffOn
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hx : x ∈ (chartAt H a).source) :
    laplacian (Connection.LeviCivita g) g f x = chartVossWeylLaplacian g a f x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hxU hf
  calc
    laplacian (Connection.LeviCivita g) g f x =
        laplacian (Connection.LeviCivita g) g F x :=
      laplacian_congr_of_eventuallyEq (Connection.LeviCivita g) g
        (hf.contMDiffAt (hU.mem_nhds hxU)) hF.contMDiffAt hFf.symm
    _ = ΔG g ⟨F, hF⟩ x := laplacian_levi_eq g hF x
    _ = chartVossWeylLaplacian g a F x :=
      voss_weyl_laplacian_formula_pointwise g a hF hx
    _ = chartVossWeylLaplacian g a f x :=
      chartVossWeylLaplacian_congr_of_eventuallyEq g a
        (by rwa [extChartAt_source (I := I) a]) hFf

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/LocalVossWeyl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/UpperSupportDrift.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Set Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sum_chartDensity_invGram_mul_iteratedFDeriv_two_upper_support
    (g : SmoothRiemannianMetric I M) (a : M) {y : E}
    (hy : y ∈ (extChartAt I a).target) {f phi : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hyU : (extChartAt I a).symm y ∈ U)
    (hphi : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ phi U)
    (hf : DifferentiableAt ℝ (scalarOnE (I := I) a f) y)
    (hcontact : phi ((extChartAt I a).symm y) = f ((extChartAt I a).symm y))
    (hupper : ∀ z ∈ U, f z ≤ phi z) :
    (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      (chartDensityOnE g a y * chartInvGramOnE g a ij.1 ij.2 y) *
        iteratedFDeriv ℝ 2 (scalarOnE (I := I) a phi) y
          ![chartModelBasis E ij.1, chartModelBasis E ij.2]) =
      chartDensityOnE g a y *
        laplacian (Connection.LeviCivita g) g phi ((extChartAt I a).symm y) -
        ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          iteratedFDeriv ℝ 1
            (fun z => chartDensityOnE g a z * chartInvGramOnE g a ij.1 ij.2 z) y
            (fun _ => chartModelBasis E ij.1) *
              iteratedFDeriv ℝ 1 (scalarOnE (I := I) a f) y
                (fun _ => chartModelBasis E ij.2) := by
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I a).symm y :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hy)
  have hphic : ContDiffAt ℝ ∞ (scalarOnE (I := I) a phi) y :=
    ((hphi.contMDiffAt (hU.mem_nhds hyU)).comp y hsymm).contDiffAt
  have hphid := hphic.differentiableAt (by simp)
  have hup : ∀ᶠ z in 𝓝 y, scalarOnE (I := I) a f z ≤ scalarOnE (I := I) a phi z := by
    filter_upwards [hsymm.continuousAt.preimage_mem_nhds (hU.mem_nhds hyU)] with z hz
    exact hupper _ hz
  have hmin : IsLocalMin
      (fun z => scalarOnE (I := I) a phi z - scalarOnE (I := I) a f z) y := by
    change ∀ᶠ z in 𝓝 y, _ ≤ _
    filter_upwards [hup] with z hz
    change phi ((extChartAt I a).symm y) - f ((extChartAt I a).symm y) ≤ _
    rw [hcontact, sub_self]
    exact sub_nonneg.mpr hz
  have hz := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub hphid hf] at hz
  have hd : fderiv ℝ (scalarOnE (I := I) a phi) y =
      fderiv ℝ (scalarOnE (I := I) a f) y := sub_eq_zero.mp hz
  have hsum := sum_chartDensity_invGram_mul_iteratedFDeriv_two (f := phi) g a hy
    (hphic.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  rw [laplacian_eq_chartVossWeyl_of_contMDiffOn g a hU hyU hphi
    (by
      have hm := (extChartAt I a).map_target hy
      rwa [extChartAt_source (I := I) a] at hm)]
  simpa only [iteratedFDeriv_one_apply, hd] using hsum

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/UpperSupportDrift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/ChartLineSupport.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Set Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
  (sum_mul_iteratedFDeriv_two_diagonal_eq_sum_coordinates)
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_affine_line_upper_supports_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (a : M) {y : E}
    (hy : y ∈ (extChartAt I a).target) {f phi : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hyU : (extChartAt I a).symm y ∈ U)
    (hphi : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ phi U)
    (hf : DifferentiableAt ℝ (scalarOnE (I := I) a f) y)
    (hcontact : phi ((extChartAt I a).symm y) = f ((extChartAt I a).symm y))
    (hupper : ∀ z ∈ U, f z ≤ phi z)
    {κ : Type*} [Fintype κ] (v : κ → E) (w : κ → ℝ)
    (hC : ∀ i j : Fin (Module.finrank ℝ E),
      chartDensityOnE g a y * chartInvGramOnE g a i j y =
        ∑ k, w k * (chartModelBasis E).repr (v k) i * (chartModelBasis E).repr (v k) j) :
    ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, scalarOnE (I := I) a f (y + t • v k) ≤ ψ k t) ∧
      (∀ k, scalarOnE (I := I) a f y = ψ k 0) ∧
      (∑ k, w k * deriv (deriv (ψ k)) 0) =
        chartDensityOnE g a y *
          laplacian (Connection.LeviCivita g) g phi ((extChartAt I a).symm y) -
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            iteratedFDeriv ℝ 1
              (fun z => chartDensityOnE g a z * chartInvGramOnE g a ij.1 ij.2 z) y
              (fun _ => chartModelBasis E ij.1) *
                iteratedFDeriv ℝ 1 (scalarOnE (I := I) a f) y
                  (fun _ => chartModelBasis E ij.2) := by
  let ψ : κ → ℝ → ℝ := fun k t => scalarOnE (I := I) a phi (y + t • v k)
  have hp : ContDiffAt ℝ 2 (scalarOnE (I := I) a phi) y :=
    (scalarOnE_contDiffAt_of_contMDiffOn a hphi hU hy hyU).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hline (k : κ) : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v k) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul_const (v k))
  have hsymm : ContinuousAt (extChartAt I a).symm y :=
    (continuousOn_extChartAt_symm a y hy).continuousAt
      ((isOpen_extChartAt_target a).mem_nhds hy)
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro k
    have hpc : ContDiffAt ℝ 2 (scalarOnE (I := I) a phi) (y + (0 : ℝ) • v k) := by
      simpa only [zero_smul, add_zero] using hp
    exact ContDiffAt.comp (g := scalarOnE (I := I) a phi)
      (f := fun t : ℝ => y + t • v k) 0 hpc (hline k)
  · intro k
    have ht : Tendsto (fun t : ℝ => (extChartAt I a).symm (y + t • v k))
        (𝓝 0) (𝓝 ((extChartAt I a).symm y)) := by
      apply hsymm.tendsto.comp
      simpa only [zero_smul, add_zero] using (hline k).continuousAt.tendsto
    filter_upwards [ht.eventually (hU.mem_nhds hyU)] with t ht
    exact hupper _ ht
  · intro k
    simpa only [ψ, zero_smul, add_zero, scalarOnE] using hcontact.symm
  · have hsecond (k : κ) : deriv (deriv (ψ k)) 0 =
        iteratedFDeriv ℝ 2 (scalarOnE (I := I) a phi) y ![v k, v k] := by
      simpa only [ψ, zero_smul, add_zero] using
        DifferentialGeometry.Analysis.deriv_deriv_comp_affine_line
          (y := y) (v := v k) (t := (0 : ℝ))
          (by simpa only [zero_smul, add_zero] using hp)
    simp_rw [hsecond]
    rw [sum_mul_iteratedFDeriv_two_diagonal_eq_sum_coordinates
      _ y (chartModelBasis E) Finset.univ w v
      (fun i j => chartDensityOnE g a y * chartInvGramOnE g a i j y) hC]
    simpa only [Fintype.sum_prod_type] using
      sum_chartDensity_invGram_mul_iteratedFDeriv_two_upper_support
        g a hy hU hyU hphi hf hcontact hupper

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/ChartLineSupport.lean ======
