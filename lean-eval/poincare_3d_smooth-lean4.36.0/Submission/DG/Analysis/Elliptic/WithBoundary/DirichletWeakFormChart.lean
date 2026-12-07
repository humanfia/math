-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDivergence.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalWeakForm.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakFormChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.ContDiff.Support
import Submission.DG.External.DeGiorgi.SobolevSpace.WeakDerivatives
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletLocalSobolev
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.Formula
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakFormIntegration
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakChartPullback
import Submission.DG.Analysis.Integration.Lp.Pairing
import Submission.DG.Analysis.Integration.Lp.ContinuousOn
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Geometry.Operator.WithBoundary.VossWeyl
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDivergence.lean ======
section


open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem tsupport_sum_mul_fderiv_subset
    (C : Fin d → E → ℝ) (ψ : E → ℝ) :
    tsupport (fun x => ∑ i, C i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro x hx
  by_contra hxψ
  have hz (i : Fin d) : fderiv ℝ ψ x (EuclideanSpace.single i 1) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1))
      (fun hy => hxψ (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) hy))
  exact hx (by simp only [hz, mul_zero, Finset.sum_const_zero])

theorem integral_mul_sum_fderiv_eq_neg_sum_integral
    {Ω : Set E} {u : E → ℝ} {Du F : Fin d → E → ℝ}
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hDu : ∀ i, DeGiorgi.HasWeakPartialDeriv i (Du i) u Ω)
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i))
    (hFc : ∀ i, HasCompactSupport (F i)) (hFs : ∀ i, tsupport (F i) ⊆ Ω) :
    (∫ x in Ω, u x * ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) =
      -∑ i, ∫ x in Ω, Du i x * F i x := by
  have hint (i : Fin d) : Integrable
      (fun x => u x * fderiv ℝ (F i) x (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
    exact hu.integrable_smul_right_of_hasCompactSupport
      (((hF i).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hFc i).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [hDu _ _ (hF _) (hFc _) (hFs _), Finset.sum_neg_distrib]

theorem integral_mul_sum_fderiv_mul_eq_neg_sum_integral
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {Du : Fin d → E → ℝ}
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hDu : ∀ i, DeGiorgi.HasWeakPartialDeriv i (Du i) u Ω)
    {C : Fin d → Fin d → E → ℝ} (hC : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, u x * ∑ i, fderiv ℝ
      (fun y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) =
      -∑ i, ∫ x in Ω, Du i x * ∑ j, C i j x * fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  let F := fun i y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)
  have hFs (i : Fin d) : tsupport (F i) ⊆ tsupport ψ :=
    tsupport_sum_mul_fderiv_subset (C i) ψ
  have hFc (i : Fin d) : HasCompactSupport (F i) :=
    hψc.of_isClosed_subset (isClosed_tsupport _) (hFs i)
  have hF (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (F i) := by
    apply ContDiffOn.contDiff_of_tsupport_subset (s := Ω) _ hΩ ((hFs i).trans hψs)
    apply ContDiffOn.sum
    intro j _
    exact (hC i j).mul
      ((hψ.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
  exact integral_mul_sum_fderiv_eq_neg_sum_integral hu hDu hF hFc
    (fun i => (hFs i).trans hψs)

private theorem exists_contDiff_flux
    {Ω : Set E} (hΩ : IsOpen Ω)
    {C : Fin d → Fin d → E → ℝ} (hC : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω)
    {V : Fin d → E → ℝ} (hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (V i) Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    ∃ F : Fin d → E → ℝ,
      (∀ i x, F i x = (∑ j, C i j x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) - V i x * ψ x) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i)) ∧
      (∀ i, HasCompactSupport (F i)) ∧
      (∀ i, tsupport (F i) ⊆ Ω) ∧
      ∀ x ∈ Ω, (∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) =
        (∑ i, fderiv ℝ (fun y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) -
          (∑ i, V i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) -
          (∑ i, fderiv ℝ (V i) x (EuclideanSpace.single i 1)) * ψ x := by
  let P := fun i y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)
  let F := fun i y => P i y - V i y * ψ y
  have hP (i : Fin d) : ContDiffOn ℝ (⊤ : ℕ∞) (P i) Ω := by
    apply ContDiffOn.sum
    intro j _
    exact (hC i j).mul
      ((hψ.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
  have hFs (i : Fin d) : tsupport (F i) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro x hx
    by_contra hxψ
    have hz (j : Fin d) : fderiv ℝ ψ x (EuclideanSpace.single j 1) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1))
        (fun hy => hxψ (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) hy))
    exact hx (by simp [F, P, hz, image_eq_zero_of_notMem_tsupport hxψ])
  have hFc (i : Fin d) : HasCompactSupport (F i) :=
    hψc.of_isClosed_subset (isClosed_tsupport _) (hFs i)
  have hF (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (F i) :=
    ((hP i).sub ((hV i).mul hψ.contDiffOn)).contDiff_of_tsupport_subset
      hΩ ((hFs i).trans hψs)
  have heq (x : E) (hx : x ∈ Ω) :
      (∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) =
        (∑ i, fderiv ℝ (P i) x (EuclideanSpace.single i 1)) -
          (∑ i, V i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) -
          (∑ i, fderiv ℝ (V i) x (EuclideanSpace.single i 1)) * ψ x := by
    have hd (i : Fin d) : fderiv ℝ (F i) x (EuclideanSpace.single i 1) =
        fderiv ℝ (P i) x (EuclideanSpace.single i 1) -
          (V i x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
            fderiv ℝ (V i) x (EuclideanSpace.single i 1) * ψ x) := by
      have hPd := ((hP i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have hVd := ((hV i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have hψd := hψ.differentiable (by simp) x
      dsimp only [F]
      rw [fderiv_fun_sub hPd (hVd.fun_mul hψd), fderiv_fun_mul hVd hψd]
      simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul]
      ring
    simp_rw [hd, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  exact ⟨F, fun _ _ => rfl, hF, hFc, fun i => (hFs i).trans hψs, heq⟩

theorem integrable_mul_sum_fderiv_sub_mul
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrable u (volume.restrict Ω))
    {C : Fin d → Fin d → E → ℝ} (hC : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω)
    {V : Fin d → E → ℝ} (hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (V i) Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    Integrable (fun x => u x *
      ((∑ i, fderiv ℝ (fun y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) -
        (∑ i, V i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) -
        (∑ i, fderiv ℝ (V i) x (EuclideanSpace.single i 1)) * ψ x)) (volume.restrict Ω) := by
  obtain ⟨F, _, hF, hFc, _, heq⟩ := exists_contDiff_flux hΩ hC hV hψ hψc hψs
  have hint (i : Fin d) : Integrable
      (fun x => u x * fderiv ℝ (F i) x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    hu.integrable_smul_right_of_hasCompactSupport
      (((hF i).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hFc i).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
  apply (integrable_finsetSum Finset.univ (fun i _ => hint i)).congr
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [← Finset.mul_sum, heq x hx]

theorem integral_mul_sum_fderiv_sub_mul_eq_neg_sum_integral
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {Du : Fin d → E → ℝ}
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hDu : ∀ i, DeGiorgi.HasWeakPartialDeriv i (Du i) u Ω)
    {C : Fin d → Fin d → E → ℝ} (hC : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω)
    {V : Fin d → E → ℝ} (hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (V i) Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, u x *
      ((∑ i, fderiv ℝ (fun y => ∑ j, C i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) -
        (∑ i, V i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) -
        (∑ i, fderiv ℝ (V i) x (EuclideanSpace.single i 1)) * ψ x)) =
      -∑ i, ∫ x in Ω, Du i x *
        ((∑ j, C i j x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) - V i x * ψ x) := by
  obtain ⟨F, hFeq, hF, hFc, hFs, heq⟩ := exists_contDiff_flux hΩ hC hV hψ hψc hψs
  calc
    _ = ∫ x in Ω, u x * ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1) := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro x hx
      exact congrArg (fun v => u x * v) (heq x hx).symm
    _ = _ := by
      rw [integral_mul_sum_fderiv_eq_neg_sum_integral hu hDu hF hFc hFs]
      simp_rw [hFeq]

theorem integral_adjoint_eq_integral_of_tsupport_subset
    {d : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hΩ : Ω ⊆ S)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : tsupport ψ ⊆ Ω)
    (U ρ c a : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ z in S, ρ z * U z *
      ((∑ i, fderiv ℝ (fun y => (∑ j, A i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1)) / ρ z -
        (∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) - c z * ψ z - a z * ψ z)) =
    (∫ z in Ω, ρ z * U z *
      ((∑ i, fderiv ℝ (fun y => (∑ j, A i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1)) / ρ z -
        (∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) - c z * ψ z - a z * ψ z)) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hΩ
  intro z hz
  have hzψ : z ∉ tsupport ψ := fun h => hz.2 (hψ h)
  have hd (i : Fin d) : fderiv ℝ ψ z (EuclideanSpace.single i 1) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1))
      (fun h => hzψ (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h))
  have hF (i : Fin d) :
      fderiv ℝ (fun y => (∑ j, A i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
      (f := fun z => fderiv ℝ (fun y => (∑ j, A i j y *
        fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1))
    intro hzF
    exact hzψ ((DifferentialGeometry.Analysis.Sobolev.Euclidean.tsupport_sum_mul_fderiv_subset
      (A i) ψ) (tsupport_mul_subset_left (tsupport_fderiv_apply_subset ℝ
        (EuclideanSpace.single i 1) hzF)))
  simp only [hF, hd, image_eq_zero_of_notMem_tsupport hzψ, mul_zero,
    Finset.sum_const_zero, zero_div, sub_zero]

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDivergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalWeakForm.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

theorem integral_chart_diffusion_eq_neg_sum_integral
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let C := fun i j z => ρ z * chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    (∫ z in Ω, H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z)) *
      ∑ i, fderiv ℝ (fun y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single i 1)) =
      -∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ∑ j, C i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1) := by
  intro e ρ C
  have hy {z : EuStd} (hz : z ∈ Ω) : e.symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, he⟩ := hΩs (subset_closure hz)
    subst z
    exact interior_subset (by simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hC (i j : Fin (Module.finrank ℝ EuN)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω := by
    exact ((chartDensityOnE_contDiffOn (I := I_hs) h α).comp e.symm.contDiff.contDiffOn
      (fun _ hz => hy hz)).mul
        ((chartInvGramOnE_contDiffOn (I := I_hs) h α i j).comp e.symm.contDiff.contDiffOn
          (fun _ hz => hy hz))
  have hval : MemLp (fun z => H1ComplDirichletToLp q u
      ((extChartAt I_hs α).symm (e.symm z))) 2 (volume.restrict Ω) := by
    have ht := hΩs.trans (image_mono interior_subset)
    exact (Lp.memLp (chartRestrictionLp q α hΩ.measurableSet hΩc ht 2
      (H1ComplDirichletToLp q u))).ae_eq
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc ht 2 (H1ComplDirichletToLp q u))
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_mul_sum_fderiv_mul_eq_neg_sum_integral
    hΩ (hval.locallyIntegrable (by norm_num))
    (fun i => hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u)
    hC hψ hψc hψs

theorem integral_chart_adjoint_eq_neg_sum_integral
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let v := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    (∫ z in Ω, ρ z * v z *
      ((∑ i, fderiv ℝ (fun y => (∑ j, A i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1)) / ρ z -
        (∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
        localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm (e.symm z)) * ψ z)) =
      -∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, A i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ z -
          B i z * ρ z * ψ z) := by
  intro e ρ A B v
  let C := fun i j z => A i j z * ρ z
  let V := fun i z => B i z * ρ z
  have hy {z : EuStd} (hz : z ∈ Ω) : e.symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, he⟩ := hΩs (subset_closure hz)
    subst z
    exact interior_subset (by simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Ω :=
    (chartDensityOnE_contDiffOn (I := I_hs) h α).comp e.symm.contDiff.contDiffOn (fun _ hz => hy hz)
  have hC (i j : Fin (Module.finrank ℝ EuN)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω :=
    ((chartInvGramOnE_contDiffOn (I := I_hs) h α i j).comp e.symm.contDiff.contDiffOn
      (fun _ hz => hy hz)).mul hρ
  have hV (i : Fin (Module.finrank ℝ EuN)) : ContDiffOn ℝ (⊤ : ℕ∞) (V i) Ω :=
    ((chartCoeffOnE_contDiffOn (I := I_hs) α X i).comp e.symm.contDiff.contDiffOn
      (fun _ hz => hy hz)).mul hρ
  have hval : MemLp v 2 (volume.restrict Ω) := by
    have ht := hΩs.trans (image_mono interior_subset)
    exact (Lp.memLp (chartRestrictionLp q α hΩ.measurableSet hΩc ht 2
      (H1ComplDirichletToLp q u))).ae_eq
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc ht 2 (H1ComplDirichletToLp q u))
  have hP (i : Fin (Module.finrank ℝ EuN)) :
      (fun y => (∑ j, A i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) =
        fun y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1) := by
    funext y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [C]
    ring
  have hdiv {z : EuStd} (hz : z ∈ Ω) :
      localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm (e.symm z)) =
        (∑ i, fderiv ℝ (V i) z (EuclideanSpace.single i 1)) / ρ z := by
    simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using
      localDivergence_eq_sum_fderiv h α X (hy hz)
  have heq (z : EuStd) :
      (∑ i, V i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) =
        ρ z * ∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [V]
    ring
  calc
    _ = ∫ z in Ω, v z *
        ((∑ i, fderiv ℝ (fun y => ∑ j, C i j y *
            fderiv ℝ ψ y (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1)) -
          (∑ i, V i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
          (∑ i, fderiv ℝ (V i) z (EuclideanSpace.single i 1)) * ψ z) := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro z hz
      have hn : ρ z ≠ 0 := by
        apply ne_of_gt
        apply chartDensity_pos (I := I_hs) h α
        rw [trivializationAt_baseSet_eq_chartAt_source,
          ← extChartAt_source_eq_chartAt_source (I := I_hs)]
        exact (extChartAt I_hs α).map_target (hy hz)
      simp only [hP, hdiv hz, heq z]
      field_simp [hn]
    _ = -∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, C i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1)) - V i z * ψ z) :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_mul_sum_fderiv_sub_mul_eq_neg_sum_integral
        hΩ (hval.locallyIntegrable (by norm_num))
        (fun i => hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u)
        hC hV hψ hψc hψs
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← congrFun (hP i) z]

theorem integrable_chart_adjoint
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let v := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    Integrable (fun z => ρ z * v z *
      ((∑ i, fderiv ℝ (fun y => (∑ j, A i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1)) / ρ z -
        (∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
        localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm (e.symm z)) * ψ z))
      (volume.restrict Ω) := by
  intro e ρ A B v
  let C := fun i j z => A i j z * ρ z
  let V := fun i z => B i z * ρ z
  have hy {z : EuStd} (hz : z ∈ Ω) : e.symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, he⟩ := hΩs (subset_closure hz)
    subst z
    exact interior_subset (by simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Ω :=
    (chartDensityOnE_contDiffOn (I := I_hs) h α).comp e.symm.contDiff.contDiffOn (fun _ hz => hy hz)
  have hC (i j : Fin (Module.finrank ℝ EuN)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (C i j) Ω :=
    ((chartInvGramOnE_contDiffOn (I := I_hs) h α i j).comp e.symm.contDiff.contDiffOn
      (fun _ hz => hy hz)).mul hρ
  have hV (i : Fin (Module.finrank ℝ EuN)) : ContDiffOn ℝ (⊤ : ℕ∞) (V i) Ω :=
    ((chartCoeffOnE_contDiffOn (I := I_hs) α X i).comp e.symm.contDiff.contDiffOn
      (fun _ hz => hy hz)).mul hρ
  have hval : MemLp v 2 (volume.restrict Ω) := by
    have ht := hΩs.trans (image_mono interior_subset)
    exact (Lp.memLp (chartRestrictionLp q α hΩ.measurableSet hΩc ht 2
      (H1ComplDirichletToLp q u))).ae_eq
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc ht 2 (H1ComplDirichletToLp q u))
  have hP (i : Fin (Module.finrank ℝ EuN)) :
      (fun y => (∑ j, A i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) =
        fun y => ∑ j, C i j y * fderiv ℝ ψ y (EuclideanSpace.single j 1) := by
    funext y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [C]
    ring
  have hdiv {z : EuStd} (hz : z ∈ Ω) :
      localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm (e.symm z)) =
        (∑ i, fderiv ℝ (V i) z (EuclideanSpace.single i 1)) / ρ z := by
    simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using
      localDivergence_eq_sum_fderiv h α X (hy hz)
  have heq (z : EuStd) :
      (∑ i, V i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) =
        ρ z * ∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [V]
    ring
  apply (DifferentialGeometry.Analysis.Sobolev.Euclidean.integrable_mul_sum_fderiv_sub_mul
    hΩ (hval.locallyIntegrable (by norm_num)) hC hV hψ hψc hψs).congr
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  have hn : ρ z ≠ 0 := by
    apply ne_of_gt
    apply chartDensity_pos (I := I_hs) h α
    rw [trivializationAt_baseSet_eq_chartAt_source,
      ← extChartAt_source_eq_chartAt_source (I := I_hs)]
    exact (extChartAt I_hs α).map_target (hy hz)
  simp only [hP, hdiv hz, heq z]
  field_simp [hn]

theorem integral_chart_adjoint_sub_potential_eq_neg_sum_integral
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (u : H1ComplDirichlet q) {b ψ : EuStd → ℝ} (hb : ContinuousOn b Ω)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let v := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    (∫ z in Ω, ρ z * v z *
      ((∑ i, fderiv ℝ (fun y => (∑ j, A i j y *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) * ρ y) z (EuclideanSpace.single i 1)) / ρ z -
        (∑ i, B i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
        localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm (e.symm z)) * ψ z -
        b z * ψ z)) =
      -(∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, A i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ z -
          B i z * ρ z * ψ z)) -
        ∫ z in Ω, ρ z * v z * (b z * ψ z) := by
  intro e ρ A B v
  have hy {z : EuStd} (hz : z ∈ Ω) : e.symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, he⟩ := hΩs (subset_closure hz)
    subst z
    exact interior_subset (by simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hρ : ContinuousOn ρ Ω :=
    ((chartDensityOnE_contDiffOn (I := I_hs) h α).comp
      e.symm.contDiff.contDiffOn (fun _ hz => hy hz)).continuousOn
  have hval : MemLp v 2 (volume.restrict Ω) := by
    have ht := hΩs.trans (image_mono interior_subset)
    exact (Lp.memLp (chartRestrictionLp q α hΩ.measurableSet hΩc ht 2
      (H1ComplDirichletToLp q u))).ae_eq
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc ht 2 (H1ComplDirichletToLp q u))
  have hc : Continuous (fun z => (ρ z * b z) * ψ z) :=
    ((hρ.mul hb).mul hψ.continuous.continuousOn).continuous_of_tsupport_subset
      hΩ (tsupport_mul_subset_right.trans hψs)
  have hp : Integrable (fun z => ρ z * v z * (b z * ψ z)) (volume.restrict Ω) := by
    have hi := (hval.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hc hψc.mul_left
    convert hi using 1
    funext z
    simp only [smul_eq_mul]
    ring
  have hai := integrable_chart_adjoint q h α hΩ hΩc hΩs X u hψ hψc hψs
  have ha := integral_chart_adjoint_eq_neg_sum_integral q h α hΩ hΩc hΩs X u hψ hψc hψs
  rw [← ha, ← integral_sub hai hp]
  apply integral_congr_ae
  filter_upwards [] with z
  exact mul_sub _ _ _

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalWeakForm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakFormChart.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Tensor.Coordinates

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Integral.Measure

section

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private theorem continuous_setIntegral_weight_mul_lp (hΩ : MeasurableSet Ω)
    (hΩc : IsCompact (closure Ω)) {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn c (closure Ω)) (f : Lp ℝ 2 (volume.restrict Ω)) :
    Continuous (fun g : Lp ℝ 2 (volume.restrict Ω) => ∫ z in Ω, f z * c z * g z) :=
  continuous_integral_weight_mul_lp c
    (hc.memLp_top_of_subset_isCompact hΩc hΩ subset_closure) f

private theorem integrableOn_weight_mul_lp (hΩ : MeasurableSet Ω)
    (hΩc : IsCompact (closure Ω)) {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn c (closure Ω)) (f g : Lp ℝ 2 (volume.restrict Ω)) :
    IntegrableOn (fun z => f z * c z * g z) Ω volume :=
  integrable_weight_mul_lp c (hc.memLp_top_of_subset_isCompact hΩc hΩ subset_closure) f g

end

private theorem integral_mul_sum_sub_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {d : ℕ}
    (U ρ B ψ W : α → ℝ) (A V p : Fin d → α → ℝ)
    (hV : ∀ j, V j =ᵐ[μ] p j) (hW : W =ᵐ[μ] ψ)
    (hint : ∀ j, Integrable (fun z => U z * (ρ z * A j z) * V j z) μ)
    (hbint : Integrable (fun z => U z * (B z * ρ z) * W z) μ) :
    (∫ z, U z * ((∑ j, A j z * p j z) * ρ z - B z * ρ z * ψ z) ∂μ) =
      (∑ j, ∫ z, U z * (ρ z * A j z) * V j z ∂μ) -
        ∫ z, U z * (B z * ρ z) * W z ∂μ := by
  calc
    _ = ∫ z, (∑ j, U z * (ρ z * A j z) * V j z) - U z * (B z * ρ z) * W z ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hV, hW] with z hz hzW
      simp only [hz, hzW, mul_sub, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · ring
    _ = _ := by
      rw [integral_sub (integrable_finsetSum _ (fun j _ => hint j)) hbint,
        integral_finsetSum _ (fun j _ => hint j)]

private theorem integral_bilinear_eq_of_ae
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {d : ℕ}
    (ρ U W R S : α → ℝ) (a : ℝ) (D V p B : Fin d → α → ℝ)
    (A : Fin d → Fin d → α → ℝ)
    (hV : ∀ j, V j =ᵐ[μ] p j) (hS : S =ᵐ[μ] W) (hR : R =ᵐ[μ] U)
    (hint : ∀ i j, Integrable (fun z => D i z * (ρ z * A i j z) * V j z) μ)
    (hbint : ∀ i, Integrable (fun z => D i z * (B i z * ρ z) * S z) μ) :
    -(∑ i, ∑ j, ∫ z, D i z * (ρ z * A i j z) * V j z ∂μ) +
      (∑ i, ∫ z, D i z * (B i z * ρ z) * S z ∂μ) -
      (∫ z, R z * (ρ z * a) * S z ∂μ) =
    -(∑ i, ∫ z, D i z * ((∑ j, A i j z * p j z) * ρ z - B i z * ρ z * W z) ∂μ) -
      (∫ z, ρ z * U z * (a * W z) ∂μ) := by
  have hsplit (i) := integral_mul_sum_sub_eq μ (D i) ρ (B i) W S (A i) V p hV hS
    (hint i) (hbint i)
  have hmass : (∫ z, R z * (ρ z * a) * S z ∂μ) = (∫ z, ρ z * U z * (a * W z) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hR, hS] with z hzu hzt
    rw [hzu, hzt]
    ring
  rw [hmass]
  congr 1
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsplit i)
  rw [Finset.sum_sub_distrib] at hsum
  rw [hsum]
  ring

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

omit [T2Space M] [CompactSpace M] in
private theorem adjoint_test_eq_zero_of_notMem_tsupport
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (a : ℝ) (v : SmoothScalarDirichlet q) {x : M} (hx : x ∉ tsupport v.toFun) :
    ΔGWithBoundary (I := I_hs) h v.smooth v.interior_support x -
      tangentSectionAction (I := I_hs) X v.toFun x -
      divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) h) X x * v.toFun x -
      a * v.toFun x = 0 := by
  have hv := image_eq_zero_of_notMem_tsupport hx
  have hΔ := image_eq_zero_of_notMem_tsupport
    (fun hxΔ => hx (tsupport_Δ_g_with_boundary_subset h v.smooth v.interior_support hxΔ))
  have hgrad : (gradGWithBoundarySection (I := I_hs) q v.smooth v.interior_support) x = 0 :=
    Function.notMem_support.mp
      (fun hxg => hx (support_grad_g_with_boundary_section_subset q v.smooth v.interior_support hxg))
  have ha : tangentSectionAction (I := I_hs) X v.toFun x = 0 := by
    rw [tangentSectionAction_grad_g_with_boundary_eq_inner (I := I_hs) q X]
    change q.inner x (X x)
      ((gradGWithBoundarySection (I := I_hs) q v.smooth v.interior_support) x) = 0
    rw [hgrad]
    exact (q.inner x (X x)).map_zero
  rw [hv, hΔ, ha]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem notMem_tsupport_of_mem_chart_target_sdiff_interior
    {q : SmoothRiemannianMetric I_hs M} (α : M) (v : SmoothScalarDirichlet q)
    {y : EuN} (hy : y ∈ (extChartAt I_hs α).target \ interior (extChartAt I_hs α).target) :
    (extChartAt I_hs α).symm y ∉ tsupport v.toFun := by
  intro hys
  have hsrc := (extChartAt I_hs α).map_target hy.1
  rw [extChartAt_source_eq_chartAt_source (I := I_hs)] at hsrc
  have hi := extChartAt_mem_interior_target_of_isInteriorPoint (I := I_hs) α hsrc
    (v.interior_support hys)
  rw [(extChartAt I_hs α).right_inv hy.1] at hi
  exact hy.2 hi

theorem integral_adjoint_test_eq_integral_chart
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (a : ℝ) (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (v : SmoothScalarDirichlet q) (hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    (∫ x, u x *
      (ΔGWithBoundary (I := I_hs) h v.smooth v.interior_support x -
        tangentSectionAction (I := I_hs) X v.toFun x -
        divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) h) X x * v.toFun x -
        a * v.toFun x) ∂(riemannianVolumeMeasure (I := I_hs) (M := M) h)) =
      ∫ y in interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) h α y * u ((extChartAt I_hs α).symm y) *
          (chartVossWeylLaplacian (I := I_hs) h α v.toFun ((extChartAt I_hs α).symm y) -
            (∑ i : Fin (Module.finrank ℝ EuN), chartCoeffOnE (I := I_hs) α X i y *
              partialDeriv (E := EuN) i (scalarOnE (I := I_hs) α v.toFun) y) -
            localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm y) *
              scalarOnE (I := I_hs) α v.toFun y - a * scalarOnE (I := I_hs) α v.toFun y)
        ∂(modelHaar (E := EuN)) := by
  let b : M → ℝ := fun x => ΔGWithBoundary (I := I_hs) h v.smooth v.interior_support x -
    tangentSectionAction (I := I_hs) X v.toFun x -
    divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) h) X x * v.toFun x -
    a * v.toFun x
  have hb : Continuous b :=
    (((Δ_g_with_boundary_continuous (I := I_hs) h v.smooth v.interior_support).sub
      (tangentSectionAction_continuous_of_interior_support X v.smooth v.interior_support)).sub
        ((leviCivita_divergence_contMDiff h X).continuous.mul v.smooth.continuous)).sub
          (v.smooth.continuous.const_mul a)
  change (∫ x, u x * b x ∂(riemannianVolumeMeasure (I := I_hs) (M := M) h)) = _
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.integral_eq_integral_chartDensity_of_support_in_chart
    h α (f := fun x => u x * b x) ((Lp.stronglyMeasurable u).measurable.mul hb.measurable) (fun x hx => by
      rw [show b x = 0 from adjoint_test_eq_zero_of_notMem_tsupport h X a v
        (fun hxs => hx (hv hxs)), mul_zero])]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target (I := I_hs) α) interior_subset
      (fun y hy => by
        rw [show b ((extChartAt I_hs α).symm y) = 0 from
          adjoint_test_eq_zero_of_notMem_tsupport h X a v
            (notMem_tsupport_of_mem_chart_target_sdiff_interior α v hy), mul_zero, mul_zero])]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro y hy
  have hsrc := (extChartAt I_hs α).map_target (interior_subset hy)
  rw [extChartAt_source_eq_chartAt_source (I := I_hs)] at hsrc
  have hright := (extChartAt I_hs α).right_inv (interior_subset hy)
  have hi : (extChartAt I_hs α).symm y ∈ (I_hs).interior M := by
    apply ((I_hs).isInteriorPoint_iff_of_mem_atlas (M := M) (n := ∞)
      (by simp) (chart_mem_atlas (EuclideanHalfSpace n) α) hsrc).2
    change extChartAt I_hs α ((extChartAt I_hs α).symm y) ∈
      interior (extChartAt I_hs α).target
    rwa [hright]
  have hdiv : divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) h) X
        ((extChartAt I_hs α).symm y) =
      localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm y) := by
    rw [← divergence_g_eq_leviCivita_divergence_of_isInteriorPoint (I := I_hs) h X hi,
      ← divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint h X hi,
      voss_weyl_divergence_with_boundary_formula h α X hsrc,
      localDivergenceWithin_eq_localDivergence_of_isInteriorPoint h α X hsrc hi]
  dsimp only [b]
  rw [voss_weyl_laplacian_with_boundary_formula h α v.smooth v.interior_support hsrc hi,
    tangentSectionAction_chartLocal α X v.smooth hsrc (hright.symm ▸ hy), hdiv, hright]
  simp only [chartDensityOnE, scalarOnE, chartCoeffOnE]
  ring

theorem integral_mul_smooth_test_eq_integral_chart
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (v : SmoothScalarDirichlet q) (hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    {c : M → ℝ} (hc : Measurable c) :
    (∫ x, c x * (u x * v.toFun x)
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) h)) =
      ∫ y in interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) h α y *
          (c ((extChartAt I_hs α).symm y) *
            (u ((extChartAt I_hs α).symm y) * scalarOnE (I := I_hs) α v.toFun y))
        ∂(modelHaar (E := EuN)) := by
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.integral_eq_integral_chartDensity_of_support_in_chart
    h α (f := fun x => c x * (u x * v.toFun x)) (hc.mul ((Lp.stronglyMeasurable u).measurable.mul v.smooth.continuous.measurable))
      (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hxs => hx (hv hxs)), mul_zero, mul_zero])]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target (I := I_hs) α) interior_subset
      (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport
          (notMem_tsupport_of_mem_chart_target_sdiff_interior α v hy), mul_zero, mul_zero, mul_zero])

omit [T2Space M] [CompactSpace M] [IsManifold I_hs ∞ M] in
private theorem scalarOnE_chartPullback_eq
    (α : M) (ψ : EuStd → ℝ) {y : EuN}
    (hy : y ∈ (extChartAt I_hs α).target) :
    scalarOnE (I := I_hs) α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ) y =
      ψ (toEuclidean (E := EuN) y) := by
  have hsrc := (extChartAt I_hs α).map_target hy
  rw [extChartAt_source] at hsrc
  rw [scalarOnE, DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback_apply_of_mem α ψ hsrc,
    (extChartAt I_hs α).right_inv hy]

omit [T2Space M] [CompactSpace M] [IsManifold I_hs ∞ M] in
private theorem partialDeriv_scalarOnE_chartPullback
    (α : M) (ψ : EuStd → ℝ) {y : EuN}
    (hy : y ∈ interior (extChartAt I_hs α).target)
    (i : Fin (Module.finrank ℝ EuN)) :
    partialDeriv (E := EuN) i (scalarOnE (I := I_hs) α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ)) y =
      fderiv ℝ ψ (toEuclidean (E := EuN) y) (EuclideanSpace.single i 1) := by
  have heq : scalarOnE (I := I_hs) α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ) =ᶠ[𝓝 y]
        ψ ∘ (toEuclidean (E := EuN)) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact scalarOnE_chartPullback_eq α ψ (interior_subset hz)
  rw [partialDeriv, heq.fderiv_eq, (toEuclidean (E := EuN)).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, chartModelBasis_apply]
  simp

omit [T2Space M] [CompactSpace M] in
private theorem chartVossWeylLaplacian_chartPullback
    (h : SmoothRiemannianMetric I_hs M) (α : M) (ψ : EuStd → ℝ) {y : EuN}
    (hy : y ∈ interior (extChartAt I_hs α).target) :
    chartVossWeylLaplacian (I := I_hs) h α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ)
        ((extChartAt I_hs α).symm y) =
      (∑ i : Fin (Module.finrank ℝ EuN),
        fderiv ℝ (fun z : EuStd =>
          (∑ j : Fin (Module.finrank ℝ EuN),
            chartInvGramOnE (I := I_hs) h α i j ((toEuclidean (E := EuN)).symm z) *
              fderiv ℝ ψ z (EuclideanSpace.single j 1)) *
            chartDensityOnE (I := I_hs) h α ((toEuclidean (E := EuN)).symm z))
          (toEuclidean (E := EuN) y) (EuclideanSpace.single i 1)) /
        chartDensityOnE (I := I_hs) h α y := by
  rw [chartVossWeylLaplacian, (extChartAt I_hs α).right_inv (interior_subset hy)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let F : EuStd → ℝ := fun z =>
    (∑ j : Fin (Module.finrank ℝ EuN),
      chartInvGramOnE (I := I_hs) h α i j ((toEuclidean (E := EuN)).symm z) *
        fderiv ℝ ψ z (EuclideanSpace.single j 1)) *
      chartDensityOnE (I := I_hs) h α ((toEuclidean (E := EuN)).symm z)
  have heq : chartVossWeylIntegrand (I := I_hs) h α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ) i =ᶠ[𝓝 y]
        F ∘ (toEuclidean (E := EuN)) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    simp only [chartVossWeylIntegrand, gradChartCoeffOnE, Function.comp_apply, F,
      ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [partialDeriv_scalarOnE_chartPullback α ψ hz j]
  rw [partialDeriv, heq.fderiv_eq, (toEuclidean (E := EuN)).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, chartModelBasis_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem integral_mul_chartPullback_eq_integral_euclidean
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M)
    (U : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (v : SmoothScalarDirichlet q) (ψ : EuStd → ℝ)
    (hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (hveq : v.toFun = DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ)
    {c : M → ℝ} (hc : Measurable c) :
    (∫ x, c x * (U x * v.toFun x)
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) h)) =
      ∫ z in toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) h α ((toEuclidean (E := EuN)).symm z) *
          (c ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
            (U ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) * ψ z)) := by
  let e := toEuclidean (E := EuN)
  have he : MeasurePreserving e (modelHaar (E := EuN)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := EuN)⟩
  rw [integral_mul_smooth_test_eq_integral_chart h α U v hv hc]
  rw [he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding
    (fun z => chartDensityOnE (I := I_hs) h α (e.symm z) *
      (c ((extChartAt I_hs α).symm (e.symm z)) *
        (U ((extChartAt I_hs α).symm (e.symm z)) * ψ z)))
    (interior (extChartAt I_hs α).target)]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro y hy
  dsimp only
  rw [hveq, scalarOnE_chartPullback_eq α ψ (interior_subset hy)]
  simp only [e, ContinuousLinearEquiv.symm_apply_apply]

theorem integral_adjoint_chartPullback_eq_integral_euclidean
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯) (a : ℝ)
    (U : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (v : SmoothScalarDirichlet q) (ψ : EuStd → ℝ)
    (hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (hveq : v.toFun = DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    (∫ x, U x *
      (ΔGWithBoundary (I := I_hs) h v.smooth v.interior_support x -
        tangentSectionAction (I := I_hs) X v.toFun x -
        divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) h) X x * v.toFun x -
        a * v.toFun x) ∂(riemannianVolumeMeasure (I := I_hs) (M := M) h)) =
      ∫ z in e '' interior (extChartAt I_hs α).target,
        ρ z * U (x z) *
          ((∑ i : Fin (Module.finrank ℝ EuN),
            fderiv ℝ (fun z' : EuStd =>
              (∑ j : Fin (Module.finrank ℝ EuN),
                A i j z' * fderiv ℝ ψ z' (EuclideanSpace.single j 1)) * ρ z') z
                (EuclideanSpace.single i 1)) / ρ z -
            (∑ i : Fin (Module.finrank ℝ EuN), B i z *
              fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
            localDivergence (I := I_hs) h α X (x z) * ψ z - a * ψ z) := by
  intro e x ρ A B
  have he : MeasurePreserving e (modelHaar (E := EuN)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := EuN)⟩
  rw [integral_adjoint_test_eq_integral_chart h α X a U v hv]
  rw [he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding
    (fun z => ρ z * U (x z) *
      ((∑ i : Fin (Module.finrank ℝ EuN),
        fderiv ℝ (fun z' : EuStd =>
          (∑ j : Fin (Module.finrank ℝ EuN),
            A i j z' * fderiv ℝ ψ z' (EuclideanSpace.single j 1)) * ρ z') z
            (EuclideanSpace.single i 1)) / ρ z -
        (∑ i : Fin (Module.finrank ℝ EuN), B i z *
          fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
        localDivergence (I := I_hs) h α X (x z) * ψ z - a * ψ z))
    (interior (extChartAt I_hs α).target)]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro y hy
  dsimp only
  rw [hveq, chartVossWeylLaplacian_chartPullback h α ψ hy,
    scalarOnE_chartPullback_eq α ψ (interior_subset hy)]
  simp_rw [partialDeriv_scalarOnE_chartPullback α ψ hy]
  simp only [e, x, ρ, A, B, ContinuousLinearEquiv.symm_apply_apply]

open DifferentialGeometry.Analysis.Sobolev.Chart

theorem integral_adjoint_chartPullback_eq_neg_sum_integral
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (a : ℝ)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let v := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    let test := smoothScalarDirichletChartPullback q α hψ hψc
      (hψs.trans (subset_closure.trans hΩs))
    (∫ x, H1ComplDirichletToLp q u x *
      (ΔGWithBoundary (I := I_hs) h test.smooth test.interior_support x -
        tangentSectionAction (I := I_hs) X test.toFun x -
        divergence (I := I_hs) (leviCivitaConnectionOfMetric h) X x * test.toFun x -
        a * test.toFun x) ∂riemannianVolumeMeasure (I := I_hs) (M := M) h) =
      -(∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, A i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ z -
          B i z * ρ z * ψ z)) - ∫ z in Ω, ρ z * v z * (a * ψ z) := by
  intro e ρ A B v test
  have hsrc : tsupport test.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source := by
    intro x hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := tsupport_chartPullback_subset α hψc
      ((hψs.trans (subset_closure.trans hΩs)).trans (image_mono interior_subset)) hx
    have hz' := (hψs.trans (subset_closure.trans hΩs)) hz
    obtain ⟨z', hz', heq⟩ := hz'
    subst z
    have hm := (extChartAt I_hs α).map_target (interior_subset hz')
    simpa only [ContinuousLinearEquiv.symm_apply_apply, extChartAt_source] using hm
  rw [integral_adjoint_chartPullback_eq_integral_euclidean h α X a
      (H1ComplDirichletToLp q u) test ψ hsrc rfl]
  refine (Sobolev.Euclidean.integral_adjoint_eq_integral_of_tsupport_subset
    ((toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior).measurableSet
      (subset_closure.trans hΩs) hψs v ρ
      (fun z => localDivergence (I := I_hs) h α X ((extChartAt I_hs α).symm (e.symm z)))
      (fun _ => a) A B).trans ?_
  exact integral_chart_adjoint_sub_potential_eq_neg_sum_integral q h α hΩ hΩc hΩs X u
    (b := fun _ => a) continuousOn_const hψ hψc hψs

theorem integral_mul_laplacian_chartPullback_eq_neg_sum_integral
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    (∫ x, H1ComplDirichletToLp q u x * laplacian (leviCivitaConnectionOfMetric h) h
      (chartPullback I_hs α ψ) x ∂riemannianVolumeMeasure (I := I_hs) (M := M) h) =
      -(∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, chartInvGramOnE (I := I_hs) h α i j ((toEuclidean (E := EuN)).symm z) *
          fderiv ℝ ψ z (EuclideanSpace.single j 1)) *
            chartDensityOnE (I := I_hs) h α ((toEuclidean (E := EuN)).symm z))) := by
  let test := smoothScalarDirichletChartPullback q α hψ hψc
    (hψs.trans (subset_closure.trans hΩs))
  have he := integral_adjoint_chartPullback_eq_neg_sum_integral h α hΩ hΩc hΩs 0 0 u
    hψ hψc hψs
  have hleft : (∫ x, H1ComplDirichletToLp q u x *
      laplacian (leviCivitaConnectionOfMetric h) h (chartPullback I_hs α ψ) x
      ∂riemannianVolumeMeasure (I := I_hs) (M := M) h) =
      ∫ x, H1ComplDirichletToLp q u x *
        (ΔGWithBoundary (I := I_hs) h test.smooth test.interior_support x -
          tangentSectionAction (I := I_hs) 0 test.toFun x -
          divergence (I := I_hs) (leviCivitaConnectionOfMetric h)
            (0 : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯) x * test.toFun x -
          0 * test.toFun x) ∂riemannianVolumeMeasure (I := I_hs) (M := M) h := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [tangentSectionAction_zero_of_X_zero (hx := by rfl)]
      simp only [ContMDiffSection.coe_zero]
      rw [divergence_zero]
      simp only [zero_mul, sub_zero]
      rw [Δ_g_with_boundary_def, divergence_g_with_boundary_eq_divergence_metricCov]
      rfl
  refine hleft.trans (he.trans ?_)
  simp only [zero_mul, mul_zero, integral_zero, sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun hΩ.measurableSet
  intro z hz
  dsimp only
  have hzt : (toEuclidean (E := EuN)).symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, rfl⟩ := hΩs (subset_closure hz)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using interior_subset hy
  have hb : chartCoeffOnE (I := I_hs) α 0 i ((toEuclidean (E := EuN)).symm z) = 0 := by
    rw [chartCoeffOnE, chartCoeff_def,
      (trivializationAt EuN (TangentSpace I_hs) α).apply_eq_prod_continuousLinearEquivAt ℝ _
        (extChartAt_symm_mem_trivializationAt_baseSet α hzt)]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply]
  rw [hb]
  simp only [zero_mul, sub_zero]

theorem dirichletWeakFormCompl_apply_eq_integral_chart
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (a Bx : ℝ) (hX : ∀ x : M, h.inner x (X x) (X x) ≤ Bx)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace I_hs x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧ h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I_hs) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let v := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    dirichletWeakFormCompl h X a Bx hX hCg hequiv Cv hCv0 hCvtop hvol u
      (smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α hψ hψc
        (hψs.trans (subset_closure.trans hΩs)))) =
      -(∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, A i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ z -
          B i z * ρ z * ψ z)) - ∫ z in Ω, ρ z * v z * (a * ψ z) := by
  intro e ρ A B v
  rw [dirichletWeakFormCompl_apply_eq_integral_adjoint]
  exact integral_adjoint_chartPullback_eq_neg_sum_integral h α hΩ hΩc hΩs X a u hψ hψc hψs


private theorem dirichletLocalWeakPartialLp_smooth_chartPullback_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {ψ : EuStd → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    (i : Fin (Module.finrank ℝ EuN)) :
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i
      (smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α hψ hψc
        (hψs.trans (subset_closure.trans hΩs)))) : EuStd → ℝ) =ᵐ[volume.restrict Ω]
      fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
  rw [← h1ComplDirichletChartPullback_eq_smoothToH1ComplDirichlet q α hΩ hΩc hΩs hψ hψc hψs]
  apply dirichletLocalWeakPartialLp_h1ComplDirichletChartPullback_eq_ae
  · exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).locallyIntegrable
  · exact DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_contDiffOn
      hΩ (hψ.of_le (by simp)).contDiffOn i

private theorem chartRestrictionLp_smooth_chartPullback_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {ψ : EuStd → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    (chartRestrictionLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q
        (smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α hψ hψc
          (hψs.trans (subset_closure.trans hΩs))))) : EuStd → ℝ) =ᵐ[volume.restrict Ω] ψ := by
  rw [← h1ComplDirichletChartPullback_eq_smoothToH1ComplDirichlet q α hΩ hΩc hΩs hψ hψc hψs]
  exact (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2 _).trans
      (chartInverse_h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs _ hψs)


omit [T2Space M] [CompactSpace M] in
private theorem chart_coefficients_continuousOn
    (h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    ContinuousOn ρ (closure Ω) ∧
      (∀ i j, ContinuousOn (fun z => ρ z * A i j z) (closure Ω)) ∧
      (∀ i, ContinuousOn (fun z => B i z * ρ z) (closure Ω)) := by
  intro e ρ A B
  have hy {z : EuStd} (hz : z ∈ closure Ω) : e.symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, he⟩ := hΩs hz
    subst z
    exact interior_subset (by simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hρ : ContinuousOn ρ (closure Ω) :=
    ((chartDensityOnE_contDiffOn (I := I_hs) h α).comp
      e.symm.contDiff.contDiffOn (fun _ hz => hy hz)).continuousOn
  refine ⟨hρ, ?_, ?_⟩
  · intro i j
    exact hρ.mul (((chartInvGramOnE_contDiffOn (I := I_hs) h α i j).comp
      e.symm.contDiff.contDiffOn (fun _ hz => hy hz)).continuousOn)
  · intro i
    exact (((chartCoeffOnE_contDiffOn (I := I_hs) α X i).comp
      e.symm.contDiff.contDiffOn (fun _ hz => hy hz)).continuousOn).mul hρ


private def dirichletChartWeakForm
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯) (a : ℝ)
    (u v : H1ComplDirichlet q) : ℝ :=
  let e := toEuclidean (E := EuN)
  let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
  let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
  let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
  let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
  let R := (chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  show ℝ from
    -(∑ i, ∑ j, ∫ z in Ω, D i u z * (ρ z * A i j z) * D j v z) +
    (∑ i, ∫ z in Ω, D i u z * (B i z * ρ z) * R v z) -
      (∫ z in Ω, R u z * (ρ z * a) * R v z)


private theorem continuous_dirichletChartWeakForm
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯) (a : ℝ)
    (u : H1ComplDirichlet q) : Continuous (dirichletChartWeakForm q h α hΩ hΩc hΩs X a u) := by
  obtain ⟨hρ, hA, hB⟩ := chart_coefficients_continuousOn h α hΩs X
  let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
  let R := (chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  unfold dirichletChartWeakForm
  apply Continuous.fun_sub
  · apply Continuous.fun_add
    · apply Continuous.fun_neg
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      exact (continuous_setIntegral_weight_mul_lp hΩ.measurableSet hΩc (hA i j) (D i u)).comp
        (D j).continuous
    · apply continuous_finsetSum
      intro i _
      exact (continuous_setIntegral_weight_mul_lp hΩ.measurableSet hΩc (hB i) (D i u)).comp
        R.continuous
  · exact (continuous_setIntegral_weight_mul_lp hΩ.measurableSet hΩc (hρ.mul continuousOn_const)
      (R u)).comp R.continuous


private theorem dirichletChartWeakForm_smooth_chartPullback
    (q h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯) (a : ℝ)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let v := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    dirichletChartWeakForm q h α hΩ hΩc hΩs X a u
      (smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α hψ hψc
        (hψs.trans (subset_closure.trans hΩs)))) =
      -(∑ i, ∫ z in Ω, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z *
        ((∑ j, A i j z * fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ z -
          B i z * ρ z * ψ z)) - ∫ z in Ω, ρ z * v z * (a * ψ z) := by
  intro e ρ A B v
  let test := smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α hψ hψc
    (hψs.trans (subset_closure.trans hΩs)))
  let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
  let R := (chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  have hD (j) : (D j test : EuStd → ℝ) =ᵐ[volume.restrict Ω]
      fun z => fderiv ℝ ψ z (EuclideanSpace.single j 1) :=
    dirichletLocalWeakPartialLp_smooth_chartPullback_coeFn q α hΩ hΩc hΩs hψ hψc hψs j
  have hR : (R test : EuStd → ℝ) =ᵐ[volume.restrict Ω] ψ :=
    chartRestrictionLp_smooth_chartPullback_coeFn q α hΩ hΩc hΩs hψ hψc hψs
  have hRu : (R u : EuStd → ℝ) =ᵐ[volume.restrict Ω] v :=
    chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc (hΩs.trans (image_mono interior_subset)) 2 _
  obtain ⟨hρ, hA, hB⟩ := chart_coefficients_continuousOn h α hΩs X
  exact integral_bilinear_eq_of_ae (volume.restrict Ω) ρ v ψ (R u) (R test) a
    (fun i => D i u) (fun j => D j test)
    (fun j z => fderiv ℝ ψ z (EuclideanSpace.single j 1)) B A hD hR hRu
    (fun i j => integrableOn_weight_mul_lp hΩ.measurableSet hΩc (hA i j) _ _)
    (fun i => integrableOn_weight_mul_lp hΩ.measurableSet hΩc (hB i) _ _)


private theorem dirichletWeakFormCompl_chartPullback_eq_dirichletChartWeakForm
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (a Bx : ℝ) (hX : ∀ x : M, h.inner x (X x) (X x) ≤ Bx)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace I_hs x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧ h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I_hs) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : Sobolev.Euclidean.MemWkp 1 2 ψ Ω) (hψs : tsupport ψ ⊆ Ω) :
    dirichletWeakFormCompl h X a Bx hX hCg hequiv Cv hCv0 hCvtop hvol u
      (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hψ hψs) =
    dirichletChartWeakForm q h α hΩ hΩc hΩs X a u
      (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hψ hψs) := by
  obtain ⟨φ, hφ, hφc, hφs, _, ht⟩ :=
    exists_smooth_tendsto_h1ComplDirichletChartPullback q α hΩ hΩc hΩs hψ hψs
  have hseq (j : ℕ) :
      dirichletWeakFormCompl h X a Bx hX hCg hequiv Cv hCv0 hCvtop hvol u
        (smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α (hφ j) (hφc j)
          ((hφs j).trans (subset_closure.trans hΩs)))) =
      dirichletChartWeakForm q h α hΩ hΩc hΩs X a u
        (smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α (hφ j) (hφc j)
          ((hφs j).trans (subset_closure.trans hΩs)))) :=
    (dirichletWeakFormCompl_apply_eq_integral_chart h α hΩ hΩc hΩs X a Bx hX hCg hequiv
      Cv hCv0 hCvtop hvol u (hφ j) (hφc j) (hφs j)).trans
      (dirichletChartWeakForm_smooth_chartPullback q h α hΩ hΩc hΩs X a u
        (hφ j) (hφc j) (hφs j)).symm
  apply tendsto_nhds_unique
    (((dirichletWeakFormCompl h X a Bx hX hCg hequiv Cv hCv0 hCvtop hvol u).continuous.tendsto _).comp ht)
  convert ((continuous_dirichletChartWeakForm q h α hΩ hΩc hΩs X a u).tendsto _).comp ht using 1
  funext j
  exact hseq j


theorem dirichletWeakFormCompl_apply_h1ComplDirichletChartPullback_eq_integral_chart
    {q : SmoothRiemannianMetric I_hs M}
    (h : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (X : Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯)
    (a Bx : ℝ) (hX : ∀ x : M, h.inner x (X x) (X x) ≤ Bx)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace I_hs x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧ h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I_hs) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (u : H1ComplDirichlet q) {ψ : EuStd → ℝ}
    (hψ : Sobolev.Euclidean.MemWkp 1 2 ψ Ω) (hψs : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let ρ := fun z => chartDensityOnE (I := I_hs) h α (e.symm z)
    let A := fun i j z => chartInvGramOnE (I := I_hs) h α i j (e.symm z)
    let B := fun i z => chartCoeffOnE (I := I_hs) α X i (e.symm z)
    let U := fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm (e.symm z))
    let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
    let w := h1ComplDirichletChartPullback q α hΩ hΩc hΩs hψ hψs
    dirichletWeakFormCompl h X a Bx hX hCg hequiv Cv hCv0 hCvtop hvol u w =
      -(∑ i, ∑ j, ∫ z in Ω, D i u z * (ρ z * A i j z) * D j w z) +
        (∑ i, ∫ z in Ω, D i u z * (B i z * ρ z) * ψ z) -
          (∫ z in Ω, ρ z * U z * (a * ψ z)) := by
  intro e ρ A B U D w
  rw [dirichletWeakFormCompl_chartPullback_eq_dirichletChartWeakForm]
  let R := (chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  have hRu : (R u : EuStd → ℝ) =ᵐ[volume.restrict Ω] U :=
    chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc (hΩs.trans (image_mono interior_subset)) 2 _
  have hRw : (R w : EuStd → ℝ) =ᵐ[volume.restrict Ω] ψ :=
    (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2 _).trans
      (chartInverse_h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hψ hψs)
  change -(∑ i, ∑ j, ∫ z in Ω, D i u z * (ρ z * A i j z) * D j w z) +
    (∑ i, ∫ z in Ω, D i u z * (B i z * ρ z) * R w z) -
      (∫ z in Ω, R u z * (ρ z * a) * R w z) = _
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [hRw] with z hz
    rw [hz]
  · apply integral_congr_ae
    filter_upwards [hRu, hRw] with z hzu hzw
    rw [hzu, hzw]
    ring

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakFormChart.lean ======
