-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/CompactSource.lean, DifferentialGeometry/Analysis/Integration/Lp/SmoothPairing.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletChartSourceIdentification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Calculus.ContDiff.Support
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Submission.DG.Analysis.Integration.Lp.ContinuousOn
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartSourceDual

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/CompactSource.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

private theorem tsupport_tensor_mul_subset {E : Type*} [TopologicalSpace E]
    {τ : ℝ → ℝ} {ψ : E → ℝ} :
    tsupport (fun p : ℝ × E => τ p.1 * ψ p.2) ⊆ tsupport τ ×ˢ tsupport ψ := by
  apply closure_minimal
  · intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨subset_tsupport τ hp.1, subset_tsupport ψ hp.2⟩
  · exact (isClosed_tsupport τ).prod (isClosed_tsupport ψ)

private theorem hasCompactSupport_tensor_mul {E : Type*} [TopologicalSpace E]
    {τ : ℝ → ℝ} {ψ : E → ℝ}
    (hτ : HasCompactSupport τ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun p : ℝ × E => τ p.1 * ψ p.2) :=
  (hτ.isCompact.prod hψ.isCompact).of_isClosed_subset (isClosed_tsupport _)
    tsupport_tensor_mul_subset

private theorem fderiv_tensor_mul_space {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ → ℝ} {ψ : E → ℝ}
    (hτ : Differentiable ℝ τ) (hψ : Differentiable ℝ ψ) (p : ℝ × E) (v : E) :
    fderiv ℝ (fun p : ℝ × E => τ p.1 * ψ p.2) p (0, v) =
      τ p.1 * fderiv ℝ ψ p.2 v := by
  have hτp : DifferentiableAt ℝ (fun p : ℝ × E => τ p.1) p :=
    hτ.differentiableAt.comp p differentiableAt_fst
  have hψp : DifferentiableAt ℝ (fun p : ℝ × E => ψ p.2) p :=
    hψ.differentiableAt.comp p differentiableAt_snd
  rw [fderiv_fun_mul hτp hψp]
  change τ p.1 * (fderiv ℝ (ψ ∘ Prod.snd) p) (0, v) +
    ψ p.2 * (fderiv ℝ (τ ∘ Prod.fst) p) (0, v) = _
  rw [fderiv_comp p hψ.differentiableAt differentiableAt_snd,
    fderiv_comp p hτ.differentiableAt differentiableAt_fst,
    fderiv_snd, fderiv_fst]
  change τ p.1 * fderiv ℝ ψ p.2 v + ψ p.2 * fderiv ℝ τ p.1 0 = _
  simp only [map_zero, mul_zero, add_zero]

theorem integral_tensor_of_compact_source_support
    {d : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKs : K ⊆ Ω)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {S : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : ∀ᵐ p ∂ν, p.2 ∉ K → S p = 0)
    (hP : ∀ j, ∀ᵐ p ∂ν, p.2 ∉ K → P j p = 0)
    (htest : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
      (∫ p, S p * φ p ∂ν) =
        ∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : HasCompactSupport τ) :
    (∫ p, τ p.1 * S p * ψ p.2 ∂ν) =
      ∑ j, ∫ p, τ p.1 * P j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν := by
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      hK hΩ hKs
  have hχψs : tsupport (fun x => χ x * ψ x) ⊆ Ω := tsupport_mul_subset_left.trans hχs
  have hχψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * ψ x) :=
    (hχ.contDiffOn.mul hψ).contDiff_of_tsupport_subset hΩ hχψs
  have hlocal {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
      (fun x => χ x * ψ x) =ᶠ[𝓝 x] ψ := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening hδ K hx)] with y hy
    rw [hχone y (Metric.thickening_subset_cthickening δ K hy), one_mul]
  have h := htest (fun p => τ p.1 * (χ p.2 * ψ p.2))
    ((hτ.comp contDiff_fst).mul (hχψ.comp contDiff_snd))
    (hasCompactSupport_tensor_mul hτc hχc.mul_right)
    (tsupport_tensor_mul_subset.trans (prod_mono (subset_univ _) hχψs))
  have hleft : (∫ p, S p * (τ p.1 * (χ p.2 * ψ p.2)) ∂ν) =
      ∫ p, τ p.1 * S p * ψ p.2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hS] with p hp
    by_cases hx : p.2 ∈ K
    · rw [(hlocal hx).eq_of_nhds]
      ring
    · rw [hp hx]
      ring
  have hright : (∑ j, ∫ p, P j p *
      fderiv ℝ (fun p => τ p.1 * (χ p.2 * ψ p.2)) p (0, EuclideanSpace.single j 1) ∂ν) =
      ∑ j, ∫ p, τ p.1 * P j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hP j] with p hp
    by_cases hx : p.2 ∈ K
    · rw [fderiv_tensor_mul_space (hτ.differentiable (by simp))
        (hχψ.differentiable (by simp)), (hlocal hx).fderiv_eq]
      ring
    · rw [hp hx]
      ring
  exact hleft.symm.trans (h.trans hright)

theorem integral_source_tensor_eq_of_compact_flux_support
    {d : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKs : K ⊆ Ω)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {f B : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable f ν) (hB : LocallyIntegrable B ν)
    (hS : ∀ᵐ p ∂ν, p.2 ∉ K → f p - B p = 0)
    (hP : ∀ j, ∀ᵐ p ∂ν, p.2 ∉ K → P j p = 0)
    (htest : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
      (∫ p, f p * φ p ∂ν) = (∫ p, B p * φ p ∂ν) +
        ∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : HasCompactSupport τ)
    (hft : Integrable (fun p => τ p.1 * f p * ψ p.2) ν)
    (hBt : Integrable (fun p => τ p.1 * B p * ψ p.2) ν) :
    (∫ p, τ p.1 * f p * ψ p.2 ∂ν) = (∫ p, τ p.1 * B p * ψ p.2 ∂ν) +
      ∑ j, ∫ p, τ p.1 * P j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν := by
  have hs : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
      (∫ p, (f p - B p) * φ p ∂ν) =
        ∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
    intro φ hφ hφc hφs
    have hfi : Integrable (fun p => f p * φ p) ν :=
      hf.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    have hBi : Integrable (fun p => B p * φ p) ν :=
      hB.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    simp_rw [sub_mul]
    rw [integral_sub hfi hBi, htest φ hφ hφc hφs]
    ring
  have h := integral_tensor_of_compact_source_support hΩ hK hKs hS hP hs hψ hτ hτc
  simp_rw [mul_sub, sub_mul] at h
  rw [integral_sub hft hBt] at h
  linarith only [h]

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/CompactSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/SmoothPairing.lean ======
section


noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

theorem Lp.eq_of_integral_contDiff_mul_dual_eq_on_denseRange
    {A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : A → X) (hι : DenseRange ι)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (L₁ L₂ : Lp (X →L[ℝ] ℝ) p μ)
    (h : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ x : A, (∫ t, φ t * L₁ t (ι x) ∂μ) = ∫ t, φ t * L₂ t (ι x) ∂μ) :
    L₁ = L₂ := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp L₁).locallyIntegrable hp)
    ((Lp.memLp L₂).locallyIntegrable hp)
  intro φ hφ hφc
  have hint (L : Lp (X →L[ℝ] ℝ) p μ) : Integrable (fun t => φ t • L t) μ :=
    ((Lp.memLp L).locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  apply DFunLike.coe_injective
  apply hι.equalizer (∫ t, φ t • L₁ t ∂μ).continuous (∫ t, φ t • L₂ t ∂μ).continuous
  funext x
  simp only [Function.comp_apply]
  rw [ContinuousLinearMap.integral_apply (hint L₁),
    ContinuousLinearMap.integral_apply (hint L₂)]
  exact h φ hφ hφc x

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/SmoothPairing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletChartSourceIdentification.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology


open Bundle Manifold
open scoped ContDiff Manifold NNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem integral_chart_tensor_test_of_smooth
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (μ : Measure ℝ) {W B : ℝ × EuStd → ℝ}
    {Q : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ}
    (v : SmoothScalarDirichlet q) (τ : ℝ → ℝ)
    (hraw :
      let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
      (∫ p, deriv τ p.1 * W p * ψ p.2 ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ p, τ p.1 * Q j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1)
          ∂μ.prod (volume.restrict Ω)) -
        ∫ p, τ p.1 * B p * ψ p.2 ∂μ.prod (volume.restrict Ω)) :
    (∫ p, deriv τ p.1 * W p *
      H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2))
        ∂μ.prod (volume.restrict Ω)) =
      (∑ j, ∫ p, τ p.1 * Q j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j
        (smoothToH1ComplDirichlet q v) p.2 ∂μ.prod (volume.restrict Ω)) -
      ∫ p, τ p.1 * B p * H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2))
        ∂μ.prod (volume.restrict Ω) := by
  let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  let R := fun z => H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)
    ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  let ν := μ.prod (volume.restrict Ω)
  have hR : R =ᵐ[volume.restrict Ω] ψ := by
    rw [show R = (fun z => smoothToLpDirichlet q v
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) by
      funext z; simp only [R, H1ComplDirichletToLp_smoothToH1ComplDirichlet]]
    have h := ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) v.memLp_two.coeFn_toLp
    change (fun z => v.memLp_two.toLp v.toFun ((extChartAt I_hs α).symm
      ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume.restrict Ω] ψ
    exact h
  have hRp : (fun p : ℝ × EuStd => R p.2) =ᵐ[ν] fun p => ψ p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict Ω)).ae hR
  have hleft : (∫ p, deriv τ p.1 * W p * R p.2 ∂ν) =
      ∫ p, deriv τ p.1 * W p * ψ p.2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hRp] with p hp
    exact congrArg (fun r : ℝ => deriv τ p.1 * W p * r) hp
  have hright : (∫ p, τ p.1 * B p * R p.2 ∂ν) =
      ∫ p, τ p.1 * B p * ψ p.2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hRp] with p hp
    exact congrArg (fun r : ℝ => τ p.1 * B p * r) hp
  have hflux : (∑ j, ∫ p, τ p.1 * Q j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j
      (smoothToH1ComplDirichlet q v) p.2 ∂ν) =
      ∑ j, ∫ p, τ p.1 * Q j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν := by
    apply Finset.sum_congr rfl
    intro j _
    have hD := dirichletLocalWeakPartialLp_smoothToH1ComplDirichlet_coeFn q α hΩ hΩc hΩs j v
    have hDp := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict Ω)).ae hD
    apply integral_congr_ae
    filter_upwards [hDp] with p hp
    exact congrArg (fun r : ℝ => τ p.1 * Q j p * r) hp
  exact hleft.trans (hraw.trans (congrArg₂ (fun a b : ℝ => a - b) hflux hright).symm)

theorem integral_chart_source_dual_of_smooth_tensor_test
    {q : SmoothRiemannianMetric I_hs M} (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (htest : ∀ (τ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      ∀ v : SmoothScalarDirichlet q,
        (∫ t, τ t * β t (smoothToH1ComplDirichlet q v) ∂μ) =
          ∫ p, τ p.1 * f p * v.toFun ((extChartAt I_hs α).symm
            ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) :
    ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) =
        ∫ t, (∫ x in Ω, f (t, x) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) ∂μ := by
  obtain ⟨ℓ, hℓ, _, hℓvar⟩ := exists_lp_chart_source_dual_integral α hΩ hΩc hΩs f
  have heq : β = ℓ := by
    apply MeasureTheory.Lp.eq_of_integral_contDiff_mul_dual_eq_on_denseRange
      (smoothToH1ComplDirichlet q) (denseRange_smoothToH1ComplDirichlet q) (by norm_num)
    intro τ hτ hτc v
    have hτmem : MemLp τ 2 μ := hτ.continuous.memLp_of_hasCompactSupport hτc
    have hτae := hτmem.coeFn_toLp
    have hR : (fun x => H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) =ᵐ[volume.restrict Ω]
          fun x => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x)) := by
      simp only [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
      exact ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) v.memLp_two.coeFn_toLp
    have hpair := hℓ (hτmem.toLp τ) (smoothToH1ComplDirichlet q v)
    have hleft : (∫ t, hτmem.toLp τ t * ℓ t (smoothToH1ComplDirichlet q v) ∂μ) =
        ∫ t, τ t * ℓ t (smoothToH1ComplDirichlet q v) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hτae] with t ht
      rw [ht]
    have hright : (∫ p, hτmem.toLp τ p.1 * f p *
        H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v) ((extChartAt I_hs α).symm
          ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) =
        ∫ p, τ p.1 * f p * v.toFun ((extChartAt I_hs α).symm
          ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω) := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := volume.restrict Ω)).ae hτae,
        (Measure.quasiMeasurePreserving_snd (μ := μ)
          (ν := volume.restrict Ω)).ae hR] with p hτp hRp
      rw [hτp, hRp]
    rw [hleft, hright] at hpair
    exact (htest τ hτ hτc v).trans hpair.symm
  exact heq ▸ hℓvar


omit [T2Space M] [CompactSpace M] in
private theorem smoothScalarDirichlet_chartInverse_bounds
    {q : SmoothRiemannianMetric I_hs M}
    (α : M) {Ω : Set EuStd} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : SmoothScalarDirichlet q) :
    let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
    ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω ∧ MemLp ψ 2 (volume.restrict Ω) := by
  intro ψ
  let U := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) ψ U := by
    apply (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_contDiffOn α v.smooth).comp
      (toEuclidean (E := EuN)).symm.contDiff.contDiffOn
    rintro z ⟨y, hy, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using interior_subset hy
  have hbound : MemLp ψ ∞ (volume.restrict Ω) :=
    (hP.continuousOn.mono hΩs).memLp_top_of_subset_isCompact hΩc hΩ subset_closure
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using (measure_mono (subset_closure : Ω ⊆ closure Ω)).trans_lt hΩc.measure_lt_top⟩
  exact ⟨hP.mono (subset_closure.trans hΩs), hbound.mono_exponent (by simp)⟩

theorem integral_chart_source_dual_eq_of_compact_flux
    {q : SmoothRiemannianMetric I_hs M} (α : M) {Ω K : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    {B : ℝ × EuStd → ℝ} {P : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ}
    (hB : MemLp B 2 (μ.prod (volume.restrict Ω)))
    (hS : ∀ᵐ p ∂μ.prod (volume.restrict Ω), p.2 ∉ K → f p - B p = 0)
    (hP : ∀ j, ∀ᵐ p ∂μ.prod (volume.restrict Ω), p.2 ∉ K → P j p = 0)
    (htest : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
      (∫ p, f p * φ p ∂μ.prod (volume.restrict Ω)) =
        (∫ p, B p * φ p ∂μ.prod (volume.restrict Ω)) +
          ∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂μ.prod (volume.restrict Ω))
    (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ (τ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      ∀ v : SmoothScalarDirichlet q,
        let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
        (∫ t, τ t * β t (smoothToH1ComplDirichlet q v) ∂μ) =
          (∫ p, τ p.1 * B p * ψ p.2 ∂μ.prod (volume.restrict Ω)) +
            ∑ j, ∫ p, τ p.1 * P j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1)
              ∂μ.prod (volume.restrict Ω)) :
    ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) =
        ∫ t, (∫ x in Ω, f (t, x) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) ∂μ := by
  apply integral_chart_source_dual_of_smooth_tensor_test α hΩ hΩc hΩs f β
  intro τ hτ hτc v
  let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  obtain ⟨hψ, hψmem⟩ := smoothScalarDirichlet_chartInverse_bounds α hΩ.measurableSet hΩc hΩs v
  have hτmem : MemLp τ 2 μ := hτ.continuous.memLp_of_hasCompactSupport hτc
  have hint (F : ℝ × EuStd → ℝ) (hF : MemLp F 2 (μ.prod (volume.restrict Ω))) :
      Integrable (fun p => τ p.1 * F p * ψ p.2) (μ.prod (volume.restrict Ω)) := by
    apply (hF.integrable_mul_tensor (hτmem.toLp τ) (hψmem.toLp ψ)).congr
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := volume.restrict Ω)).ae hτmem.coeFn_toLp,
      (Measure.quasiMeasurePreserving_snd (μ := μ)
        (ν := volume.restrict Ω)).ae hψmem.coeFn_toLp] with p hτp hψp
    rw [hτp, hψp]
  have h := DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_source_tensor_eq_of_compact_flux_support
    hΩ hK hKΩ ((Lp.memLp f).locallyIntegrable (by norm_num))
      (hB.locallyIntegrable (by norm_num)) hS hP htest hψ hτ hτc
      (hint f (Lp.memLp f)) (hint B hB)
  exact (hβ τ hτ hτc v).trans h.symm


theorem integral_chart_source_dual_eq_of_compact_flux_pairing
    {q : SmoothRiemannianMetric I_hs M} (α : M) {Ω K : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    {B : ℝ × EuStd → ℝ} {P : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ}
    (hB : MemLp B 2 (μ.prod (volume.restrict Ω)))
    (hS : ∀ᵐ p ∂μ.prod (volume.restrict Ω), p.2 ∉ K → f p - B p = 0)
    (hP : ∀ j, ∀ᵐ p ∂μ.prod (volume.restrict Ω), p.2 ∉ K → P j p = 0)
    (htest : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
      (∫ p, f p * φ p ∂μ.prod (volume.restrict Ω)) =
        (∫ p, B p * φ p ∂μ.prod (volume.restrict Ω)) +
          ∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂μ.prod (volume.restrict Ω))
    (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ (τ : Lp ℝ 2 μ) (v : H1ComplDirichlet q),
      (∫ t, τ t * β t v ∂μ) =
        (∫ p, τ p.1 * B p * H1ComplDirichletToLp q v ((extChartAt I_hs α).symm
          ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) +
          ∑ j, ∫ p, τ p.1 * P j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v p.2
            ∂μ.prod (volume.restrict Ω)) :
    ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) =
        ∫ t, (∫ x in Ω, f (t, x) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) ∂μ := by
  apply integral_chart_source_dual_eq_of_compact_flux α hΩ hΩc hΩs hK hKΩ f hB hS hP htest β
  intro τ hτ hτc v
  let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  have hτmem : MemLp τ 2 μ := hτ.continuous.memLp_of_hasCompactSupport hτc
  have hτp := (Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := volume.restrict Ω)).ae hτmem.coeFn_toLp
  have hR : (fun x => H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) =ᵐ[volume.restrict Ω] ψ := by
    simp only [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) v.memLp_two.coeFn_toLp
  have h := hβ (hτmem.toLp τ) (smoothToH1ComplDirichlet q v)
  have hl : (∫ t, hτmem.toLp τ t * β t (smoothToH1ComplDirichlet q v) ∂μ) =
      ∫ t, τ t * β t (smoothToH1ComplDirichlet q v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hτmem.coeFn_toLp] with t ht
    rw [ht]
  have hb : (∫ p, hτmem.toLp τ p.1 * B p * H1ComplDirichletToLp q
      (smoothToH1ComplDirichlet q v) ((extChartAt I_hs α).symm
        ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) =
      ∫ p, τ p.1 * B p * ψ p.2 ∂μ.prod (volume.restrict Ω) := by
    apply integral_congr_ae
    filter_upwards [hτp, (Measure.quasiMeasurePreserving_snd (μ := μ)
      (ν := volume.restrict Ω)).ae hR] with p hτp hRp
    rw [hτp, hRp]
  have hflux : (∑ j, ∫ p, hτmem.toLp τ p.1 * P j p *
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (smoothToH1ComplDirichlet q v) p.2
        ∂μ.prod (volume.restrict Ω)) =
      ∑ j, ∫ p, τ p.1 * P j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1)
        ∂μ.prod (volume.restrict Ω) := by
    apply Finset.sum_congr rfl
    intro j _
    have hD := dirichletLocalWeakPartialLp_smoothToH1ComplDirichlet_coeFn q α hΩ hΩc hΩs j v
    apply integral_congr_ae
    filter_upwards [hτp, (Measure.quasiMeasurePreserving_snd (μ := μ)
      (ν := volume.restrict Ω)).ae hD] with p hτp hDp
    rw [hτp, hDp]
  rw [hl, hb, hflux] at h
  exact h

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletChartSourceIdentification.lean ======
