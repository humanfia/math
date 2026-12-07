-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffWeakEquation.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquationDensity.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffMetricEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Submission.DG.Analysis.Integration.Lp.ContinuousOn
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartSourceDual
import Submission.DG.Analysis.Parabolic.WeakEquationTensor
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
import Submission.DG.Analysis.Sobolev.WeakDerivativeWeight
import Submission.DG.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffWeakEquation.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

private theorem integrable_tensor_mul_lp
    {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    {μ : Measure Z} {ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Z → ℝ} {ψ : E → ℝ} {c F : Z × E → ℝ}
    (hτ : MemLp τ ∞ μ) (hψ : MemLp ψ ∞ ν)
    (hc : MemLp c ∞ (μ.prod ν)) (hF : MemLp F 2 (μ.prod ν)) :
    Integrable (fun p => τ p.1 * (c p * F p) * ψ p.2) (μ.prod ν) := by
  have hτp := hτ.comp_fst ν
  have hψp := hψ.comp_snd μ
  have hm : MemLp (fun p => τ p.1 * (c p * F p) * ψ p.2) 2 (μ.prod ν) := by
    have hinner := (hF.fun_mul (r := 2) hc).fun_mul (r := 2) hτp
    have houter := hψp.fun_mul (r := 2) hinner
    simpa only [mul_assoc, mul_left_comm, mul_comm] using houter
  exact hm.integrable (by norm_num)

private theorem integrable_fixed_density_tensor_terms
    {d : ℕ} {μ : Measure ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : ℝ → ℝ} {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {r C : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hτ : MemLp τ ∞ μ) (hψ : MemLp ψ ∞ ν)
    (hdψ : ∀ j, MemLp (fun z => fderiv ℝ ψ z (EuclideanSpace.single j 1)) ∞ ν)
    (hη : MemLp η ∞ ν)
    (hηr : MemLp (fun p => η p.2 / r p) ∞ (μ.prod ν))
    (hdηr : ∀ j, MemLp (fun p => fderiv ℝ (fun z => η z.2 / r z) p
      (0, EuclideanSpace.single j 1)) ∞ (μ.prod ν))
    (hC : MemLp C 2 (μ.prod ν)) (hP : ∀ j, MemLp (P j) 2 (μ.prod ν)) :
    (∀ j, Integrable (fun p => τ p.1 * ((η p.2 / r p) * P j p) *
      fderiv ℝ ψ p.2 (EuclideanSpace.single j 1)) (μ.prod ν)) ∧
    (∀ j, Integrable (fun p => τ p.1 * (P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) * ψ p.2) (μ.prod ν)) ∧
    Integrable (fun p => τ p.1 * (η p.2 * C p) * ψ p.2) (μ.prod ν) := by
  refine ⟨fun j => integrable_tensor_mul_lp hτ (hdψ j) hηr (hP j), ?_,
    integrable_tensor_mul_lp hτ hψ (hη.comp_snd μ) hC⟩
  intro j
  simpa only [mul_comm (P j _) (fderiv ℝ (fun z => η z.2 / r z) _
    (0, EuclideanSpace.single j 1))] using
    integrable_tensor_mul_lp hτ hψ (hdηr j) (hP j)

open Bundle Manifold
open scoped ContDiff Manifold NNReal

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

omit [T2Space M] [CompactSpace M] in
private theorem smoothScalarDirichlet_chartInverse_bounds
    {q : SmoothRiemannianMetric I_hs M}
    (α : M) {Ω : Set EuStd} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : SmoothScalarDirichlet q) :
    let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
    ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω ∧ MemLp ψ ∞ (volume.restrict Ω) ∧
      ∀ j : Fin (Module.finrank ℝ EuN),
        MemLp (fun z => fderiv ℝ ψ z (EuclideanSpace.single j 1)) ∞ (volume.restrict Ω) := by
  intro ψ
  let U := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hU : IsOpen U := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) ψ U := by
    apply (scalarOnE_contDiffOn α v.smooth).comp
      (toEuclidean (E := EuN)).symm.contDiff.contDiffOn
    rintro z ⟨y, hy, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using interior_subset hy
  refine ⟨hP.mono (subset_closure.trans hΩs),
    (hP.continuousOn.mono hΩs).memLp_top_of_subset_isCompact hΩc hΩ subset_closure, ?_⟩
  intro j
  have hc := (((hP.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (g := fun _ => EuclideanSpace.single j 1) contDiffOn_const).continuousOn).mono hΩs
  exact hc.memLp_top_of_subset_isCompact hΩc hΩ subset_closure

theorem exists_lp_dual_of_fixed_density_cutoff_equation
    {q : SmoothRiemannianMetric I_hs M} (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} {a b : ℝ} [IsFiniteMeasure (μ.restrict (Icc a b))]
    {O : Set (ℝ × EuStd)} (hO : IsOpen O) (hKO : Icc a b ×ˢ closure Ω ⊆ O)
    {r W C : ℝ × EuStd → ℝ} {P : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ}
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r O) (hrne : ∀ p ∈ O, r p ≠ 0)
    (hC : MemLp C 2 ((μ.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hP : ∀ j, MemLp (P j) 2 ((μ.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hweak : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, W p * fderiv ℝ φ p (1, 0) ∂(μ.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1)
          ∂(μ.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, C p * φ p ∂(μ.restrict (Icc a b)).prod (volume.restrict Ω))
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    let ν := (μ.restrict (Icc a b)).prod (volume.restrict Ω)
    let Q := fun j p => (η p.2 / r p) * P j p
    let B := fun p => η p.2 * C p - ∑ j, P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
    (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
    (∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 (μ.restrict (Icc a b)),
      ∀ τ : Lp ℝ 2 (μ.restrict (Icc a b)), ∀ v : H1ComplDirichlet q,
        (∫ t, τ t * ℓ t v ∂μ.restrict (Icc a b)) =
          (∫ p, τ p.1 * B p * H1ComplDirichletToLp q v
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
          ∑ j, ∫ p, τ p.1 * Q j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v p.2 ∂ν) ∧
    ∀ (v : SmoothScalarDirichlet q) (τ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) τ →
      HasCompactSupport τ → tsupport τ ⊆ Ioo a b →
      let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
      (∫ p, deriv τ p.1 * (η p.2 * W p) * ψ p.2 ∂ν) =
        (∑ j, ∫ p, τ p.1 * Q j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν) -
        ∫ p, τ p.1 * B p * ψ p.2 ∂ν := by
  intro ν Q B
  classical
  let : IsFiniteMeasure (volume.restrict Ω) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  have hlift {f : ℝ × EuStd → ℝ} (hf : ContinuousOn f O) : MemLp f ∞ ν := by
    have hb := (hf.mono hKO).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (μ.restrict (Icc a b)).prod volume)
    rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset (Subset.rfl : Icc a b ⊆ Icc a b)] at hb
    exact hb
  have hηall : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuStd => η p.2) O :=
    (hη.comp contDiff_snd).contDiffOn
  have hηr : MemLp (fun p : ℝ × EuStd => η p.2 / r p) ∞ ν :=
    hlift (hηall.div hr hrne).continuousOn
  have hdηr (j) : MemLp (fun p => fderiv ℝ (fun z : ℝ × EuStd => η z.2 / r z) p
      (0, EuclideanSpace.single j 1)) ∞ ν :=
    hlift (((hηall.div hr hrne).fderiv_of_isOpen (m := (⊤ : ℕ∞)) hO (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have hQ (j) : MemLp (Q j) 2 ν := by
    simpa only [Q] using hηr.fun_mul (r := 2) (hP j)
  have hB : MemLp B 2 ν := by
    apply (hlift hηall.continuousOn).fun_mul (r := 2) hC |>.sub
    apply memLp_finsetSum
    intro j _
    exact (hP j).fun_mul (r := 2) (hdηr j)
  refine ⟨hQ, hB, exists_lp_chart_source_sub_divergence_dual α hΩ hΩc hΩs hB hQ, ?_⟩
  intro v τ hτ hτc hτs ψ
  obtain ⟨hψ, hψmem, hdψmem⟩ :=
    smoothScalarDirichlet_chartInverse_bounds α hΩ.measurableSet hΩc hΩs v
  have hτmem : MemLp τ ∞ (μ.restrict (Icc a b)) :=
    hτ.continuous.memLp_top_of_hasCompactSupport hτc _
  have hηsp : MemLp η ∞ (volume.restrict Ω) :=
    hη.continuous.memLp_top_of_hasCompactSupport hηc _
  obtain ⟨hmain, herr, hsource⟩ := integrable_fixed_density_tensor_terms
    hτmem hψmem hdψmem hηsp hηr hdηr hC hP
  have hmem : ∀ᵐ p ∂ν, p ∈ Icc a b ×ˢ Ω := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hΩ.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨ht, hz⟩
  have hgood : ∀ᵐ p ∂ν, DifferentiableAt ℝ ψ p.2 ∧ DifferentiableAt ℝ r p ∧ r p ≠ 0 := by
    filter_upwards [hmem] with p hp
    have hpO := hKO ⟨hp.1, subset_closure hp.2⟩
    exact ⟨(hψ.contDiffAt (hΩ.mem_nhds hp.2)).differentiableAt (by simp),
      (hr.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp), hrne p hpO⟩
  exact integral_fixed_density_tensor_test (fun j => EuclideanSpace.single j 1)
    hΩ hη hηc hηs hψ hgood hweak hτ hτc hτs hmain herr hsource

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffWeakEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquationDensity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem integral_fixed_density_eq_of_weighted_identity
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    (q : SmoothRiemannianMetric I M) (α : M)
    {J : Set ℝ} (hJ : IsOpen J) (hJD : J ⊆ D.regular)
    {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩs : Ω ⊆ chartTargetEuclid (I := I) α)
    {ν : Measure (ℝ × EuStd)} {U F : ℝ × EuStd → ℝ}
    (hU : LocallyIntegrable (fun p => densityOnEuclid (I := I) q α p.2 * U p) ν)
    (hF : LocallyIntegrable F ν) (L : ((ℝ × EuStd) → ℝ) → ℝ)
    (hweak : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ p, densityOnEuclid (I := I) (g p.1) α p.2 * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        L φ - ∫ p, F p * φ p ∂ν)
    {φ : ℝ × EuStd → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ J ×ˢ Ω) :
    let σ := fun p : ℝ × EuStd => densityOnEuclid (I := I) q α p.2
    let r := fun p : ℝ × EuStd => densityOnEuclid (I := I) (g p.1) α p.2 / σ p
    (∫ p, σ p * U p * fderiv ℝ φ p (1, 0) ∂ν) = L (fun p => φ p / r p) -
      ∫ p, ((r p)⁻¹ * F p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)) * φ p ∂ν := by
  intro σ r
  let G : MetricConnectionFamilyOn (I := I) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hρ := (densityOnEuclid_family_contDiffOn (G := G) hG hJD α).mono
    (prod_mono Subset.rfl hΩs)
  have hσ : ContDiffOn ℝ (⊤ : ℕ∞) σ (J ×ˢ Ω) :=
    (densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn (fun p hp => hΩs hp.2)
  have hσne (p : ℝ × EuStd) (hp : p ∈ J ×ˢ Ω) : σ p ≠ 0 :=
    (densityOnEuclid_pos q α (hΩs hp.2)).ne'
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r (J ×ˢ Ω) := hρ.div hσ hσne
  have hrne (p : ℝ × EuStd) (hp : p ∈ J ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (densityOnEuclid_pos (g p.1) α (hΩs hp.2)).ne' (hσne p hp)
  apply Sobolev.integral_fderiv_eq_of_weighted_identity
    (hJ.prod hΩ) (1, 0) hU hF hr hrne L
  · intro ψ hψ hψc hψs
    have heq : (∫ p, r p * (σ p * U p) * fderiv ℝ ψ p (1, 0) ∂ν) =
        ∫ p, densityOnEuclid (I := I) (g p.1) α p.2 * U p * fderiv ℝ ψ p (1, 0) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ J ×ˢ Ω
      · dsimp only [r]
        field_simp [hσne p hp]
      · have hd : fderiv ℝ ψ p = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hp (hψs h))
        simp only [hd, zero_apply, mul_zero]
    rw [heq]
    exact hweak ψ hψ hψc hψs
  · exact hφ
  · exact hφc
  · exact hφs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquationDensity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffMetricEquation.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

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

theorem exists_lp_dual_of_cutoff_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    (q : SmoothRiemannianMetric I_hs M) (α : M)
    {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {μ₀ : Measure ℝ} {a b : ℝ} [IsFiniteMeasure (μ₀.restrict (Icc a b))]
    (hreg : Icc a b ⊆ D.regular)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω₀) :
    let μ := μ₀.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let σ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ {U S : ℝ × EuStd → ℝ} {K : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ},
      MemLp U 2 ν → MemLp S 2 ν → (∀ i, MemLp (K i) 2 ν) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, S p * φ p ∂ν) →
      let C := fun p => (r p)⁻¹ * S p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)
      let Q := fun j p => ∑ i, (η p.2 / r p) * A i j p * K i p
      let B := fun p => η p.2 * C p -
        ∑ i, ∑ j, A i j p * K i p *
          fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
      (∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
        ∀ τ : Lp ℝ 2 μ, ∀ v : H1ComplDirichlet q,
          (∫ t, τ t * ℓ t v ∂μ) =
            (∫ p, τ p.1 * B p * H1ComplDirichletToLp q v
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
            ∑ j, ∫ p, τ p.1 * Q j p *
              dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c (hΩ₀Ω.trans hΩs) j v p.2 ∂ν) ∧
      ∀ (v : SmoothScalarDirichlet q) (τ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ → tsupport τ ⊆ Ioo a b →
        let ψ := fun z => v.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
        (∫ p, deriv τ p.1 * (η p.2 * (σ p * U p)) * ψ p.2 ∂ν) =
          (∑ j, ∫ p, τ p.1 * Q j p *
            fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν) -
          ∫ p, τ p.1 * B p * ψ p.2 ∂ν := by
  intro μ ν ρ σ r A U S K hU hS hK hweak C Q B
  classical
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ chartTargetEuclid (I := I_hs) α :=
    hΩs.trans (image_mono interior_subset)
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hchart)
  have hσall : ContDiffOn ℝ (⊤ : ℕ∞) σ (D.regular ×ˢ Ω) :=
    (densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun p hp => hchart hp.2)
  have hσne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : σ p ≠ 0 :=
    (densityOnEuclid_pos q α (hchart hp)).ne'
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : ρ p ≠ 0 :=
    (densityOnEuclid_pos (g p.1) α (hchart hp)).ne'
  have hrall : ContDiffOn ℝ (⊤ : ℕ∞) r (D.regular ×ˢ Ω) :=
    hρall.div hσall (fun p hp => hσne p hp.2)
  have hrne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (hρne p hp.2) (hσne p hp.2)
  have hAall (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ Ω) :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α
      hΩs i j
  have hlift (f : ℝ × EuStd → ℝ) (hc : ContinuousOn f (D.regular ×ˢ Ω)) : MemLp f ∞ ν := by
    have hb := (hc.mono (prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (μ₀.restrict (Icc a b)).prod volume)
    rw [← Measure.prod_restrict,
      Measure.restrict_restrict_of_subset (Subset.rfl : Icc a b ⊆ Icc a b)] at hb
    exact hb
  have hrinv : MemLp (fun p => (r p)⁻¹) ∞ ν := hlift _ (hrall.inv hrne).continuousOn
  have hrt : MemLp (fun p => fderiv ℝ r p (1, 0)) ∞ ν :=
    hlift _ ((hrall.fderiv_of_isOpen (m := (⊤ : ℕ∞)) (D.regular_isOpen.prod hΩ) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hσmem : MemLp σ ∞ ν := hlift _ hσall.continuousOn
  have hAmem (i j) : MemLp (A i j) ∞ ν := hlift _ (hAall i j).continuousOn
  have hC : MemLp C 2 ν :=
    (hrinv.fun_mul (r := 2) hS).sub
      ((hrinv.fun_mul (r := ∞) hrt).fun_mul (r := 2) (hσmem.fun_mul (r := 2) hU))
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans hΩs
  let P := fun j p => ∑ i, A i j p * K i p
  have hP (j) : MemLp (P j) 2 ν := by
    apply memLp_finsetSum
    intro i _
    exact (hAmem i j).fun_mul (r := 2) (hK i)
  have hSsub : Ioo a b ×ˢ Ω₀ ⊆ D.regular ×ˢ Ω := by
    intro p hp
    exact ⟨hreg (Ioo_subset_Icc_self hp.1), hsub hp.2⟩
  have hr := hrall.mono hSsub
  have hfixed : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ p, σ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ i, ∑ j, ∫ p, A i j p * K i p *
          fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, C p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact integral_fixed_density_eq_of_weighted_identity hG q α isOpen_Ioo
      (Ioo_subset_Icc_self.trans hreg) hΩ₀ (hsub.trans hchart)
      ((hσmem.fun_mul (r := 2) hU).locallyIntegrable (by norm_num))
      (hS.locallyIntegrable (by norm_num))
      (fun ψ => ∑ i, ∑ j, ∫ p, A i j p * K i p *
        fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν) hweak hφ hφc hφs
  have hw : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ p, (σ p * U p) * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => ψ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    have hψrs : tsupport (fun z => ψ z / r z) ⊆ Ioo a b ×ˢ Ω₀ := by
      simpa only [div_eq_mul_inv] using (tsupport_mul_subset_left (f := ψ) (g := fun z => (r z)⁻¹)).trans hψs
    have hψr : ContDiff ℝ (⊤ : ℕ∞) (fun z => ψ z / r z) :=
      (hψ.contDiffOn.div hr (fun p hp => hrne p (hSsub hp))).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hΩ₀) hψrs
    have hψrc : HasCompactSupport (fun z => ψ z / r z) := by
      exact hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) (by
        simpa only [div_eq_mul_inv] using (tsupport_mul_subset_left (f := ψ) (g := fun z => (r z)⁻¹)))
    have hdψ (j) : MemLp (fun p => fderiv ℝ (fun z => ψ z / r z) p (0, EuclideanSpace.single j 1)) ∞ ν :=
      ((hψr.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
        (hψrc.fderiv_apply ℝ (0, EuclideanSpace.single j 1)) ν
    have hin (i j) : Integrable (fun p => A i j p * K i p *
        fderiv ℝ (fun z => ψ z / r z) p (0, EuclideanSpace.single j 1)) ν :=
      ((((hAmem i j).fun_mul (r := 2) (hK i)).fun_mul (r := 2) (hdψ j)).integrable (by norm_num))
    have heach (j) : (∫ p, P j p * fderiv ℝ (fun z => ψ z / r z) p
        (0, EuclideanSpace.single j 1) ∂ν) =
        ∑ i, ∫ p, A i j p * K i p * fderiv ℝ (fun z => ψ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν := by
      simp only [P, Finset.sum_mul]
      exact integral_finsetSum _ (fun i _ => hin i j)
    simp_rw [heach]
    rw [Finset.sum_comm]
    exact hfixed ψ hψ hψc hψs
  have hKO : Icc a b ×ˢ closure Ω₀ ⊆ D.regular ×ˢ Ω := by
    intro p hp
    exact ⟨hreg hp.1, hΩ₀Ω hp.2⟩
  have hηc : HasCompactSupport η :=
    hΩ₀c.of_isClosed_subset (isClosed_tsupport η) (hηs.trans subset_closure)
  have hcore := exists_lp_dual_of_fixed_density_cutoff_equation
    (q := q) α hΩ₀ hΩ₀c hΩ₀s (D.regular_isOpen.prod hΩ) hKO hrall hrne
    hC hP hw hη hηc hηs
  have hQeq (j) (p : ℝ × EuStd) : (η p.2 / r p) * P j p = Q j p := by
    simp only [P, Q, Finset.mul_sum, mul_assoc]
  have hBeq (p : ℝ × EuStd) : (η p.2 * C p - ∑ j, P j p * fderiv ℝ
      (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) = B p := by
    simp only [P, B, Finset.sum_mul]
    rw [Finset.sum_comm]
  simpa only [hQeq, hBeq] using hcore

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffMetricEquation.lean ======
