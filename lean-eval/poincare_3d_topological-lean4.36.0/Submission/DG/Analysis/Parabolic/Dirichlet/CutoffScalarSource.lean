-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffForcing.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffScalarSource.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletLocalForm
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartSourceDual
import Submission.DG.Analysis.Integration.Lp.Pairing
import Submission.DG.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import Submission.DG.Analysis.Sobolev.Euclidean.DivergenceForm
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartSourceIdentification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffForcing.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

private theorem ae_eq_add_of_ae_ae_eq_sub
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν]
    (P : Lp ℝ 2 (μ.prod ν)) {Q E R : A × B → ℝ}
    (hQ : MemLp Q 2 (μ.prod ν)) (hE : MemLp E 2 (μ.prod ν))
    (hP : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, P (t, x) = R (t, x))
    (hR : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, Q (t, x) = R (t, x) - E (t, x)) :
    P =ᵐ[μ.prod ν] fun p => Q p + E p := by
  let Q' := hQ.toLp Q
  let E' := hE.toLp E
  have hmeas : MeasurableSet {p | P p = Q' p + E' p} :=
    (Lp.stronglyMeasurable P).measurableSet_eq_fun
      ((Lp.stronglyMeasurable Q').add (Lp.stronglyMeasurable E'))
  have heq : P =ᵐ[μ.prod ν] fun p => Q' p + E' p := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    filter_upwards [hP, hR, Measure.ae_ae_of_ae_prod hQ.coeFn_toLp,
      Measure.ae_ae_of_ae_prod hE.coeFn_toLp] with t hPt hRt hQt hEt
    filter_upwards [hPt, hRt, hQt, hEt] with x hPx hRx hQx hEx
    change P (t, x) = hQ.toLp Q (t, x) + hE.toLp E (t, x)
    rw [hQx, hEx, hRx]
    linarith
  filter_upwards [heq, hQ.coeFn_toLp, hE.coeFn_toLp] with p hp hQp hEp
  change P p = hQ.toLp Q p + hE.toLp E p at hp
  rwa [hQp, hEp] at hp

section

variable {A B X ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [SFinite ν]
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

private theorem integral_dual_add_eq_source_add
    (D : ι → X →L[ℝ] Lp ℝ 2 ν) {Q Mx Ex : ι → A × B → ℝ}
    (hQ : ∀ j, MemLp (Q j) 2 (μ.prod ν))
    (hE : ∀ j, MemLp (Ex j) 2 (μ.prod ν))
    (hME : ∀ j, Mx j =ᵐ[μ.prod ν] fun p => Q j p + Ex j p)
    (ℓ Lm : Lp (X →L[ℝ] ℝ) 2 μ) (S : Lp ℝ 2 μ → X → ℝ)
    (hℓ : ∀ (τ : Lp ℝ 2 μ) (v : X), (∫ t, τ t * ℓ t v ∂μ) = S τ v -
      ∑ j, ∫ p, τ p.1 * Q j p * D j v p.2 ∂μ.prod ν)
    (hLm : ∀ (τ : Lp ℝ 2 μ) (v : X), (∫ t, τ t * Lm t v ∂μ) =
      ∑ j, ∫ p, τ p.1 * Mx j p * D j v p.2 ∂μ.prod ν)
    (τ : Lp ℝ 2 μ) (v : X) :
    (∫ t, τ t * (ℓ + Lm) t v ∂μ) = S τ v +
      ∑ j, ∫ p, τ p.1 * Ex j p * D j v p.2 ∂μ.prod ν := by
  have h1 : Integrable (fun t => τ t * ℓ t v) μ :=
    (Lp.memLp τ).integrable_mul ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp ℓ)
  have h2 : Integrable (fun t => τ t * Lm t v) μ :=
    (Lp.memLp τ).integrable_mul ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp Lm)
  have hparts (j) : (∫ p, τ p.1 * Mx j p * D j v p.2 ∂μ.prod ν) =
      (∫ p, τ p.1 * Q j p * D j v p.2 ∂μ.prod ν) +
      ∫ p, τ p.1 * Ex j p * D j v p.2 ∂μ.prod ν := by
    rw [← integral_add (MemLp.integrable_mul_tensor (hQ j) τ (D j v))
      (MemLp.integrable_mul_tensor (hE j) τ (D j v))]
    apply integral_congr_ae
    filter_upwards [hME j] with p hp
    rw [hp]
    ring
  have hadd : (∫ t, τ t * (ℓ + Lm) t v ∂μ) =
      (∫ t, τ t * ℓ t v ∂μ) + ∫ t, τ t * Lm t v ∂μ := by
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add ℓ Lm] with t ht
    rw [ht]
    change τ t * (ℓ t v + Lm t v) = _
    ring
  rw [hadd, hℓ, hLm]
  simp_rw [hparts, Finset.sum_add_distrib]
  ring

end

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance h1ComplDirichletBilinearSeminormed
    {q : SmoothRiemannianMetric I_hs M} :
    SeminormedAddCommGroup (H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ
    (H1ComplDirichlet q) (H1ComplDirichlet q →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

omit [T2Space M] [CompactSpace M] in
private theorem memLp_cutoff_gradient_flux_error
    (q : SmoothRiemannianMetric I_hs M)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict J)
    {V : ℝ × EuStd → ℝ} (hV : MemLp V 2 (μ.prod (volume.restrict Ω)))
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ∀ j, MemLp (fun p : ℝ × EuStd => ∑ i,
      (MetricExtension.densityOnEuclid q α p.2 * MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2) *
        fderiv ℝ η p.2 (EuclideanSpace.single i 1) * V p) 2 (μ.prod (volume.restrict Ω)) := by
  have htarget : closure Ω ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    hΩs.trans (image_mono interior_subset)
  have hcjoint (i j) : ContinuousOn (fun p : ℝ × EuStd =>
      MetricExtension.densityOnEuclid q α p.2 * MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2)
        (J ×ˢ closure Ω) :=
    (((MetricExtension.densityOnEuclid_contDiffOn q α).comp (s := J ×ˢ closure Ω) contDiff_snd.contDiffOn
      (fun p hp => htarget hp.2)).mul
        (MetricExtension.invGramOnEuclid_family_contDiffOn hG hJ α hΩs i j)).continuousOn
  have hcoeff (i j) : MemLp (fun p : ℝ × EuStd =>
      (MetricExtension.densityOnEuclid q α p.2 * MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2) *
        fderiv ℝ η p.2 (EuclideanSpace.single i 1)) ∞ (μ.prod (volume.restrict Ω)) := by
    have hdiff : Continuous (fun p : ℝ × EuStd => fderiv ℝ η p.2 (EuclideanSpace.single i 1)) :=
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd
    have h := ((hcjoint i j).mul hdiff.continuousOn).memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJc.measurableSet.prod hΩ.measurableSet) (prod_mono Subset.rfl subset_closure)
      (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure (Measure.prod_mono hμ le_rfl)
  intro j
  exact memLp_finsetSum Finset.univ fun i _ =>
    (hcoeff i j).fun_mul (r := 2) hV

private theorem exists_local_dirichlet_main_flux_dual
    (q : SmoothRiemannianMetric I_hs M)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (F : ℝ → H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ)
    (hF : ∀ t u v, F t u v = ∑ i, ∑ j, ∫ x,
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u x *
        (MetricExtension.densityOnEuclid q α x * MetricExtension.invGramOnEuclid (G.metric t) α i j x) *
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v x ∂volume.restrict Ω)
    {μ : Measure ℝ} [SFinite μ] (hμ : μ ≤ volume.restrict J)
    (v : Lp (H1ComplDirichlet q) 2 μ) :
    ∃ P : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
      (∀ j, ∀ᵐ t ∂μ, (fun x => P j (t, x)) =ᵐ[volume.restrict Ω]
        fun x => ∑ i, (MetricExtension.densityOnEuclid q α x * MetricExtension.invGramOnEuclid (G.metric t) α i j x) *
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) x) ∧
      (∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
        (∫ t, τ t * ℓ t z ∂μ) =
          ∑ j, ∫ p, τ p.1 * P j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2
            ∂μ.prod (volume.restrict Ω)) ∧
      ∀ z : Lp (H1ComplDirichlet q) 2 μ,
        Integrable (fun t => F t (v t) (z t)) μ ∧
        (∫ t, ℓ t (z t) ∂μ) = ∫ t, F t (v t) (z t) ∂μ := by
  let c := fun i j (p : ℝ × EuStd) => MetricExtension.densityOnEuclid q α p.2 *
    MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2
  have hc (i j) : MemLp (c i j) ∞ (μ.prod (volume.restrict Ω)) := by
    have hcont : ContinuousOn (c i j) (J ×ˢ closure Ω) :=
      (((MetricExtension.densityOnEuclid_contDiffOn q α).comp (s := J ×ˢ closure Ω) contDiff_snd.contDiffOn
        (fun p hp => (hΩs.trans (image_mono interior_subset)) hp.2)).mul
        (MetricExtension.invGramOnEuclid_family_contDiffOn hG hJ α hΩs i j)).continuousOn
    have h := hcont.memLp_top_of_subset_isCompact (hJc.prod hΩc)
      (hJc.measurableSet.prod hΩ.measurableSet) (prod_mono Subset.rfl subset_closure)
      (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure (Measure.prod_mono hμ le_rfl)
  obtain ⟨P, hP, hp⟩ := MeasureTheory.exists_lp_flux_of_bilinear_integral
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs) c hc F hF v
  obtain ⟨ℓ, hℓ, _, hℓv⟩ := exists_lp_chart_divergence_dual_integral_integral α hΩ hΩc hΩs P
  exact ⟨P, ℓ, hP, hℓ, fun z => ⟨(hp z).1, (hℓv z).trans (hp z).2.symm⟩⟩

theorem exists_cutoff_forcing_dual
    (q : SmoothRiemannianMetric I_hs M)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict J)
    (V : ℝ × EuStd → ℝ) (hV : MemLp V 2 (μ.prod (volume.restrict Ω)))
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (v : Lp (H1ComplDirichlet q) 2 μ)
    (ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (F : ℝ → H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ)
    (hF : ∀ t u z, F t u z = ∑ i, ∑ j, ∫ x in Ω,
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u x *
        (MetricExtension.densityOnEuclid q α x * MetricExtension.invGramOnEuclid (G.metric t) α i j x) *
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z x)
    (Q : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ) (B : ℝ × EuStd → ℝ)
    (hQ : ∀ j, MemLp (Q j) 2 (μ.prod (volume.restrict Ω)))
    (hℓ : ∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
      (∫ t, τ t * ℓ t z ∂μ) =
        (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) -
          ∑ j, ∫ p, τ p.1 * Q j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2
            ∂μ.prod (volume.restrict Ω)) :
    let c := fun i j (p : ℝ × EuStd) => MetricExtension.densityOnEuclid q α p.2 *
      MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2
    let E := fun j (p : ℝ × EuStd) => ∑ i, c i j p * fderiv ℝ η p.2 (EuclideanSpace.single i 1) * V p
    (∀ j, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict Ω,
      Q j (t, x) = (∑ i, c i j (t, x) * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) x) - E j (t, x)) →
    ∃ Lm : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
      (∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
        (∫ t, τ t * (ℓ + Lm) t z ∂μ) =
          (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) +
            ∑ j, ∫ p, τ p.1 * E j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2
              ∂μ.prod (volume.restrict Ω)) ∧
      ∀ z : Lp (H1ComplDirichlet q) 2 μ,
        (∫ t, Lm t (z t) ∂μ) = ∫ t, F t (v t) (z t) ∂μ := by
  let : IsLocallyFiniteMeasure μ := Measure.isLocallyFiniteMeasure_of_le hμ
  intro c E hflux
  have hE : ∀ j, MemLp (E j) 2 (μ.prod (volume.restrict Ω)) :=
    memLp_cutoff_gradient_flux_error q hG hJc hJ α hΩ hΩc hΩs hμ hV hη
  obtain ⟨P, Lm, hP, hLm, hpair⟩ := exists_local_dirichlet_main_flux_dual q hG hJc hJ α hΩ hΩc hΩs F hF hμ v
  have hPE (j) : P j =ᵐ[μ.prod (volume.restrict Ω)] fun p => Q j p + E j p :=
    ae_eq_add_of_ae_ae_eq_sub (μ := μ) (ν := volume.restrict Ω) (P j)
      (Q := Q j) (E := E j)
      (R := fun p => ∑ i, c i j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v p.1) p.2)
      (hQ j) (hE j) (hP j) (hflux j)
  exact ⟨Lm, integral_dual_add_eq_source_add
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs) hQ hE hPE ℓ Lm _ hℓ hLm,
    fun z => (hpair z).2⟩

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffForcing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffScalarSource.lean ======
section


noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

section Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem exists_lp_scalar_source_of_weak_gradient
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {Ω : Set E} (hΩ : IsOpen Ω)
    (B V : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (H : Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    {A : Fin d → Fin d → ℝ × E → ℝ}
    (hA : ∀ i j, MemLp (A i j) ∞ (μ.prod (volume.restrict Ω)))
    (hDA : ∀ i j, MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1))
      ∞ (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ i j, ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A i j (t, x)) Ω)
    (hweak : ∀ j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H j (t, x)) (fun x => V (t, x)) Ω) :
    ∃ f : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (f =ᵐ[μ.prod (volume.restrict Ω)] fun p => B p - ∑ i, ∑ j,
        (A i j p * H j p +
          fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V p)) ∧
      ∀ (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
        (∫ p, f p * φ p ∂μ.prod (volume.restrict Ω)) =
          (∫ p, B p * φ p ∂μ.prod (volume.restrict Ω)) +
            ∑ j, ∫ p, (∑ i, A i j p * V p) *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω) := by
  obtain ⟨D, hD, hDtest⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_lp_divergence_of_weakPartials
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ (fun _ => V) (fun _ => H)
      hA hDA hAsmooth (fun _ => hweak)
  refine ⟨B - D, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub B D, hD] with p hp hDp
    simpa only [Pi.sub_apply, hDp] using hp
  · intro φ hφ hφc hφs
    have hBint : Integrable (fun p => B p * φ p) (μ.prod (volume.restrict Ω)) :=
      (Lp.memLp B).locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    have hDint : Integrable (fun p => D p * φ p) (μ.prod (volume.restrict Ω)) :=
      (Lp.memLp D).locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    have heq : (∫ p, (B - D) p * φ p ∂μ.prod (volume.restrict Ω)) =
        (∫ p, B p * φ p ∂μ.prod (volume.restrict Ω)) -
          ∫ p, D p * φ p ∂μ.prod (volume.restrict Ω) := by
      rw [← integral_sub hBint hDint]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub B D] with p hp
      simp only [hp, Pi.sub_apply, sub_mul]
    rw [heq, hDtest φ hφ hφc hφs, sub_neg_eq_add]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [Finset.sum_mul]
    symm
    apply integral_finsetSum
    intro i _
    have hflux : MemLp (fun p => A i j p * V p) 2 (μ.prod (volume.restrict Ω)) :=
      (hA i j).fun_mul (r := 2) (Lp.memLp V)
    exact (hflux.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))

end Euclidean

open Manifold
open scoped ContDiff Manifold

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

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

omit [T2Space M] [CompactSpace M] in
private theorem exists_lp_scalar_source_of_cutoff_gradient
    (q : SmoothRiemannianMetric I_hs M)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hμ : μ ≤ volume.restrict J)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (B V : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (H : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hweak : ∀ j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H j (t, x)) (fun x => V (t, x)) Ω) :
    let A := fun i j (p : ℝ × EuStd) =>
      (MetricExtension.densityOnEuclid q α p.2 *
        MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2) *
          fderiv ℝ η p.2 (EuclideanSpace.single i 1)
    ∃ f : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (f =ᵐ[μ.prod (volume.restrict Ω)] fun p => B p - ∑ i, ∑ j,
        (A i j p * H j p +
          fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V p)) ∧
      ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω →
        (∫ p, f p * φ p ∂μ.prod (volume.restrict Ω)) =
          (∫ p, B p * φ p ∂μ.prod (volume.restrict Ω)) +
            ∑ j, ∫ p, (∑ i, A i j p * V p) *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω) := by
  intro A
  let U := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hU : IsOpen U := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hUt : U ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    image_mono interior_subset
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ U) := by
    have hden : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × EuStd => MetricExtension.densityOnEuclid q α p.2)
        (D.regular ×ˢ U) :=
      (MetricExtension.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
        (fun p hp => hUt hp.2)
    have hηd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × EuStd => fderiv ℝ η p.2 (EuclideanSpace.single i 1)) :=
      (hη.contDiff_fderiv_apply (by simp)).comp
        (f := fun p : ℝ × EuStd => (p.2, EuclideanSpace.single i 1)) (contDiff_snd.prodMk contDiff_const)
    exact (hden.mul (MetricExtension.invGramOnEuclid_family_contDiffOn
      hG Subset.rfl α (show U ⊆ U from Subset.rfl) i j)).mul hηd.contDiffOn
  have hAmem (i j) : MemLp (A i j) ∞ (μ.prod (volume.restrict Ω)) := by
    have h := ((hA i j).continuousOn.mono (prod_mono hJ hΩs)).memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJc.measurableSet.prod hΩ.measurableSet) (prod_mono Subset.rfl subset_closure)
      (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure (Measure.prod_mono hμ le_rfl)
  have hDA (i j) : MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1))
      ∞ (μ.prod (volume.restrict Ω)) := by
    have hc := (spatialFDeriv_contDiffOn (G := fun t x => A i j (t, x))
      D.regular_isOpen.uniqueDiffOn hU (hA i j)).clm_apply
      (contDiffOn_const (c := EuclideanSpace.single j 1))
    have h := (hc.continuousOn.mono (prod_mono hJ hΩs)).memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJc.measurableSet.prod hΩ.measurableSet) (prod_mono Subset.rfl subset_closure)
      (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure (Measure.prod_mono hμ le_rfl)
  have hAsmooth (i j) : ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A i j (t, x)) Ω := by
    filter_upwards [(ae_restrict_mem hJc.measurableSet).filter_mono (ae_mono hμ)] with t ht
    exact (hA i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨hJ ht, hΩs (subset_closure hx)⟩)
  exact exists_lp_scalar_source_of_weak_gradient hΩ B V H
    hAmem hDA hAsmooth hweak

theorem exists_lp_scalar_source_of_cutoff_pairing
    (q : SmoothRiemannianMetric I_hs M)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict J)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηs : tsupport η ⊆ Ω)
    {B V : ℝ × EuStd → ℝ}
    (hB : MemLp B 2 (μ.prod (volume.restrict Ω)))
    (hV : MemLp V 2 (μ.prod (volume.restrict Ω)))
    (H : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hweak : ∀ j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H j (t, x)) (fun x => hV.toLp V (t, x)) Ω)
    (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ :
      let E := fun j p => ∑ i,
        (MetricExtension.densityOnEuclid q α p.2 *
          MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2) *
            fderiv ℝ η p.2 (EuclideanSpace.single i 1) * V p
      ∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
        (∫ t, τ t * β t z ∂μ) =
          (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2))
            ∂μ.prod (volume.restrict Ω)) +
          ∑ j, ∫ p, τ p.1 * E j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2
            ∂μ.prod (volume.restrict Ω)) :
    ∃ f : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      let P := fun i j (p : ℝ × EuStd) =>
        (MetricExtension.densityOnEuclid q α p.2 *
          MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2) *
            fderiv ℝ η p.2 (EuclideanSpace.single i 1)
      (f =ᵐ[μ.prod (volume.restrict Ω)] fun p => B p - ∑ i, ∑ j,
        (P i j p * H j p +
          fderiv ℝ (fun x => P i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V p)) ∧
      ∀ z : Lp (H1ComplDirichlet q) 2 μ,
        (∫ t, β t (z t) ∂μ) =
          ∫ t, (∫ x in Ω, f (t, x) * H1ComplDirichletToLp q (z t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) ∂μ := by
  let : IsLocallyFiniteMeasure μ := Measure.isLocallyFiniteMeasure_of_le hμ
  have hηc : HasCompactSupport η :=
    hΩc.of_isClosed_subset (isClosed_tsupport η) (hηs.trans subset_closure)
  let ν := μ.prod (volume.restrict Ω)
  let σ := fun (p : ℝ × EuStd) => MetricExtension.densityOnEuclid q α p.2
  let E := fun j p => ∑ i,
    (σ p * MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2) *
      fderiv ℝ η p.2 (EuclideanSpace.single i 1) * V p
  let W : Lp ℝ 2 ν := hV.toLp V
  have hW : W =ᵐ[ν] V := hV.coeFn_toLp
  let BW : Lp ℝ 2 ν := hB.toLp B
  have hBWeq : BW =ᵐ[ν] B := hB.coeFn_toLp
  obtain ⟨f, hf, hftest⟩ := exists_lp_scalar_source_of_cutoff_gradient q hG hJc hJ
    α hΩ hΩc hΩs (μ := μ) hμ hη BW W H hweak
  refine ⟨f, ?_⟩
  classical
  intro P
  have hfeq : f =ᵐ[ν] fun p => B p - ∑ i, ∑ j,
      (P i j p * H j p +
        fderiv ℝ (fun x => P i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V p) := by
    filter_upwards [hf, hW, hBWeq] with p hp hWp hBp
    simpa only [hWp, hBp] using hp
  have htest (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (univ : Set ℝ) ×ˢ Ω) :
      (∫ p, f p * φ p ∂ν) = (∫ p, B p * φ p ∂ν) +
        ∑ j, ∫ p, E j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
    rw [hftest φ hφ hφc hφs]
    apply congrArg₂ (fun a b : ℝ => a + b)
    · apply integral_congr_ae
      filter_upwards [hBWeq] with p hp
      rw [hp]
    · apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [hW] with p hp
      rw [hp]
  have hPs (t : ℝ) (i j) : tsupport (fun x => P i j (t, x)) ⊆ tsupport η :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
  have hPzero (p : ℝ × EuStd) (hp : p.2 ∉ tsupport η) (i j) : P i j p = 0 := by
    exact image_eq_zero_of_notMem_tsupport (f := fun x => P i j (p.1, x))
      (fun hx => hp (hPs p.1 i j hx))
  have hDPzero (p : ℝ × EuStd) (hp : p.2 ∉ tsupport η) (i j) :
      fderiv ℝ (fun x => P i j (p.1, x)) p.2 (EuclideanSpace.single j 1) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hx => hp (hPs p.1 i j hx))]
    rfl
  have hS : ∀ᵐ p ∂ν, p.2 ∉ tsupport η → f p - B p = 0 := by
    filter_upwards [hfeq] with p hp hout
    simp only [hp, hPzero p hout, hDPzero p hout, zero_mul, add_zero,
      Finset.sum_const_zero, sub_zero, sub_self]
  have hE : ∀ j, ∀ᵐ p ∂ν, p.2 ∉ tsupport η → E j p = 0 := by
    intro j
    exact Filter.Eventually.of_forall fun p hp => by
      change (∑ i, P i j p * V p) = 0
      simp only [hPzero p hp, zero_mul, Finset.sum_const_zero]
  refine ⟨hfeq, ?_⟩
  exact integral_chart_source_dual_eq_of_compact_flux_pairing α hΩ hΩc hΩs
    hηc.isCompact hηs f hB hS hE htest β hβ

open DifferentialGeometry.Geometry.Connection in
theorem exists_lp_scalar_source_of_cutoff_flux
    (q : SmoothRiemannianMetric I_hs M)
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict J)
    (H : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (v : Lp (H1ComplDirichlet q) 2 μ)
    (ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω)
    (hweak : ∀ j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun z => K j (t, z)) (fun z => H (t, z)) Ω)
    (Q : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ) (B : ℝ × EuStd → ℝ)
    (hQ : ∀ j, MemLp (Q j) 2 (μ.prod (volume.restrict Ω)))
    (hB : MemLp B 2 (μ.prod (volume.restrict Ω)))
    (hℓ : ∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
      (∫ t, τ t * ℓ t z ∂μ) =
        (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) -
          ∑ j, ∫ p, τ p.1 * Q j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2
            ∂μ.prod (volume.restrict Ω)) :
    let c := fun i j (p : ℝ × EuStd) => MetricExtension.densityOnEuclid q α p.2 *
      MetricExtension.invGramOnEuclid (g p.1) α i j p.2
    let P := fun i j (p : ℝ × EuStd) => c i j p * fderiv ℝ η p.2 (EuclideanSpace.single i 1)
    let E := fun j p => ∑ i, P i j p * H p
    (∀ j, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict Ω,
      Q j (t, x) = (∑ i, c i j (t, x) * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) x) - E j (t, x)) →
    ∃ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
      ∃ f : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
        (∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
          (∫ t, τ t * β t z ∂μ) =
            (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂μ.prod (volume.restrict Ω)) +
              ∑ j, ∫ p, τ p.1 * E j p * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2
                ∂μ.prod (volume.restrict Ω)) ∧
        (∀ z : Lp (H1ComplDirichlet q) 2 μ,
          (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
            ∫ t, (∑ i, ∑ j, ∫ y in Ω,
              dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
                c i j (t, y) * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y) ∂μ) ∧
        (f =ᵐ[μ.prod (volume.restrict Ω)] fun p => B p - ∑ i, ∑ j,
          (P i j p * K j p +
            fderiv ℝ (fun x => P i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * H p)) ∧
        ∀ z : Lp (H1ComplDirichlet q) 2 μ,
          (∫ t, β t (z t) ∂μ) =
            ∫ t, (∫ x in Ω, f (t, x) * H1ComplDirichletToLp q (z t)
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) ∂μ := by
  let : SeminormedAddCommGroup (H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ
      (H1ComplDirichlet q) (H1ComplDirichlet q →L[ℝ] ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (RingHom.id ℝ) inferInstance
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  let : IsLocallyFiniteMeasure μ := Measure.isLocallyFiniteMeasure_of_le hμ
  intro c P E hflux
  have hexForm := exists_local_dirichlet_bilinear_form_family q (G := G) hG
    hJc hJ α hΩ hΩc hΩs
  let form := Classical.choose hexForm
  have hform := (Classical.choose_spec hexForm).1
  change ∀ t u z, form t u z = _ at hform
  obtain ⟨Lm, hβ, hLm⟩ := exists_cutoff_forcing_dual q (G := G) hG hJc hJ
    α hΩ hΩc hΩs hμ (fun p => H p) (Lp.memLp H) hη v ℓ form hform
    Q B hQ hℓ hflux
  have hweak' (j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => K j (t, x))
      (fun x => (Lp.memLp H).toLp H (t, x)) Ω := by
    simpa only [Lp.toLp_coeFn] using hweak j
  obtain ⟨f, hf, hfsource⟩ := exists_lp_scalar_source_of_cutoff_pairing q (G := G) hG
    hJc hJ α hΩ hΩc hΩs hμ hη hηs hB (Lp.memLp H) K hweak' (ℓ + Lm) hβ
  refine ⟨ℓ + Lm, f, hβ, ?_, hf, hfsource⟩
  intro z
  have he := Lp.integral_add_apply ℓ Lm z
  rw [hLm] at he
  simp only [hform] at he
  change _ = _ + _ at he
  exact eq_sub_of_add_eq he.symm

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/CutoffScalarSource.lean ======
