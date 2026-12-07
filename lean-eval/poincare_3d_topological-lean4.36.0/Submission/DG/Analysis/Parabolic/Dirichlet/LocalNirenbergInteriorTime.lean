-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergEstimate.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/FixedDensityCoefficientBounds.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergEstimate.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/TimeOperatorH1.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/SteklovEnergy.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/ForcedTimeH1Energy.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergTimeEnergy.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergInteriorTime.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.LpNorm
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletNirenbergSourceIntegral
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletNirenbergOperator
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotientBounds
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletLocalNirenbergCoercivity
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication
import Submission.DG.Analysis.Parabolic.TimeSobolev.Operator.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.Steklov
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartSourceDual
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletLocalForm
import Submission.DG.Analysis.Parabolic.Energy.TimeCutoff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergEstimate.lean ======
section


noncomputable section

open Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Euclidean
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


open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

theorem exists_integral_cutoff_sq_diffQuot_chartInverse_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω' Ω'' : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ' : IsOpen Ω') (hΩ'' : IsOpen Ω'')
    (hΩ'c : IsCompact (closure Ω')) (hΩ'Ω : closure Ω' ⊆ Ω)
    (hΩ''c : IsCompact (closure Ω''))
    {η : EuStd → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω'') {r : ℝ} (hr : 0 < r)
    (hroom : Metric.cthickening r (closure Ω'') ⊆ Ω') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
      (_ : |h| ≤ r) (u : H1ComplDirichlet q),
      let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
      (∫ z, η z ^ 2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun z => H1ComplDirichletToLp q u (x z)) z) ^ 2) ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨A, hηbound⟩ := hηc.exists_bound_of_continuous hη
  have hA : 0 ≤ A := (norm_nonneg (η 0)).trans (hηbound 0)
  let D := fun k => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k
  let K : ℝ := ∑ k, ‖D k‖
  refine ⟨A ^ 2 * K ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  intro k h hh u
  let U := fun z => H1ComplDirichletToLp q u
    ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  have hu : MemLp U 2 (volume.restrict Ω) :=
    (memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u).memLp
  have hd := hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u
  have hb := integral_cutoff_sq_diffQuot_le_eLpNorm_weakPartial_sq hΩ hΩ' hΩ''
    hΩ'c hΩ'Ω hΩ''c hu (Lp.memLp (D k u)) hη hηc hηs hA
    (fun x => by simpa only [Real.norm_eq_abs] using hηbound x) k hd hr hroom hh
  have hnorm : (eLpNorm (D k u) 2 (volume.restrict Ω')).toReal ≤ K * ‖u‖ := by
    calc
      _ ≤ (eLpNorm (D k u) 2 (volume.restrict Ω)).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _
          (Measure.restrict_mono (subset_closure.trans hΩ'Ω) le_rfl))
      _ = ‖D k u‖ := (Lp.norm_def _).symm
      _ ≤ ‖D k‖ * ‖u‖ := (D k).le_opNorm u
      _ ≤ K * ‖u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact Finset.single_le_sum (fun i _ => norm_nonneg (D i)) (Finset.mem_univ k)
  change (∫ z, η z ^ 2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h U z) ^ 2) ≤ _
  calc
    _ ≤ A ^ 2 * (eLpNorm (D k u) 2 (volume.restrict Ω')).toReal ^ 2 := hb
    _ ≤ A ^ 2 * (K * ‖u‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2) (sq_nonneg _)
    _ = _ := by ring

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet


namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem eLpNorm_restrict_apply_le
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K : Set E} (D : V →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) (hKΩ : K ⊆ Ω) (u : V) :
    (eLpNorm (D u) 2 (volume.restrict K)).toReal ≤ ‖D‖ * ‖u‖ := by
  calc
    _ ≤ (eLpNorm (D u) 2 (volume.restrict Ω)).toReal :=
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ le_rfl))
    _ = ‖D u‖ := (Lp.norm_def _).symm
    _ ≤ ‖D‖ * ‖u‖ := D.le_opNorm u

private theorem integral_sq_restrict_apply_le
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K : Set E} (D : V →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) (hKΩ : K ⊆ Ω) (u : V) :
    (∫ z in K, (D u z)^2) ≤ ‖D‖^2 * ‖u‖^2 := by
  rw [Analysis.Integration.integral_sq_eq_l2
    ((Lp.memLp (D u)).mono_measure (Measure.restrict_mono hKΩ le_rfl))]
  calc
    _ ≤ (‖D‖ * ‖u‖)^2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (eLpNorm_restrict_apply_le D hKΩ u) 2
    _ = _ := mul_pow _ _ _

end DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev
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

theorem exists_integral_sq_weakPartial_diffQuot_chartInverse_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω K : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hK : IsCompact K) (hKs : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.cthickening δ K ⊆ Ω ∧
      ∀ (k : Fin (Module.finrank ℝ EuN)) (s : ℝ), |s| ≤ δ →
        ∀ u : H1ComplDirichlet q,
        let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
        let U := fun z => H1ComplDirichletToLp q u
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
        (∑ i, ∫ z in K, (D i u z)^2) + ∫ z in K, (diffQuot k s U z)^2 ≤ C * ‖u‖^2 := by
  obtain ⟨Ω', hΩ', hKΩ', hΩ'Ω, hΩ'c⟩ :=
    exists_open_between_and_isCompact_closure hK hΩ hKs
  obtain ⟨Ω'', hΩ'', hKΩ'', hΩ''Ω', hΩ''c⟩ :=
    exists_open_between_and_isCompact_closure hK hΩ' hKΩ'
  obtain ⟨δ, hδ, hδroom⟩ := hΩ''c.exists_cthickening_subset_open hΩ' hΩ''Ω'
  have hδΩ : cthickening δ K ⊆ Ω :=
    (cthickening_subset_of_subset δ (hKΩ''.trans subset_closure)).trans
      (hδroom.trans (subset_closure.trans hΩ'Ω))
  let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
  let C : ℝ := ∑ i, ‖D i‖^2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨δ, hδ, 2*C, by positivity, hδΩ, ?_⟩
  intro k s hs u
  let U := fun z => H1ComplDirichletToLp q u
    ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  have hU : MemLp U 2 (volume.restrict Ω) :=
    (memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u).memLp
  have hnorm (i) : (eLpNorm (D i u) 2 (volume.restrict Ω')).toReal ≤ ‖D i‖ * ‖u‖ :=
    eLpNorm_restrict_apply_le (D i) (subset_closure.trans hΩ'Ω) u
  have hgrad (i) : (∫ z in K, (D i u z)^2) ≤ ‖D i‖^2 * ‖u‖^2 :=
    integral_sq_restrict_apply_le (D i) hKs u
  have hdiff : (∫ z in K, (diffQuot k s U z)^2) ≤ C * ‖u‖^2 := by
    have hmem := memLp_diffQuot_restrict hΩ.measurableSet hK.measurableSet hU k s
      ((cthickening_mono hs K).trans hδΩ)
    rw [Analysis.Integration.integral_sq_eq_l2 hmem]
    have hd := eLpNorm_diffQuot_le_eLpNorm_weakPartial_local hΩ hΩ' hΩ'' hΩ'c hΩ'Ω hΩ''c
      hU (Lp.memLp (D k u)) k (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u)
      hδ hδroom hs
    have hb : (eLpNorm (diffQuot k s U) 2 (volume.restrict K)).toReal ≤ ‖D k‖ * ‖u‖ := by
      calc
        _ ≤ (eLpNorm (D k u) 2 (volume.restrict Ω')).toReal :=
          ENNReal.toReal_mono ((Lp.memLp (D k u)).mono_measure
            (Measure.restrict_mono (subset_closure.trans hΩ'Ω) le_rfl)).eLpNorm_ne_top
            ((eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ'' le_rfl)).trans hd)
        _ ≤ _ := hnorm k
    calc
      _ ≤ (‖D k‖ * ‖u‖)^2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2
      _ = ‖D k‖^2 * ‖u‖^2 := mul_pow _ _ _
      _ ≤ C * ‖u‖^2 := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => sq_nonneg ‖D i‖) (Finset.mem_univ k)) (sq_nonneg _)
  change (∑ i, ∫ z in K, (D i u z)^2) + ∫ z in K, (diffQuot k s U z)^2 ≤ _
  calc
    _ ≤ (∑ i, ‖D i‖^2 * ‖u‖^2) + C * ‖u‖^2 :=
      add_le_add (Finset.sum_le_sum fun i _ => hgrad i) hdiff
    _ = _ := by rw [← Finset.sum_mul]; ring

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergEstimate.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/FixedDensityCoefficientBounds.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

open Manifold Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_uniform_fixed_density_nirenberg_coefficients_bound
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular)
    (q : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {Ω K : Set EuclN} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (hK : IsCompact K) (hKs : K ⊆ Ω) :
    let A := fun t i j z => invGramOnEuclid (I := I) (G.metric t) α i j z
    let P := fun z => φ ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
    let R := fun t i j z => (densityOnEuclid q α z * A t i j z) *
      fderiv ℝ P z (EuclideanSpace.single j 1)
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, 0 ≤ L ∧ Metric.cthickening δ K ⊆ Ω ∧
      ∀ t ∈ J, ∀ (k : Fin (Module.finrank ℝ E)) (s : ℝ), |s| ≤ δ → ∀ z ∈ K,
        ∀ i j,
          (|translate k s (A t i j) z| ≤ L ∧ |diffQuot k s (A t i j) z| ≤ L) ∧
          (|translate k s (R t i j) z| ≤ L ∧ |diffQuot k s (R t i j) z| ≤ L) := by
  intro A P R
  have htarget : Ω ⊆ chartTargetEuclid (I := I) α :=
    hΩs.trans (image_mono interior_subset)
  have hσ : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => densityOnEuclid q α p.2)
      (D.regular ×ˢ Ω) :=
    (densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun p hp => htarget hp.2)
  have hA (i j) : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => A p.1 i j p.2)
      (D.regular ×ˢ Ω) :=
    invGramOnEuclid_family_contDiffOn hG Subset.rfl α hΩs i j
  have hP : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => P p.2) (D.regular ×ˢ Ω) :=
    ((φ.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := I) α)).contDiffOn).comp
      contDiff_snd.contDiffOn (fun p hp => htarget hp.2)
  have hPd : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclN => fderiv ℝ P p.2) (D.regular ×ˢ Ω) :=
    DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun _ : ℝ => P) D.regular_isOpen.uniqueDiffOn hΩ hP
  have hR (i j) : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => R p.1 i j p.2)
      (D.regular ×ˢ Ω) :=
    (hσ.mul (hA i j)).mul (hPd.clm_apply contDiffOn_const)
  let Ix := Fin (Module.finrank ℝ E)
  let c : ((Ix × Ix) ⊕ (Ix × Ix)) → ℝ → EuclN → ℝ :=
    Sum.elim (fun p t => A t p.1 p.2) (fun p t => R t p.1 p.2)
  have hc (i) : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => c i p.1 p.2)
      (D.regular ×ˢ Ω) := by
    cases i with
    | inl ij => exact hA ij.1 ij.2
    | inr ij => exact hR ij.1 ij.2
  have hDc (i) : ContinuousOn (fun p : ℝ × EuclN => fderiv ℝ (c i p.1) p.2)
      (J ×ˢ Ω) :=
    ((DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := c i) D.regular_isOpen.uniqueDiffOn hΩ (hc i)).continuousOn).mono
      (prod_mono hJ Subset.rfl)
  have hdiff : ∀ i t, t ∈ J → DifferentiableOn ℝ (c i t) Ω := by
    intro i t ht
    exact ((hc i).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨hJ ht, hz⟩)).differentiableOn (by simp)
  obtain ⟨δ, hδ, L, hL, hδΩ, hbound⟩ :=
    exists_uniform_translate_diffQuot_bound_on_compact_family hJc hΩ hK hKs hdiff
      (fun i => (hc i).continuousOn.mono (prod_mono hJ Subset.rfl)) hDc
  refine ⟨δ, hδ, L, hL, hδΩ, ?_⟩
  intro t ht k s hs z hz i j
  exact ⟨hbound (Sum.inl (i, j)) t ht k s hs z hz,
    hbound (Sum.inr (i, j)) t ht k s hs z hz⟩

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/FixedDensityCoefficientBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergEstimate.lean ======
section


noncomputable section

open Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_dirichlet_nirenberg_lower_bound
    {T : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) T}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) T G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ T.regular)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, densityOnEuclid q α z *
      φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ J, ∀ y ∈ Ω, ∀ ξ : Fin (Module.finrank ℝ EuN) → ℝ,
      lam * ∑ i, (ξ i)^2 ≤ ∑ i, ∑ j,
        invGramOnEuclid (G.metric t) α i j y * ξ i * ξ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ hroom : Metric.cthickening δ (tsupport η) ⊆ Ω,
      ∀ t ∈ J, ∀ (k : Fin (Module.finrank ℝ EuN)) (s : ℝ) (hs : |s| ≤ δ)
        (u : H1ComplDirichlet q),
      let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
      lam / 2 * (∑ i, ∫ z, (η z * Sobolev.diffQuot k s (D i u) z)^2) ≤
        -(∑ i, ∑ j, ∫ z in Ω, D i u z *
          (densityOnEuclid q α z * invGramOnEuclid (G.metric t) α i j z) *
            D j (smoothMulH1ComplDirichlet q φ
              (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k s
                ((Metric.cthickening_mono hs _).trans hroom) u)) z) + C * ‖u‖^2 := by
  let hcoeffs := exists_uniform_fixed_density_nirenberg_coefficients_bound hG hJc hJ q α φ
    hΩ (subset_closure.trans hΩs) hηc hηs
  let δ₁ := hcoeffs.choose
  have hδ₁ := hcoeffs.choose_spec.1
  let L₁ := hcoeffs.choose_spec.2.choose
  have hL₁ := hcoeffs.choose_spec.2.choose_spec.1
  have hroom₁ := hcoeffs.choose_spec.2.choose_spec.2.1
  have hcoeff := hcoeffs.choose_spec.2.choose_spec.2.2
  let herrors := exists_integral_sq_weakPartial_diffQuot_chartInverse_le q α hΩ hΩc hΩs hηc hηs
  let δ₂ := herrors.choose
  have hδ₂ := herrors.choose_spec.1
  let C₀ := herrors.choose_spec.2.choose
  have hC₀ := herrors.choose_spec.2.choose_spec.1
  have herror := herrors.choose_spec.2.choose_spec.2.2
  obtain ⟨L₂, hL₂⟩ := hηc.exists_bound_of_continuousOn
    (hη.continuous_fderiv (by simp)).continuousOn
  let L := max L₁ L₂
  let d : ℝ := Module.finrank ℝ EuN
  let ε := lam / (2 * (3 * d + 1))
  let Cgrad := d * ((4 * ε)⁻¹ * L^2 + L^4) + d * (L^2 / 2) + L^2 / 2
  let Cweak := d^2 * (ε⁻¹ * L^4 + 1) + d^2 * ((4 * ε)⁻¹ * L^2 + 1/2) +
    d * ((4 * ε)⁻¹ * L^2 + 1/2)
  let Cbar := max 0 (max Cgrad Cweak)
  have hCbar : 0 ≤ Cbar := le_max_left _ _
  have hroom : cthickening (min δ₁ δ₂) (tsupport η) ⊆ Ω :=
    (cthickening_mono (min_le_left _ _) _).trans hroom₁
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Cbar * C₀,
    mul_nonneg hCbar hC₀, hroom, ?_⟩
  intro t ht k s hs u D
  have hs₁ : |s| ≤ δ₁ := hs.trans (min_le_left _ _)
  have hs₂ : |s| ≤ δ₂ := hs.trans (min_le_right _ _)
  have hηd (j) (z) (hz : z ∈ tsupport η) :
      |fderiv ℝ η z (EuclideanSpace.single j 1)| ≤ L := by
    calc
      _ = ‖fderiv ℝ η z (EuclideanSpace.single j 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ η z‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        (fderiv ℝ η z).le_opNorm _
      _ = ‖fderiv ℝ η z‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ L₂ := hL₂ z hz
      _ ≤ L := le_max_right _ _
  have hb := local_dirichlet_nirenberg_lower_bound q α hΩ hΩc hΩs φ hφ
    (fun i j => invGramOnEuclid (G.metric t) α i j)
    (fun i j => (invGramOnEuclid_contDiffOn (G.metric t) α i j).continuousOn.mono
      (hΩs.trans (image_mono interior_subset))) hη hηc k s
    ((cthickening_mono hs _).trans hroom) u hηb hlam
    (hL₁.trans (le_max_left L₁ L₂)) (hcoer t ht)
    (fun i j z hz => ⟨((hcoeff t ht k s hs₁ z hz i j).1.1).trans (le_max_left _ _),
      ((hcoeff t ht k s hs₁ z hz i j).1.2).trans (le_max_left _ _)⟩)
    (fun i j z hz => ⟨((hcoeff t ht k s hs₁ z hz i j).2.1).trans (le_max_left _ _),
      ((hcoeff t ht k s hs₁ z hz i j).2.2).trans (le_max_left _ _)⟩) hηd
  apply hb.2.trans
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (herror k s hs₂ u) hCbar).trans_eq
    (mul_assoc _ _ _).symm

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergEstimate.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/TimeOperatorH1.lean ======
section


noncomputable section

open MeasureTheory Filter Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {T : ℝ}

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem timeH1_toFunL2_eq_timeOp
    (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (w : timeH1 Y T)
    (hw : ∀ t ∈ Icc (0 : ℝ) T, w.toFun t = A t (u.toFun t)) :
    w.toFunL2 = timeOp A hA C hC u.toFunL2 := by
  apply Lp.ext
  filter_upwards [coeFn_ofContinuousOn w.continuousOn_toFun,
    timeOp_apply_ae A hA C hC u.toFunL2,
    coeFn_ofContinuousOn u.continuousOn_toFun,
    ae_restrict_mem measurableSet_Icc] with t hwt hAt hut ht
  change w.toFunL2 t = w.toFun t at hwt
  change u.toFunL2 t = u.toFun t at hut
  rw [hwt, hAt, hut]
  exact hw t ht

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem timeH1_deriv_eq_timeOp_add
    (A A' : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (hA' : AEStronglyMeasurable A' (timeMeasure T))
    (C C' : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hC' : ∀ᵐ t ∂timeMeasure T, ‖A' t‖ ≤ (C' : ℝ))
    (u : timeH1 X T) (w : timeH1 Y T)
    (hwd : w.deriv =ᵐ[timeMeasure T]
      (fun t => A' t (u.toFun t) + A t (u.deriv t))) :
    w.deriv = timeOp A' hA' C' hC' u.toFunL2 +
      timeOp A hA C hC u.deriv := by
  apply Lp.ext
  filter_upwards [hwd,
    Lp.coeFn_add (timeOp A' hA' C' hC' u.toFunL2)
      (timeOp A hA C hC u.deriv),
    timeOp_apply_ae A' hA' C' hC' u.toFunL2,
    timeOp_apply_ae A hA C hC u.deriv,
    coeFn_ofContinuousOn u.continuousOn_toFun] with t hwt hsum hAt hAu hut
  change u.toFunL2 t = u.toFun t at hut
  rw [hwt, hsum, Pi.add_apply, hAt, hAu, hut]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem time_coefficients_bounded
    {A : ℝ → X →L[ℝ] Y} (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T)) :
    AEStronglyMeasurable A (timeMeasure T) ∧
      ∃ C : NNReal, ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ) := by
  have hcont := hA.continuousOn
  have hmeas : AEStronglyMeasurable A (timeMeasure T) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B : ℝ := max K 0
  refine ⟨hmeas, Real.toNNReal B, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hK t ht).trans (le_max_left _ _)

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem time_deriv_coefficients_bounded
    {A : ℝ → X →L[ℝ] Y} (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T)) :
    AEStronglyMeasurable (_root_.deriv A) (timeMeasure T) ∧
      ∃ C : NNReal, ∀ᵐ t ∂timeMeasure T, ‖_root_.deriv A t‖ ≤ (C : ℝ) := by
  by_cases hT : 0 < T
  · let v : ℝ → X →L[ℝ] Y := derivWithin A (Icc (0 : ℝ) T)
    have hv : ContinuousOn v (Icc (0 : ℝ) T) :=
      hA.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hvd : v =ᵐ[timeMeasure T] _root_.deriv A := by
      unfold timeMeasure
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    refine ⟨(hv.aestronglyMeasurable measurableSet_Icc).congr hvd, ?_⟩
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    refine ⟨Real.toNNReal (max K 0), ?_⟩
    filter_upwards [hvd, ae_restrict_mem measurableSet_Icc] with t ht htmem
    rw [← ht, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hK t htmem).trans (le_max_left _ _)
  · rw [timeMeasure_eq_zero_of_nonpos (le_of_not_gt hT)]
    exact ⟨aestronglyMeasurable_zero_measure _, 0, by simp⟩

private def timeOpH1Aux
    (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (hA' : AEStronglyMeasurable (_root_.deriv A) (timeMeasure T))
    (C C' : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hC' : ∀ᵐ t ∂timeMeasure T, ‖_root_.deriv A t‖ ≤ (C' : ℝ)) :
    timeH1 X T →L[ℝ] timeH1 Y T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y (timeL2 Y T)).symm.toContinuousLinearMap.comp
    (((A 0).comp (timeH1.trace0 X T)).prod
      ((timeOp (_root_.deriv A) hA' C' hC').comp (timeH1.toTimeL2 X T) +
        (timeOp A hA C hC).comp (timeH1.timeDeriv X T)))

private theorem timeOpH1Aux_spec
    (hT : 0 ≤ T) {A : ℝ → X →L[ℝ] Y}
    (hAcont : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T))
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (hA' : AEStronglyMeasurable (_root_.deriv A) (timeMeasure T))
    (C C' : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hC' : ∀ᵐ t ∂timeMeasure T, ‖_root_.deriv A t‖ ≤ (C' : ℝ))
    (u : timeH1 X T) :
    (timeOpH1Aux A hA hA' C C' hC hC' u).initial = A 0 u.initial ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (timeOpH1Aux A hA hA' C C' hC hC' u).toFun t = A t (u.toFun t)) ∧
      (timeOpH1Aux A hA hA' C C' hC hC' u).deriv =ᵐ[timeMeasure T]
        (fun t => _root_.deriv A t (u.toFun t) + A t (u.deriv t)) := by
  obtain ⟨w, hwi, hw, hwd⟩ := exists_timeH1_clm_apply_of_contDiffOn hT hAcont u
  have hdeq := timeH1_deriv_eq_timeOp_add A (_root_.deriv A) hA hA' C C' hC hC' u w hwd
  have heq : timeOpH1Aux A hA hA' C C' hC hC' u = w := by
    apply timeH1.ext
    · exact hwi.symm
    · exact hdeq.symm
  rw [heq]
  exact ⟨hwi, hw, hwd⟩


def timeOpH1 (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T)) : timeH1 X T →L[ℝ] timeH1 Y T :=
  timeOpH1Aux A (time_coefficients_bounded hA).1 (time_deriv_coefficients_bounded hA).1
    (time_coefficients_bounded hA).2.choose (time_deriv_coefficients_bounded hA).2.choose
    (time_coefficients_bounded hA).2.choose_spec
    (time_deriv_coefficients_bounded hA).2.choose_spec

omit [CompleteSpace Y] in
@[simp] theorem timeOpH1_initial (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T)) (u : timeH1 X T) :
    (timeOpH1 A hA u).initial = A 0 u.initial := rfl

theorem timeOpH1_toFun (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T)) (u : timeH1 X T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (timeOpH1 A hA u).toFun t = A t (u.toFun t) := by
  exact (timeOpH1Aux_spec (ht.1.trans ht.2) hA
    (time_coefficients_bounded hA).1 (time_deriv_coefficients_bounded hA).1
    (time_coefficients_bounded hA).2.choose (time_deriv_coefficients_bounded hA).2.choose
    (time_coefficients_bounded hA).2.choose_spec
    (time_deriv_coefficients_bounded hA).2.choose_spec u).2.1 t ht

omit [CompleteSpace Y] in
theorem timeOpH1_deriv_ae (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T)) (u : timeH1 X T) :
    (timeOpH1 A hA u).deriv =ᵐ[timeMeasure T]
      (fun t => _root_.deriv A t (u.toFun t) + A t (u.deriv t)) := by
  let hAm := (time_coefficients_bounded hA).1
  let hA'm := (time_deriv_coefficients_bounded hA).1
  let C := (time_coefficients_bounded hA).2.choose
  let C' := (time_deriv_coefficients_bounded hA).2.choose
  let hC := (time_coefficients_bounded hA).2.choose_spec
  let hC' := (time_deriv_coefficients_bounded hA).2.choose_spec
  change (timeOp (_root_.deriv A) hA'm C' hC' u.toFunL2 +
    timeOp A hAm C hC u.deriv : timeL2 Y T) =ᵐ[timeMeasure T] _
  filter_upwards [Lp.coeFn_add (timeOp (_root_.deriv A) hA'm C' hC' u.toFunL2)
      (timeOp A hAm C hC u.deriv),
    timeOp_apply_ae (_root_.deriv A) hA'm C' hC' u.toFunL2,
    timeOp_apply_ae A hAm C hC u.deriv,
    coeFn_ofContinuousOn u.continuousOn_toFun] with t hsum hA't hAt hut
  change u.toFunL2 t = u.toFun t at hut
  rw [hsum, Pi.add_apply, hA't, hAt, hut]

theorem toTimeL2_comp_timeOpH1 (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T))
    (hAm : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ)) :
    (timeH1.toTimeL2 Y T).comp (timeOpH1 A hA) =
      (timeOp A hAm C hC).comp (timeH1.toTimeL2 X T) := by
  apply ContinuousLinearMap.ext
  intro u
  exact timeH1_toFunL2_eq_timeOp A hAm C hC u (timeOpH1 A hA u)
    (fun _ ht => timeOpH1_toFun A hA u ht)

omit [CompleteSpace Y] in
theorem timeDeriv_comp_timeOpH1 (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T))
    (hAm : AEStronglyMeasurable A (timeMeasure T))
    (hA'm : AEStronglyMeasurable (_root_.deriv A) (timeMeasure T))
    (C C' : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hC' : ∀ᵐ t ∂timeMeasure T, ‖_root_.deriv A t‖ ≤ (C' : ℝ)) :
    (timeH1.timeDeriv Y T).comp (timeOpH1 A hA) =
      (timeOp (_root_.deriv A) hA'm C' hC').comp (timeH1.toTimeL2 X T) +
        (timeOp A hAm C hC).comp (timeH1.timeDeriv X T) := by
  apply ContinuousLinearMap.ext
  intro u
  exact timeH1_deriv_eq_timeOp_add A (_root_.deriv A) hAm hA'm C C' hC hC'
    u (timeOpH1 A hA u) (timeOpH1_deriv_ae A hA u)

omit [CompleteSpace Y] in
theorem timeOpH1_norm_le (A : ℝ → X →L[ℝ] Y)
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T))
    (C C' : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hC' : ∀ᵐ t ∂timeMeasure T, ‖_root_.deriv A t‖ ≤ (C' : ℝ)) :
    ‖timeOpH1 A hA‖ ≤ ‖A 0‖ + (C' : ℝ) * Real.sqrt T * (1 + Real.sqrt T) + C := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro u
  let w := timeOpH1 A hA u
  have hwi : ‖w.initial‖ ≤ ‖A 0‖ * ‖u‖ := by
    rw [show w.initial = A 0 u.initial from timeOpH1_initial A hA u]
    exact ((A 0).le_opNorm u.initial).trans
      (mul_le_mul_of_nonneg_left u.norm_initial_le (norm_nonneg _))
  have hAm := (time_coefficients_bounded hA).1
  have hA'm := (time_deriv_coefficients_bounded hA).1
  have hwd : w.deriv = timeOp (_root_.deriv A) hA'm C' hC' u.toFunL2 +
      timeOp A hAm C hC u.deriv :=
    timeH1_deriv_eq_timeOp_add A (_root_.deriv A) hAm hA'm C C' hC hC'
      u w (timeOpH1_deriv_ae A hA u)
  have hnorm (B : ℝ → X →L[ℝ] Y) (hBm : AEStronglyMeasurable B (timeMeasure T))
      (D : NNReal) (hD : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (D : ℝ)) (v : timeL2 X T) :
      ‖timeOp B hBm D hD v‖ ≤ (D : ℝ) * ‖v‖ :=
    ((timeOp B hBm D hD).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (timeOp_norm_le B hBm D hD) (norm_nonneg _))
  have hwdnorm : ‖w.deriv‖ ≤
      ((C' : ℝ) * Real.sqrt T * (1 + Real.sqrt T) + C) * ‖u‖ := by
    rw [hwd]
    calc
      ‖timeOp (_root_.deriv A) hA'm C' hC' u.toFunL2 + timeOp A hAm C hC u.deriv‖ ≤
          (C' : ℝ) * ‖u.toFunL2‖ + (C : ℝ) * ‖u.deriv‖ :=
        (norm_add_le _ _).trans (add_le_add (hnorm _ _ _ _ _) (hnorm _ _ _ _ _))
      _ ≤ (C' : ℝ) * (Real.sqrt T * ((1 + Real.sqrt T) * ‖u‖)) + C * ‖u‖ :=
        add_le_add (mul_le_mul_of_nonneg_left u.norm_toFunL2_le C'.coe_nonneg)
          (mul_le_mul_of_nonneg_left u.norm_deriv_le C.coe_nonneg)
      _ = _ := by ring
  have hnormsum : ‖w‖ ≤ ‖w.initial‖ + ‖w.deriv‖ := by
    have hsq := w.norm_sq_eq
    nlinarith [norm_nonneg w, norm_nonneg w.initial, norm_nonneg w.deriv,
      mul_nonneg (norm_nonneg w.initial) (norm_nonneg w.deriv)]
  exact hnormsum.trans ((add_le_add hwi hwdnorm).trans_eq (by ring))

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/TimeOperatorH1.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/SteklovEnergy.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem timeL2.tendsto_integral_bilinear_steklovAverage
    {T : ℝ} (A : ℝ → X →L[ℝ] Y →L[ℝ] Z)
    (hA : ∀ x y, AEStronglyMeasurable (fun t => A t x y) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ C)
    (u : timeL2 X T) (v : timeL2 Y T) :
    Tendsto (fun h => ∫ t, A t (u t)
        (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage h
          ((Icc (0 : ℝ) T).indicator v) t) ∂timeMeasure T)
      (𝓝[≠] 0) (𝓝 (∫ t, A t (u t) (v t) ∂timeMeasure T)) := by
  have h := ((MeasureTheory.continuous_integral_bilinear_lp_right A hA hC u).tendsto v).comp
    (v.tendsto_steklovAverage)
  apply h.congr'
  filter_upwards [] with h
  apply integral_congr_ae
  filter_upwards [timeL2.coeFn_steklovAverage h v] with t ht
  rw [ht]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem integral_timeL2_indicator_bilinear_diag
    {T : ℝ} (B : X →L[ℝ] X →L[ℝ] ℝ) (u : timeL2 X T) :
    (∫ t, B (u t) (u t) ∂timeMeasure T) =
      ∫ t, B ((Icc (0 : ℝ) T).indicator u t)
        ((Icc (0 : ℝ) T).indicator u t) := by
  unfold timeMeasure
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, map_zero]

omit [CompleteSpace X] in
private theorem integral_timeL2_indicator_weight_diffQuot
    {T : ℝ} (B : X →L[ℝ] X →L[ℝ] ℝ) (ζ : ℝ → ℝ) (u : timeL2 X T) (s : ℝ) :
    (∫ t, ζ t * B (u t) (s⁻¹ • ((Icc (0 : ℝ) T).indicator u (t + s) -
      (Icc (0 : ℝ) T).indicator u t)) ∂timeMeasure T) =
      ∫ t, ζ t * B ((Icc (0 : ℝ) T).indicator u t)
        (s⁻¹ • ((Icc (0 : ℝ) T).indicator u (t + s) -
          (Icc (0 : ℝ) T).indicator u t)) := by
  unfold timeMeasure
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, map_zero, zero_apply, mul_zero]

theorem timeL2.integral_bilinear_le_of_cutoff_steklov_identity
    {T : ℝ} (A D : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ x y, AEStronglyMeasurable (fun t => A t x y) (timeMeasure T))
    (hD : ∀ x y, AEStronglyMeasurable (fun t => D t x y) (timeMeasure T))
    {CA CD : ℝ} (hCA : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ CA)
    (hCD : ∀ᵐ t ∂timeMeasure T, ‖D t‖ ≤ CD)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : timeL2 X T)
    {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ)
    (htest : ∀ s : ℝ, 0 < s →
      (∫ t, A t (u t) (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
          ((Icc (0 : ℝ) T).indicator u) t)
        ∂timeMeasure T) =
        (∫ t, D t (u t) (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
          ((Icc (0 : ℝ) T).indicator u) t)
          ∂timeMeasure T) +
          ∫ t, ζ t * B (u t)
            (s⁻¹ • ((Icc (0 : ℝ) T).indicator u (t + s) -
              (Icc (0 : ℝ) T).indicator u t)) ∂timeMeasure T) :
    (∫ t, A t (u t) (u t) ∂timeMeasure T) ≤
      (∫ t, D t (u t) (u t) ∂timeMeasure T) + ((K : ℝ) / 2) *
        ∫ t, B (u t) (u t) ∂timeMeasure T := by
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have hleft := (timeL2.tendsto_integral_bilinear_steklovAverage A hA hCA u u).mono_left hfilter
  have hright := ((timeL2.tendsto_integral_bilinear_steklovAverage D hD hCD u u).mono_left hfilter).add_const
    (((K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [htest s hs]
  have hU : MemLp ((Icc (0 : ℝ) T).indicator u) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u)
  have hζ' : MemLp ζ ∞ volume := hζ
  have henergy := integral_mul_bilinear_diffQuot_le B hB hBpos hU hζ' hζpos hζlip
    hs
  rw [← integral_timeL2_indicator_bilinear_diag B u,
    ← integral_timeL2_indicator_weight_diffQuot B ζ u s] at henergy
  exact add_le_add_right henergy _

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem timeL2.integral_mul_bilinear_le_of_forced_cutoff_steklov_identity
    {T : ℝ} (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : timeL2 X T) (ℓ : timeL2 (X →L[ℝ] ℝ) T)
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ)
    (htest : ∀ s : ℝ, 0 < s →
      (∫ t, ζ t * F t (u t)
          (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
            ((Icc (0 : ℝ) T).indicator u) t) ∂timeMeasure T) =
        (∫ t, _root_.deriv ζ t * B (u t)
          (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
            ((Icc (0 : ℝ) T).indicator u) t) ∂timeMeasure T) +
          (∫ t, ζ t * B (u t)
            (s⁻¹ • ((Icc (0 : ℝ) T).indicator u (t + s) -
              (Icc (0 : ℝ) T).indicator u t)) ∂timeMeasure T) +
          ∫ t, ζ t * ℓ t
            (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
              ((Icc (0 : ℝ) T).indicator u) t) ∂timeMeasure T) :
    (∫ t, ζ t * F t (u t) (u t) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T +
        ∫ t, ζ t * ℓ t (u t) ∂timeMeasure T := by
  let A : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun t => ζ t • F t
  let D : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun t => _root_.deriv ζ t • B
  let P : ℝ → (X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ := fun t =>
    ζ t • ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)
  have hA : ∀ x y, AEStronglyMeasurable (fun t => A t x y) (timeMeasure T) := by
    intro x y
    exact (hζsmooth.continuous.aestronglyMeasurable.mul (hF x y)).congr
      (Eventually.of_forall fun t => by simp only [A, smul_apply, smul_eq_mul, Pi.mul_apply])
  have hD : ∀ x y, AEStronglyMeasurable (fun t => D t x y) (timeMeasure T) := by
    intro x y
    simpa only [D, smul_apply, smul_eq_mul] using
      (hζsmooth.continuous_deriv_one.aestronglyMeasurable (μ := timeMeasure T)).mul_const (B x y)
  have hP : ∀ x y, AEStronglyMeasurable (fun t => P t x y) (timeMeasure T) := by
    intro x y
    simpa only [P, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply] using
      (hζsmooth.continuous.aestronglyMeasurable (μ := timeMeasure T)).mul_const (x y)
  obtain ⟨L, hL⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (show eLpNormEssSup ζ volume < ∞ by
      simpa only [eLpNorm_exponent_top hζ.aestronglyMeasurable] using hζ.eLpNorm_lt_top)
  have hAbound : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (L : ℝ) * max CF 0 := by
    filter_upwards [hCF, ae_restrict_of_ae hL] with t hFt hLt
    dsimp only [A]
    rw [norm_smul]
    have hLt' : ‖ζ t‖ ≤ (L : ℝ) := by exact_mod_cast hLt
    exact mul_le_mul hLt' (hFt.trans (le_max_left _ _)) (norm_nonneg _) L.coe_nonneg
  have hDbound : ∀ᵐ t ∂timeMeasure T, ‖D t‖ ≤ (K : ℝ) * ‖B‖ := by
    filter_upwards [] with t
    dsimp only [D]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hζlip) (norm_nonneg B)
  have hPbound : ∀ᵐ t ∂timeMeasure T,
      ‖P t‖ ≤ (L : ℝ) * ‖ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)‖ := by
    filter_upwards [ae_restrict_of_ae hL] with t hLt
    dsimp only [P]
    rw [norm_smul]
    have hLt' : ‖ζ t‖ ≤ (L : ℝ) := by exact_mod_cast hLt
    exact mul_le_mul_of_nonneg_right hLt' (norm_nonneg _)
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have hleft := (timeL2.tendsto_integral_bilinear_steklovAverage A hA hAbound u u).mono_left hfilter
  have hright := (((timeL2.tendsto_integral_bilinear_steklovAverage D hD hDbound u u).mono_left hfilter).add_const
    (((K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T)).add
      ((timeL2.tendsto_integral_bilinear_steklovAverage P hP hPbound ℓ u).mono_left hfilter)
  have hmain : (∫ t, A t (u t) (u t) ∂timeMeasure T) ≤
      (∫ t, D t (u t) (u t) ∂timeMeasure T) +
        ((K : ℝ) / 2) * (∫ t, B (u t) (u t) ∂timeMeasure T) +
        ∫ t, P t (ℓ t) (u t) ∂timeMeasure T := by
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (∫ t, ζ t * F t (u t)
      (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
        ((Icc (0 : ℝ) T).indicator u) t) ∂timeMeasure T) ≤ _
    rw [htest s hs]
    have hU : MemLp ((Icc (0 : ℝ) T).indicator u) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u)
    have henergy := integral_mul_bilinear_diffQuot_le B hB hBpos hU hζ hζpos hζlip hs
    rw [← integral_timeL2_indicator_bilinear_diag B u,
      ← integral_timeL2_indicator_weight_diffQuot B ζ u s] at henergy
    exact add_le_add_left (add_le_add_right henergy _) _
  have hint : Integrable (fun t => B (u t) (u t)) (timeMeasure T) :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (Lp.memLp u) (Lp.memLp u)
  have hβLp : MemLp (_root_.deriv ζ) ∞ (timeMeasure T) :=
    memLp_top_of_bound hζsmooth.continuous_deriv_one.aestronglyMeasurable K
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hζlip)
  have hβbound : (∫ t, D t (u t) (u t) ∂timeMeasure T) ≤
      (K : ℝ) * ∫ t, B (u t) (u t) ∂timeMeasure T := by
    rw [← integral_const_mul]
    have hmul := hint.mul_of_top_right hβLp
    have hintD : Integrable (fun t => D t (u t) (u t)) (timeMeasure T) := by
      exact hmul.congr (Eventually.of_forall fun t => by
        simp only [D, smul_apply, smul_eq_mul, Pi.mul_apply])
    apply integral_mono_ae hintD (hint.const_mul _)
    filter_upwards [] with t
    change _root_.deriv ζ t * B (u t) (u t) ≤ _
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (norm_deriv_le_of_lipschitz hζlip)) (hBpos _)
  change (∫ t, A t (u t) (u t) ∂timeMeasure T) ≤
    (3 * (K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T +
      ∫ t, P t (ℓ t) (u t) ∂timeMeasure T
  linarith

theorem timeL2.integral_mul_bilinear_le_of_cutoff_steklov_identity
    {T : ℝ} (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : timeL2 X T)
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ)
    (htest : ∀ s : ℝ, 0 < s →
      (∫ t, ζ t * F t (u t)
          (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
            ((Icc (0 : ℝ) T).indicator u) t) ∂timeMeasure T) =
        (∫ t, _root_.deriv ζ t * B (u t)
          (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s
            ((Icc (0 : ℝ) T).indicator u) t) ∂timeMeasure T) +
          ∫ t, ζ t * B (u t)
            (s⁻¹ • ((Icc (0 : ℝ) T).indicator u (t + s) -
              (Icc (0 : ℝ) T).indicator u t)) ∂timeMeasure T) :
    (∫ t, ζ t * F t (u t) (u t) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T := by
  have hzero (v : ℝ → X) : (∫ t, ζ t * (0 : timeL2 (X →L[ℝ] ℝ) T) t (v t)
      ∂timeMeasure T) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (X →L[ℝ] ℝ) 2 (timeMeasure T)] with t ht
    rw [ht]
    simp only [Pi.zero_apply, zero_apply, mul_zero]
  have h := u.integral_mul_bilinear_le_of_forced_cutoff_steklov_identity F hF hCF B hB hBpos
    0 hζsmooth hζ hζpos hζlip (fun s hs => by simpa only [hzero, add_zero] using htest s hs)
  simpa only [hzero, add_zero] using h

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/SteklovEnergy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/ForcedTimeH1Energy.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem measurePreserving_add_timeMeasure (a b : ℝ) :
    MeasurePreserving (fun s : ℝ => a + s) (timeMeasure (b - a))
      (volume.restrict (Icc a b)) := by
  have h := (measurePreserving_add_right volume a).restrict_image_emb
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
  simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h

private theorem measurePreserving_sub_timeMeasure (a b : ℝ) :
    MeasurePreserving (fun t : ℝ => t - a) (volume.restrict (Icc a b))
      (timeMeasure (b - a)) := by
  have h := (measurePreserving_add_right volume (-a)).restrict_image_emb
    (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding (Icc a b)
  simpa only [timeMeasure, image_add_const_Icc, add_neg_cancel, sub_eq_add_neg] using h



variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem timeL2.integral_mul_bilinear_le_of_forced_timeH1_test_identity
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : timeL2 X T) (ℓ : timeL2 (X →L[ℝ] ℝ) T)
    (htest : ∀ w : timeH1 X T, w.initial = 0 → w.toFun T = 0 →
      (∫ t, F t (u t) (w.toFun t) ∂timeMeasure T) =
        (∫ t, B (u t) (w.deriv t) ∂timeMeasure T) +
          ∫ t, ℓ t (w.toFun t) ∂timeMeasure T)
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζT : ζ T = 0) :
    (∫ t, ζ t * F t (u t) (u t) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T +
        ∫ t, ζ t * ℓ t (u t) ∂timeMeasure T := by
  apply u.integral_mul_bilinear_le_of_forced_cutoff_steklov_identity F hF hCF B hB hBpos
    ℓ hζsmooth hζ hζpos hζlip
  intro s hs
  let U : ℝ → X := (Icc (0 : ℝ) T).indicator u
  let W : ℝ → X := fun t => DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage s U t
  let Q : ℝ → X := fun t => s⁻¹ • (U (t + s) - U t)
  obtain ⟨w, hwi, hw, hwd, hwT⟩ :=
    exists_timeH1_cutoff_steklovAverage_timeL2 hT u s hζsmooth.contDiffOn hζ0 hζT
  have hW : MemLp W 2 (timeMeasure T) :=
    (memLp_congr_ae (timeL2.coeFn_steklovAverage s u)).mp (Lp.memLp (u.steklovAverage s))
  have hU : MemLp U 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u)
  have hQ : MemLp Q 2 (timeMeasure T) :=
    (((hU.comp_measurePreserving (measurePreserving_add_right volume s)).sub hU).const_smul s⁻¹).restrict _
  have hintB (v : ℝ → X) (hv : MemLp v 2 (timeMeasure T)) :
      Integrable (fun t => B (u t) (v t)) (timeMeasure T) :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl) (Lp.memLp u) hv
  have hβ : MemLp (_root_.deriv ζ) ∞ (timeMeasure T) :=
    memLp_top_of_bound hζsmooth.continuous_deriv_one.aestronglyMeasurable K
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hζlip)
  have hI₁ : Integrable (fun t => _root_.deriv ζ t * B (u t) (W t)) (timeMeasure T) :=
    (hintB W hW).mul_of_top_right hβ
  have hI₂ : Integrable (fun t => ζ t * B (u t) (Q t)) (timeMeasure T) :=
    (hintB Q hQ).mul_of_top_right (hζ.restrict (Icc (0 : ℝ) T))
  have hleft : (∫ t, F t (u t) (w.toFun t) ∂timeMeasure T) =
      ∫ t, ζ t * F t (u t) (W t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hw t ht, map_smul]
    rfl
  have hmass : (∫ t, B (u t) (w.deriv t) ∂timeMeasure T) =
      (∫ t, _root_.deriv ζ t * B (u t) (W t) ∂timeMeasure T) +
        ∫ t, ζ t * B (u t) (Q t) ∂timeMeasure T := by
    rw [← integral_add hI₁ hI₂]
    apply integral_congr_ae
    filter_upwards [hwd] with t ht
    rw [ht, map_add, map_smul, map_smul]
    rfl
  have hsource : (∫ t, ℓ t (w.toFun t) ∂timeMeasure T) =
      ∫ t, ζ t * ℓ t (W t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hw t ht, map_smul]
    rfl
  have h := htest w hwi hwT
  rw [hleft, hmass, hsource] at h
  exact h

theorem timeL2.integral_bilinear_eq_of_timeH1_mass_dual
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ)
    (u : timeL2 X T) (ℓ : timeL2 (X →L[ℝ] ℝ) T)
    (w : timeH1 (X →L[ℝ] ℝ) T)
    (hwmass : w.toFun =ᵐ[timeMeasure T] fun t => B (u t))
    (hwderiv : w.deriv =ᵐ[timeMeasure T] fun t => ℓ t - F t (u t))
    (v : timeH1 X T) (hv0 : v.initial = 0) (hvT : v.toFun T = 0) :
    (∫ t, F t (u t) (v.toFun t) ∂timeMeasure T) =
      (∫ t, B (u t) (v.deriv t) ∂timeMeasure T) +
        ∫ t, ℓ t (v.toFun t) ∂timeMeasure T := by
  have h := timeH1.integral_dual_deriv_add_deriv_dual hT w v
  have hvzero : v.toFun 0 = 0 := by simpa only [timeH1.toFun_zero] using hv0
  rw [hvT, hvzero, map_zero, map_zero, sub_self] at h
  have hvmem : MemLp v.toFun 2 (timeMeasure T) := memLp_of_continuousOn v.continuousOn_toFun
  have hsource : Integrable (fun t => ℓ t (v.toFun t)) (timeMeasure T) :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ => ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (Lp.memLp ℓ) hvmem
  have hform : Integrable (fun t => F t (u t) (v.toFun t)) (timeMeasure T) :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable F hF hCF (Lp.memLp u) hvmem
  have hm : (∫ t, w.toFun t (v.deriv t) ∂timeMeasure T) =
      ∫ t, B (u t) (v.deriv t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hwmass] with t ht
    exact congrArg (fun L : X →L[ℝ] ℝ => L (v.deriv t)) ht
  have hd : (∫ t, w.deriv t (v.toFun t) ∂timeMeasure T) =
      (∫ t, ℓ t (v.toFun t) ∂timeMeasure T) -
        ∫ t, F t (u t) (v.toFun t) ∂timeMeasure T := by
    rw [← integral_sub hsource hform]
    apply integral_congr_ae
    filter_upwards [hwderiv] with t ht
    exact congrArg (fun L : X →L[ℝ] ℝ => L (v.toFun t)) ht
  rw [hm, hd] at h
  linarith only [h]

theorem timeL2.integral_mul_bilinear_le_of_timeH1_mass_dual
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : timeL2 X T) (ℓ : timeL2 (X →L[ℝ] ℝ) T)
    (w : timeH1 (X →L[ℝ] ℝ) T)
    (hwmass : w.toFun =ᵐ[timeMeasure T] fun t => B (u t))
    (hwderiv : w.deriv =ᵐ[timeMeasure T] fun t => ℓ t - F t (u t))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζT : ζ T = 0) :
    (∫ t, ζ t * F t (u t) (u t) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T +
        ∫ t, ζ t * ℓ t (u t) ∂timeMeasure T := by
  exact u.integral_mul_bilinear_le_of_forced_timeH1_test_identity hT F hF hCF B hB hBpos ℓ
    (fun v hv0 hvT => u.integral_bilinear_eq_of_timeH1_mass_dual hT F hF hCF B ℓ w hwmass
      hwderiv v hv0 hvT) hζsmooth hζ hζpos hζlip hζ0 hζT

theorem timeL2.integral_mul_bilinear_le_of_timeH1_mass_dual_integral
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : timeL2 X T) (ℓ : timeL2 (X →L[ℝ] ℝ) T)
    (w : timeH1 (X →L[ℝ] ℝ) T)
    (hwmass : w.toFun =ᵐ[timeMeasure T] fun t => B (u t))
    (hpair : ∀ z : timeL2 X T,
      (∫ t, w.deriv t (z t) ∂timeMeasure T) =
        (∫ t, ℓ t (z t) ∂timeMeasure T) -
          ∫ t, F t (u t) (z t) ∂timeMeasure T)
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζT : ζ T = 0) :
    (∫ t, ζ t * F t (u t) (u t) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, B (u t) (u t) ∂timeMeasure T +
        ∫ t, ζ t * ℓ t (u t) ∂timeMeasure T := by
  refine u.integral_mul_bilinear_le_of_forced_timeH1_test_identity hT F hF hCF B hB hBpos ℓ
    ?_ hζsmooth hζ hζpos hζlip hζ0 hζT
  intro v hv0 hvT
  have h := timeH1.integral_dual_deriv_add_deriv_dual hT w v
  have hvzero : v.toFun 0 = 0 := by simpa only [timeH1.toFun_zero] using hv0
  rw [hvT, hvzero, map_zero, map_zero, sub_self] at h
  have hm : (∫ t, w.toFun t (v.deriv t) ∂timeMeasure T) =
      ∫ t, B (u t) (v.deriv t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hwmass] with t ht
    exact congrArg (fun L : X →L[ℝ] ℝ => L (v.deriv t)) ht
  have hrep : (v.toFunL2 : ℝ → X) =ᵐ[timeMeasure T] v.toFun :=
    TimeSobolev.coeFn_ofContinuousOn v.continuousOn_toFun
  have heq (L : ℝ → X →L[ℝ] ℝ) :
      (∫ t, L t (v.toFunL2 t) ∂timeMeasure T) = ∫ t, L t (v.toFun t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    exact congrArg (L t) ht
  have hd := hpair v.toFunL2
  rw [heq, heq, heq] at hd
  rw [hm, hd] at h
  linarith only [h]



theorem integral_mul_bilinear_le_of_timeH1_mass_dual_integral_on
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0) :
    (∫ s, ζ s * F (a + s) (u (a + s)) (u (a + s)) ∂timeMeasure (b - a)) ≤
      (3 * (K : ℝ) / 2) * ∫ s, B (u (a + s)) (u (a + s)) ∂timeMeasure (b - a) +
        ∫ s, ζ s * β (a + s) (u (a + s)) ∂timeMeasure (b - a) := by
  subst μ
  let hf := measurePreserving_add_timeMeasure a b
  let hb := measurePreserving_sub_timeMeasure a b
  let U : timeL2 X (b - a) := Lp.compMeasurePreserving (fun s => a + s) hf u
  let P : timeL2 (X →L[ℝ] ℝ) (b - a) := Lp.compMeasurePreserving (fun s => a + s) hf β
  have hU : (U : ℝ → X) =ᵐ[timeMeasure (b - a)] fun s => u (a + s) :=
    Lp.coeFn_compMeasurePreserving u hf
  have hP : (P : ℝ → X →L[ℝ] ℝ) =ᵐ[timeMeasure (b - a)] fun s => β (a + s) :=
    Lp.coeFn_compMeasurePreserving β hf
  have hm : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (U s) := by
    filter_upwards [hwmass, hU] with s hs hu
    exact hs.trans (congrArg B hu).symm
  have hp : ∀ z : timeL2 X (b - a),
      (∫ s, w.deriv s (z s) ∂timeMeasure (b - a)) =
        (∫ s, P s (z s) ∂timeMeasure (b - a)) -
          ∫ s, F (a + s) (U s) (z s) ∂timeMeasure (b - a) := by
    intro z
    let Z : Lp X 2 (volume.restrict (Icc a b)) :=
      Lp.compMeasurePreserving (fun t => t - a) hb z
    have hZ : (Z : ℝ → X) =ᵐ[volume.restrict (Icc a b)] fun t => z (t - a) :=
      Lp.coeFn_compMeasurePreserving z hb
    have hZshift : (fun s => Z (a + s)) =ᵐ[timeMeasure (b - a)] z := by
      filter_upwards [hf.quasiMeasurePreserving.ae hZ] with s hs
      simpa only [add_sub_cancel_left] using hs
    have ht (L : ℝ → X → ℝ) :
        (∫ t in Icc a b, L t (Z t)) = ∫ s, L (a + s) (z s) ∂timeMeasure (b - a) := by
      apply (hf.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
        (fun t => L t (Z t))).symm.trans
      exact integral_congr_ae (hZshift.mono fun s hs => congrArg (L (a + s)) hs)
    have h := hpair Z
    rw [ht, ht, ht] at h
    have hd : (∫ s, w.deriv s (z s) ∂timeMeasure (b - a)) =
        ∫ s, ℓ (a + s) (z s) ∂timeMeasure (b - a) := by
      exact integral_congr_ae (hwderiv.mono fun s hs => congrArg (fun L : X →L[ℝ] ℝ => L (z s)) hs)
    have hβ : (∫ s, P s (z s) ∂timeMeasure (b - a)) =
        ∫ s, β (a + s) (z s) ∂timeMeasure (b - a) := by
      exact integral_congr_ae (hP.mono fun s hs => congrArg (fun L : X →L[ℝ] ℝ => L (z s)) hs)
    have hu : (∫ s, F (a + s) (U s) (z s) ∂timeMeasure (b - a)) =
        ∫ s, F (a + s) (u (a + s)) (z s) ∂timeMeasure (b - a) := by
      exact integral_congr_ae (hU.mono fun s hs => congrArg (fun x => F (a + s) x (z s)) hs)
    exact hd.trans (h.trans (congrArg₂ (fun x y : ℝ => x - y) hβ.symm hu.symm))
  have h := U.integral_mul_bilinear_le_of_timeH1_mass_dual_integral (sub_nonneg.mpr hab)
    (fun s => F (a + s))
    (fun x y => (hF x y).comp_quasiMeasurePreserving hf.quasiMeasurePreserving)
    (hf.quasiMeasurePreserving.ae hCF) B hB hBpos P w hm hp
    hζsmooth hζ hζpos hζlip hζ0 hζb
  have hleft : (∫ s, ζ s * F (a + s) (U s) (U s) ∂timeMeasure (b - a)) =
      ∫ s, ζ s * F (a + s) (u (a + s)) (u (a + s)) ∂timeMeasure (b - a) := by
    exact integral_congr_ae (hU.mono fun s hs => congrArg (fun x => ζ s * F (a + s) x x) hs)
  have hmass : (∫ s, B (U s) (U s) ∂timeMeasure (b - a)) =
      ∫ s, B (u (a + s)) (u (a + s)) ∂timeMeasure (b - a) := by
    exact integral_congr_ae (hU.mono fun s hs => congrArg (fun x => B x x) hs)
  have hsource : (∫ s, ζ s * P s (U s) ∂timeMeasure (b - a)) =
      ∫ s, ζ s * β (a + s) (u (a + s)) ∂timeMeasure (b - a) := by
    apply integral_congr_ae
    filter_upwards [hP, hU] with s hs hu
    exact congrArg₂ (fun L x => ζ s * L x) hs hu
  rw [hleft, hmass, hsource] at h
  exact h



theorem timeL2.integral_mul_bilinear_comp_le_of_forced_timeH1_test_identity
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ)
    (u : timeL2 X T) (ℓ : timeL2 (X →L[ℝ] ℝ) T)
    (htest : ∀ w : timeH1 X T, w.initial = 0 → w.toFun T = 0 →
      (∫ t, B (u t) (w.deriv t) ∂timeMeasure T) +
        (∫ t, F t (u t) (w.toFun t) ∂timeMeasure T) =
          ∫ t, ℓ t (w.toFun t) ∂timeMeasure T)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζT : ζ T = 0) :
    (∫ t, ζ t * F t (u t) (L (u t)) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, -(B (u t) (L (u t))) ∂timeMeasure T +
        ∫ t, ζ t * ℓ t (L (u t)) ∂timeMeasure T := by
  let FL : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
    (F t).bilinearComp (ContinuousLinearMap.id ℝ X) L
  let BL : X →L[ℝ] X →L[ℝ] ℝ :=
    -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)
  let precomp : (X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ L
  let ℓL := precomp.compLpL 2 (timeMeasure T) ℓ
  have hℓL : ℓL =ᵐ[timeMeasure T] fun t => (ℓ t).comp L :=
    precomp.coeFn_compLpL ℓ
  have hFL : ∀ x y, AEStronglyMeasurable (fun t => FL t x y) (timeMeasure T) :=
    fun x y => hF x (L y)
  have hFLnorm : ∀ᵐ t ∂timeMeasure T, ‖FL t‖ ≤ max CF 0 * ‖L‖ := by
    filter_upwards [hCF] with t ht
    dsimp only [FL]
    rw [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.opNorm_flip]
    exact ((F t).flip.opNorm_comp_le L).trans (by
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right (ht.trans (le_max_left _ _)) (norm_nonneg _))
  have htestL : ∀ w : timeH1 X T, w.initial = 0 → w.toFun T = 0 →
      (∫ t, FL t (u t) (w.toFun t) ∂timeMeasure T) =
        (∫ t, BL (u t) (w.deriv t) ∂timeMeasure T) +
          ∫ t, ℓL t (w.toFun t) ∂timeMeasure T := by
    intro w hw0 hwT
    let v := timeOpH1 (fun _ : ℝ => L) contDiffOn_const w
    have hv0 : v.initial = 0 := by
      rw [timeOpH1_initial, hw0, map_zero]
    have hvT : v.toFun T = 0 := by
      rw [timeOpH1_toFun _ _ _ ⟨hT, le_rfl⟩, hwT, map_zero]
    have hv : ∀ᵐ t ∂timeMeasure T, v.toFun t = L (w.toFun t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact timeOpH1_toFun _ _ _ ht
    have hvd : v.deriv =ᵐ[timeMeasure T] fun t => L (w.deriv t) := by
      simpa only [deriv_const, zero_apply, zero_add] using
        timeOpH1_deriv_ae (fun _ : ℝ => L) contDiffOn_const w
    have h := htest v hv0 hvT
    have hmass : (∫ t, B (u t) (v.deriv t) ∂timeMeasure T) =
        -(∫ t, BL (u t) (w.deriv t) ∂timeMeasure T) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hvd] with t ht
      rw [ht]
      simp only [BL, neg_apply, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.id_apply, neg_neg]
    have hform : (∫ t, F t (u t) (v.toFun t) ∂timeMeasure T) =
        ∫ t, FL t (u t) (w.toFun t) ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [hv] with t ht
      rw [ht]
      rfl
    have hsource : (∫ t, ℓ t (v.toFun t) ∂timeMeasure T) =
        ∫ t, ℓL t (w.toFun t) ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [hv, hℓL] with t ht hℓt
      rw [ht, hℓt]
      rfl
    rw [hmass, hform, hsource] at h
    linarith only [h]
  have henergy := u.integral_mul_bilinear_le_of_forced_timeH1_test_identity hT FL hFL
    hFLnorm BL hBL hBLpos ℓL htestL hζsmooth hζ hζpos hζlip hζ0 hζT
  have hsource : (∫ t, ζ t * ℓL t (u t) ∂timeMeasure T) =
      ∫ t, ζ t * ℓ t (L (u t)) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hℓL] with t ht
    rw [ht]
    rfl
  rw [hsource] at henergy
  exact henergy


theorem integral_neg_bilinear_comp_le_of_timeH1_mass_dual_integral_on
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0) :
    (∫ s, ζ s * -(F (a + s) (u (a + s)) (L (u (a + s)))) ∂timeMeasure (b - a)) ≤
      (3 * (K : ℝ) / 2) * ∫ s, -(B (u (a + s)) (L (u (a + s)))) ∂timeMeasure (b - a) +
        ∫ s, ζ s * -(β (a + s) (L (u (a + s)))) ∂timeMeasure (b - a) := by
  let P : (X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) := -(ContinuousLinearMap.precomp ℝ L)
  let FL : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
    -((F t).bilinearComp (ContinuousLinearMap.id ℝ X) L)
  let BL : X →L[ℝ] X →L[ℝ] ℝ :=
    -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)
  let ℓL := P.compLpL 2 μ ℓ
  let βL := P.compLpL 2 μ β
  let wL := timeOpH1 (fun _ : ℝ => P) contDiffOn_const w
  have hℓL : ℓL =ᵐ[μ] fun t => -((ℓ t).comp L) := P.coeFn_compLpL ℓ
  have hβL : βL =ᵐ[μ] fun t => -((β t).comp L) := P.coeFn_compLpL β
  have hFL : ∀ x y, AEStronglyMeasurable (fun t => FL t x y) μ :=
    fun x y => (hF x (L y)).neg
  have hFLnorm : ∀ᵐ t ∂μ, ‖FL t‖ ≤ max CF 0 * ‖L‖ := by
    filter_upwards [hCF] with t ht
    dsimp only [FL]
    rw [ContinuousLinearMap.opNorm_neg, ContinuousLinearMap.bilinearComp, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.opNorm_flip]
    exact ((F t).flip.opNorm_comp_le L).trans (by
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right (ht.trans (le_max_left _ _)) (norm_nonneg _))
  have hshift : MeasurePreserving (fun s : ℝ => a + s) (timeMeasure (b - a)) μ := by
    rw [hμ]
    have h := (measurePreserving_add_right volume a).restrict_image_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h
  have hwLmass : wL.toFun =ᵐ[timeMeasure (b - a)] fun s => BL (u (a + s)) := by
    filter_upwards [hwmass, ae_restrict_mem measurableSet_Icc] with s hs hsmem
    rw [timeOpH1_toFun _ _ _ hsmem, hs]
    rfl
  have hwLderiv : wL.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓL (a + s) := by
    have hd : wL.deriv =ᵐ[timeMeasure (b - a)] fun s => P (w.deriv s) := by
      simpa only [deriv_const, zero_apply, zero_add] using
        timeOpH1_deriv_ae (fun _ : ℝ => P) contDiffOn_const w
    filter_upwards [hd, hwderiv, hshift.quasiMeasurePreserving.ae hℓL] with s hs hds hℓs
    rw [hs, hds, hℓs]
    rfl
  have hpairL : ∀ z : Lp X 2 μ,
      (∫ t, ℓL t (z t) ∂μ) = (∫ t, βL t (z t) ∂μ) -
        ∫ t, FL t (u t) (z t) ∂μ := by
    intro z
    let zL := L.compLpL 2 μ z
    have hzL : zL =ᵐ[μ] fun t => L (z t) := L.coeFn_compLpL z
    have hp (ψ : Lp (X →L[ℝ] ℝ) 2 μ) :
        (∫ t, (P.compLpL 2 μ ψ) t (z t) ∂μ) = -(∫ t, ψ t (zL t) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [P.coeFn_compLpL ψ, hzL] with t hpt hzt
      rw [hpt, hzt]
      rfl
    have hf : (∫ t, FL t (u t) (z t) ∂μ) = -(∫ t, F t (u t) (zL t) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hzL] with t hzt
      rw [hzt]
      rfl
    rw [hp ℓ, hp β, hf, hpair zL]
    ring
  have h := integral_mul_bilinear_le_of_timeH1_mass_dual_integral_on hab μ hμ FL hFL hFLnorm
    BL hBL hBLpos u ℓL βL wL hwLmass hwLderiv hpairL hζsmooth hζ hζpos hζlip hζ0 hζb
  have hsource : (∫ s, ζ s * βL (a + s) (u (a + s)) ∂timeMeasure (b - a)) =
      ∫ s, ζ s * -(β (a + s) (L (u (a + s)))) ∂timeMeasure (b - a) := by
    apply integral_congr_ae
    filter_upwards [hshift.quasiMeasurePreserving.ae hβL] with s hs
    rw [hs]
    rfl
  rw [hsource] at h
  exact h


theorem timeL2.integral_mul_bilinear_comp_le_of_timeH1_mass_dual
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (timeMeasure T))
    {CF : ℝ} (hCF : ∀ᵐ t ∂timeMeasure T, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : timeL2 X T)
    (β : timeL2 (X →L[ℝ] ℝ) T) (w : timeH1 (X →L[ℝ] ℝ) T)
    (hwmass : w.toFun =ᵐ[timeMeasure T] fun t => B (u t))
    (hwderiv : w.deriv =ᵐ[timeMeasure T] fun t => F t (u t) + β t)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζT : ζ T = 0) :
    (∫ t, ζ t * F t (u t) (L (u t)) ∂timeMeasure T) ≤
      (3 * (K : ℝ) / 2) * ∫ t, -(B (u t) (L (u t))) ∂timeMeasure T -
        ∫ t, ζ t * β t (L (u t)) ∂timeMeasure T := by
  have hFn : ∀ x y, AEStronglyMeasurable (fun t => (-F t) x y) (timeMeasure T) :=
    fun x y => (hF x y).neg
  have hCFn : ∀ᵐ t ∂timeMeasure T, ‖-F t‖ ≤ CF := by
    simpa only [norm_neg] using hCF
  have hdn : w.deriv =ᵐ[timeMeasure T] fun t => β t - (-F t) (u t) := by
    filter_upwards [hwderiv] with t ht
    rw [ht]
    simp only [neg_apply, sub_neg_eq_add, add_comm]
  have hneg (v : ℝ → X) : (∫ t, (-β) t (v t) ∂timeMeasure T) =
      -(∫ t, β t (v t) ∂timeMeasure T) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg β] with t ht
    rw [ht]
    rfl
  have htest : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      (∫ t, B (u t) (v.deriv t) ∂timeMeasure T) +
        (∫ t, F t (u t) (v.toFun t) ∂timeMeasure T) =
          ∫ t, (-β) t (v.toFun t) ∂timeMeasure T := by
    intro v hv0 hvT
    have h := u.integral_bilinear_eq_of_timeH1_mass_dual hT (fun t => -F t)
      hFn hCFn B β w hwmass hdn v hv0 hvT
    simp only [neg_apply, integral_neg] at h
    rw [hneg]
    linarith only [h]
  have h := u.integral_mul_bilinear_comp_le_of_forced_timeH1_test_identity hT
    F hF hCF B (-β) htest L hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζT
  have hs : (∫ t, ζ t * (-β) t (L (u t)) ∂timeMeasure T) =
      -(∫ t, ζ t * β t (L (u t)) ∂timeMeasure T) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg β] with t ht
    rw [ht]
    change ζ t * -(β t (L (u t))) = -(ζ t * β t (L (u t)))
    exact mul_neg _ _
  rw [hs, ← sub_eq_add_neg] at h
  exact h

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/ForcedTimeH1Energy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergTimeEnergy.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem integral_time_shift_weight
    (a b : ℝ) (ζ g : ℝ → ℝ) :
    (∫ s, ζ s * g (a + s) ∂timeMeasure (b - a)) =
      ∫ t in Icc a b, ζ (t - a) * g t := by
  have hshift : MeasurePreserving (fun s : ℝ => a + s)
      (timeMeasure (b - a)) (volume.restrict (Icc a b)) := by
    have h := (measurePreserving_add_right volume a).restrict_image_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h
  simpa only [add_sub_cancel_left] using
    hshift.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
      (fun t => ζ (t - a) * g t)

private theorem integral_time_shift
    (a b : ℝ) (g : ℝ → ℝ) :
    (∫ s, g (a + s) ∂timeMeasure (b - a)) = ∫ t in Icc a b, g t := by
  simpa only [one_mul] using integral_time_shift_weight a b (fun _ => 1) g

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem integral_neg_bilinear_comp_le_on
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0) :
    (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) ∂μ) ≤
      (3 * (K : ℝ) / 2) * (∫ t, -(B (u t) (L (u t))) ∂μ) +
        ∫ t, ζ (t - a) * -(β t (L (u t))) ∂μ := by
  have he := integral_neg_bilinear_comp_le_of_timeH1_mass_dual_integral_on hab μ hμ
    F hF hCF B u ℓ β w hwmass hwderiv hpair L hBL hBLpos
    hζsmooth hζ hζpos hζlip hζ0 hζb
  rw [integral_time_shift_weight a b ζ (fun t => -(F t (u t) (L (u t)))),
    integral_time_shift a b (fun t => -(B (u t) (L (u t)))),
    integral_time_shift_weight a b ζ (fun t => -(β t (L (u t))))] at he
  simpa only [hμ] using he

private theorem integral_energy_le_of_coercivity
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0)
    {E P : ℝ → ℝ} (hE : Integrable E μ) {lam C0 C1 Cf Cr : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ᵐ t ∂μ, lam / 2 * E t ≤ -(F t (u t) (L (u t))) + C0 * ‖u t‖^2)
    (hmass : ∀ x, -(B x (L x)) ≤ C1 * ‖x‖^2)
    (hsource : |∫ t, ζ (t - a) * β t (L (u t)) ∂μ| ≤
      lam / 4 * (∫ t, ζ (t - a) * E t ∂μ) +
        Cf * (∫ t, ζ (t - a) * P t ∂μ) + Cr * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ)) :
    (∫ t, ζ (t - a) * E t ∂μ) ≤ (4 / lam) *
      ((3 * (K : ℝ) / 2) * C1 * (∫ t, ‖u t‖^2 ∂μ) +
        (C0 + Cr) * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) +
          Cf * (∫ t, ζ (t - a) * P t ∂μ)) := by
  have he := integral_neg_bilinear_comp_le_on hab μ hμ F hF hCF B u ℓ β w
    hwmass hwderiv hpair L hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζb
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hχ : MemLp (fun t => ζ (t - a)) ∞ μ := by
    rw [hμ]
    exact (hζ.comp_measurePreserving hshift).restrict _
  have hχpos : ∀ᵐ t ∂μ, 0 ≤ ζ (t - a) := by
    rw [hμ]
    exact (hshift.quasiMeasurePreserving.ae hζpos).filter_mono (ae_mono Measure.restrict_le_self)
  have huI : Integrable (fun t => ‖u t‖^2) μ := (Lp.memLp u).norm.integrable_sq
  have hLE : MemLp (fun t => L (u t)) 2 μ := (Lp.memLp u).continuousLinearMap_comp L
  have hFI : Integrable (fun t => -(F t (u t) (L (u t)))) μ :=
    (integrable_bilinear_of_apply_aestronglyMeasurable F hF hCF
      (Lp.memLp u) hLE).neg
  have hBI : Integrable (fun t => -(B (u t) (L (u t)))) μ :=
    (integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (Lp.memLp u) hLE).neg
  have hmassI := integral_mono_ae hBI (huI.const_mul C1)
    (Eventually.of_forall fun t => hmass (u t))
  rw [integral_const_mul] at hmassI
  have hcoerI := integral_mono_ae ((hE.mul_of_top_right hχ).const_mul (lam / 2))
    ((hFI.mul_of_top_right hχ).add ((huI.mul_of_top_right hχ).const_mul C0))
      (by
        filter_upwards [hcoer, hχpos] with t ht hζt
        simpa only [Pi.mul_apply, Pi.add_apply, mul_add, mul_assoc, mul_left_comm (ζ (t - a))]
          using mul_le_mul_of_nonneg_left ht hζt)
  simp only [Pi.mul_apply, Pi.add_apply] at hcoerI
  have hsum : (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) +
      C0 * (ζ (t - a) * ‖u t‖^2) ∂μ) =
      (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) ∂μ) +
        C0 * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) := by
    rw [integral_add (show Integrable (fun t => ζ (t - a) * -(F t (u t) (L (u t)))) μ from
      hFI.mul_of_top_right hχ)
      (show Integrable (fun t => C0 * (ζ (t - a) * ‖u t‖^2)) μ from
        (huI.mul_of_top_right hχ).const_mul C0), integral_const_mul]
  rw [hsum, integral_const_mul] at hcoerI
  have hnegative : (∫ t, ζ (t - a) * -(β t (L (u t))) ∂μ) ≤
      |∫ t, ζ (t - a) * β t (L (u t)) ∂μ| := by
    simpa only [mul_neg, integral_neg] using
      neg_le_abs (∫ t, ζ (t - a) * β t (L (u t)) ∂μ)
  have hmassbound := mul_le_mul_of_nonneg_left hmassI (show 0 ≤ 3 * (K : ℝ) / 2 by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlam).mpr
  have hb : lam * (∫ t, ζ (t - a) * E t ∂μ) ≤
      4 * ((3 * (K : ℝ) / 2) * C1 * (∫ t, ‖u t‖^2 ∂μ) +
        (C0 + Cr) * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) +
          Cf * (∫ t, ζ (t - a) * P t ∂μ)) := by
    nlinarith only [he, hcoerI, hnegative, hsource, hmassbound]
  nlinarith only [hb]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev


open Bundle
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))


omit [NeZero n] in
private theorem cutoff_diffQuot_integral_le_restrict
    {f η : EuStd → ℝ} (hη : Continuous η) (hfmeas : AEStronglyMeasurable f (volume.restrict (tsupport η))) (hηb : ∀ z, |η z| ≤ 1)
    (hf : Integrable (fun z => f z ^ 2) (volume.restrict (tsupport η))) :
    (∫ z, (η z * f z)^2) ≤ ∫ z in tsupport η, f z^2 := by
  have hsq (z) : (η z)^2 ≤ 1 := by nlinarith [sq_nonneg (η z), hηb z, neg_abs_le (η z), le_abs_self (η z)]
  have heq : (∫ z, (η z * f z)^2) = ∫ z in tsupport η, (η z * f z)^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_pow (by decide)]
  rw [heq]
  have hg : Integrable (fun z => (η z*f z)^2) (volume.restrict (tsupport η)) := by
    apply hf.mono' ?_ ?_
    · exact (hη.aestronglyMeasurable.mul hfmeas).pow 2
    · filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_sq, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (hsq z)
  apply integral_mono_ae hg hf
  filter_upwards [] with z
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hsq z)



private theorem exists_cutoff_diffQuot_integral_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (hηb : ∀ z, |η z| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ), |h| ≤ δ → ∀ u : H1ComplDirichlet q,
      let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
      (∫ z, (η z * Sobolev.diffQuot k h (fun z => H1ComplDirichletToLp q u (x z)) z)^2) ≤
        C * ‖u‖^2 := by
  obtain ⟨δ, hδ, C, hC, hroom, hbound⟩ :=
    exists_integral_sq_weakPartial_diffQuot_chartInverse_le q α hΩ hΩc hΩs hηc hηs
  refine ⟨δ, hδ, C, hC, hroom, ?_⟩
  intro k h hh u x
  let U := fun z => H1ComplDirichletToLp q u (x z)
  have hU : MemLp U 2 (volume.restrict Ω) :=
    (memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u).memLp
  have hD := Sobolev.memLp_diffQuot_restrict hΩ.measurableSet (isClosed_tsupport η).measurableSet
    hU k h ((Metric.cthickening_mono hh _).trans hroom)
  have hb := hbound k h hh u
  have hnonneg : 0 ≤ ∑ i, ∫ z in tsupport η,
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z)^2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact (cutoff_diffQuot_integral_le_restrict hη hD.aestronglyMeasurable hηb hD.integrable_sq).trans
    (le_trans (le_add_of_nonneg_left hnonneg) hb)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet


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

private theorem integral_mul_chart_source_dual_comp_eq
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω, f (t, y) * H1ComplDirichletToLp q (z t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ)
    (L : H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q)
    (v : Lp (H1ComplDirichlet q) 2 μ)
    {ζ : Z → ℝ} (hζ : MemLp ζ ∞ μ) :
    (∫ t, ζ t * β t (L (v t)) ∂μ) =
      ∫ t, ζ t * (∫ y in Ω, f (t, y) * H1ComplDirichletToLp q (L (v t))
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ := by
  have hz : MemLp (fun t => ζ t • L (v t)) 2 μ :=
    hζ.smul ((Lp.memLp v).continuousLinearMap_comp L)
  let z := hz.toLp (fun t => ζ t • L (v t))
  have hzeq : (z : Z → H1ComplDirichlet q) =ᵐ[μ] fun t => ζ t • L (v t) := hz.coeFn_toLp
  calc
    (∫ t, ζ t * β t (L (v t)) ∂μ) = ∫ t, β t (z t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hzeq] with t ht
      rw [ht, map_smul, smul_eq_mul]
    _ = _ := (hβ z).trans (by
      apply integral_congr_ae
      filter_upwards [hzeq] with t ht
      rw [ht, map_smul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset))
        (Lp.coeFn_smul (ζ t) (H1ComplDirichletToLp q (L (v t))))] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul]
      ring)


private theorem abs_integral_mul_chart_source_dual_dirichletNirenbergTest_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯) (v : Lp (H1ComplDirichlet q) 2 μ)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω, f (t, y) * H1ComplDirichletToLp q (z t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ)
    {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    {ζ : Z → ℝ} (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun t z => H1ComplDirichletToLp q (v t) (x z)
    |∫ t, ζ t * β t (smoothMulH1ComplDirichlet q φ
      (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom (v t))) ∂μ| ≤
      ε * (∫ t, ζ t * (∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (v t)) z)^2) ∂μ) +
      (2 * ε)⁻¹ * (phiSupBound q φ)^2 * (∫ t, ζ t * (∫ z in Ω, (f (t, z))^2) ∂μ) +
      4 * ε * N^2 * (∫ t, ζ t * (∫ z in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (U t) z)^2) ∂μ) := by
  intro x U
  let L := (smoothMulH1ComplDirichlet q φ).comp
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom)
  have hp := integral_mul_chart_source_dual_comp_eq q α hΩ hΩc hΩs f β hβ L v hζ
  dsimp only [L, ContinuousLinearMap.comp_apply] at hp
  rw [hp]
  exact abs_integral_mul_integral_mul_smoothMul_dirichletNirenbergTest_le
    q α hΩ hΩc hΩs φ v f hη hηc hηb k hηd hε h hroom hζ hζpos

private theorem exists_abs_integral_mul_chart_source_dual_dirichletNirenbergTest_sum_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (hηs : tsupport η ⊆ Ω)
    {N lam : ℝ} (hηd : ∀ k x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    (hlam : 0 < lam) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (v : Lp (H1ComplDirichlet q) 2 μ) (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
        (β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ),
      (∀ z : Lp (H1ComplDirichlet q) 2 μ,
        (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω, f (t, y) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ) →
      ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ), |h| ≤ δ →
        ∀ ζ : Z → ℝ, MemLp ζ ∞ μ → (∀ᵐ t ∂μ, 0 ≤ ζ t) →
      ∀ hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω,
      |∫ t, ζ t * β t (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom (v t))) ∂μ| ≤
        lam / 4 * (∫ t, ζ t * (∑ i, ∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2) ∂μ) +
        (2 / lam) * (phiSupBound q φ)^2 * (∫ t, ζ t * (∫ z in Ω, (f (t, z))^2) ∂μ) +
        lam * N^2 * C * (∫ t, ζ t * ‖v t‖^2 ∂μ) := by
  obtain ⟨δ, hδ, C, hC, hroom, hbound⟩ :=
    exists_integral_sq_weakPartial_diffQuot_chartInverse_le q α hΩ hΩc hΩs hηc hηs
  refine ⟨δ, C, hδ, hC, hroom, ?_⟩
  intro v f β hβ k h hh ζ hζ hζpos hroomh
  let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
  let U := fun t z => H1ComplDirichletToLp q (v t) (x z)
  let Ei := fun i t => ∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2
  let R := fun t => ∫ z in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (U t) z)^2
  have hEi (i) : Integrable (Ei i) μ :=
    DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_cutoff_diffQuot_comp
      hΩ.measurableSet (hη.continuous.memLp_of_hasCompactSupport hηc) k h
        ((Metric.cthickening_mono hh _).trans hroom)
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i) (Lp.memLp v)
  have hsum : Integrable (fun t => ∑ i, Ei i t) μ := integrable_finsetSum _ (fun i _ => hEi i)
  have hsingle : (∫ t, ζ t * Ei k t ∂μ) ≤ ∫ t, ζ t * (∑ i, Ei i t) ∂μ := by
    apply integral_mono_ae ((hEi k).mul_of_top_right hζ) (hsum.mul_of_top_right hζ)
    filter_upwards [hζpos] with t ht
    apply mul_le_mul_of_nonneg_left _ ht
    exact Finset.single_le_sum (f := fun i => Ei i t) (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)
  have hRbound (t) : R t ≤ C * ‖v t‖^2 := by
    have hb := hbound k h hh (v t)
    have hnonneg : 0 ≤ ∑ i, ∫ z in tsupport η,
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) z)^2 :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_left hnonneg).trans hb
  have hRmeas : AEStronglyMeasurable R μ := by
    have hK := (isClosed_tsupport η).measurableSet
    let A := (chartRestrictionLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
    have hi := DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_diffQuot_on_comp
      hΩ.measurableSet hK k h ((Metric.cthickening_mono hh _).trans hroom) A (Lp.memLp v)
    apply hi.aestronglyMeasurable.congr
    filter_upwards [] with t
    apply integral_congr_ae
    apply (DifferentialGeometry.Analysis.Sobolev.diffQuot_congr_ae_on hΩ.measurableSet hK k h
      ((Metric.cthickening_mono hh _).trans hroom)
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q (v t)))).fun_comp (· ^ 2)
  have hRint : Integrable R μ := ((Lp.memLp v).norm.integrable_sq.const_mul C).mono'
    hRmeas (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hRbound t)
  have hRI := integral_mono_ae (hRint.mul_of_top_right hζ)
    (((Lp.memLp v).norm.integrable_sq.mul_of_top_right hζ).const_mul C) (by
      filter_upwards [hζpos] with t ht
      change ζ t * R t ≤ C * (ζ t * ‖v t‖^2)
      nlinarith only [mul_le_mul_of_nonneg_left (hRbound t) ht])
  rw [integral_const_mul] at hRI
  have hs := abs_integral_mul_chart_source_dual_dirichletNirenbergTest_le
    q α hΩ hΩc hΩs φ v f β hβ hη hηc hηb k (hηd k)
      (show 0 < lam / 4 by positivity) h ((Metric.cthickening_mono hh _).trans hroom) hζ hζpos
  have hcoeff : (2 * (lam / 4))⁻¹ = 2 / lam := by field_simp; norm_num
  rw [hcoeff] at hs
  dsimp only [Ei, R, U, x, Pi.mul_apply] at hsingle hRI hs
  have hm := mul_le_mul_of_nonneg_left hsingle (show 0 ≤ lam / 4 by positivity)
  have hr := mul_le_mul_of_nonneg_left hRI (show 0 ≤ lam * N^2 by positivity)
  nlinarith only [hs, hm, hr]

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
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

theorem exists_local_dirichlet_nirenberg_time_energy_bound
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, densityOnEuclid q α z *
      φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc a b, ∀ y ∈ Ω, ∀ ξ : Fin (Module.finrank ℝ EuN) → ℝ,
      lam * ∑ i, (ξ i)^2 ≤ ∑ i, ∑ j, invGramOnEuclid (G.metric t) α i j y * ξ i * ξ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (v : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)))
        (f : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
        (ℓ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 (volume.restrict (Icc a b)))
        (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a)),
      (∀ᵐ s ∂timeMeasure (b - a), ∀ z,
        w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s))) (H1ComplDirichletToLp q z)) →
      (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) →
      (∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
        (∫ t in Icc a b, ℓ t (z t)) = (∫ t in Icc a b, β t (z t)) -
          ∫ t in Icc a b, (∑ i, ∑ j, ∫ y in Ω,
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
              (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
              dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y)) →
      (∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
        (∫ t in Icc a b, β t (z t)) = ∫ t in Icc a b, (∫ y in Ω,
          f (t,y) * H1ComplDirichletToLp q (z t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y)))) →
      ∀ k h, |h| ≤ δ → ∀ (ζ : ℝ → ℝ) (K : ℝ≥0), ContDiff ℝ 1 ζ → MemLp ζ ∞ volume →
        (∀ᵐ t ∂volume, 0 ≤ ζ t) → LipschitzWith K ζ → ζ 0 = 0 → ζ (b - a) = 0 →
        (∫ t in Icc a b, ζ (t - a) * (∑ i, ∫ z, (η z * Sobolev.diffQuot k h
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2)) ≤
          C * ((K:ℝ) * (∫ t in Icc a b, ‖v t‖^2) +
            (∫ t in Icc a b, ζ (t - a) * ‖v t‖^2) +
            (∫ t in Icc a b, ζ (t - a) * (∫ z in Ω, (f (t,z))^2))) := by
  let μ := volume.restrict (Icc a b)
  have he₀ := exists_local_dirichlet_nirenberg_lower_bound
    hG isCompact_Icc hreg q α hΩ hΩc hΩs φ hφ hη hηc hηs hηb hlam hcoer
  let δ₀ := he₀.choose
  have hδ₀ := he₀.choose_spec.1
  let C₀ := he₀.choose_spec.2.choose
  have hC₀ := he₀.choose_spec.2.choose_spec.1
  have hroom₀ := he₀.choose_spec.2.choose_spec.2.choose
  have hc₀ := he₀.choose_spec.2.choose_spec.2.choose_spec
  have he₁ := exists_cutoff_diffQuot_integral_le q α hΩ hΩc hΩs hη.continuous hηc hηs hηb
  let δ₁ := he₁.choose
  have hδ₁ := he₁.choose_spec.1
  let C₁ := he₁.choose_spec.2.choose
  have hC₁ := he₁.choose_spec.2.choose_spec.1
  have hroom₁ := he₁.choose_spec.2.choose_spec.2.1
  have hc₁ := he₁.choose_spec.2.choose_spec.2.2
  obtain ⟨N, hN⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  have hNbound k z : |fderiv ℝ η z (EuclideanSpace.single k 1)| ≤ N := by
    calc
      _ = ‖fderiv ℝ η z (EuclideanSpace.single k 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ η z‖ * ‖EuclideanSpace.single k (1:ℝ)‖ := (fderiv ℝ η z).le_opNorm _
      _ = ‖fderiv ℝ η z‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ N := hN z
  have he₂ := exists_abs_integral_mul_chart_source_dual_dirichletNirenbergTest_sum_le
    (μ := μ) q α hΩ hΩc hΩs φ hη hηc hηb hηs hNbound hlam
  let δ₂ := he₂.choose
  let C₂ := he₂.choose_spec.choose
  have hδ₂ := he₂.choose_spec.choose_spec.1
  have hC₂ := he₂.choose_spec.choose_spec.2.1
  have hroom₂ := he₂.choose_spec.choose_spec.2.2.1
  have hc₂ := he₂.choose_spec.choose_spec.2.2.2
  let δ := min δ₀ (min δ₁ δ₂)
  let Cf := (2 / lam) * (Laplacian.phiSupBound q φ)^2
  let Cr := lam * N^2 * C₂
  let C := (4 / lam) * max (3 / 2 * C₁) (max (C₀ + Cr) Cf)
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have hCf : 0 ≤ Cf := by dsimp only [Cf]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hd0 : δ ≤ δ₀ := min_le_left _ _
  have hd1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hroom : Metric.cthickening δ (tsupport η) ⊆ Ω := (Metric.cthickening_mono hd0 _).trans hroom₀
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ hδ₂), C, hC, hroom, ?_⟩
  intro v f ℓ β w hwmass hwderiv hpair hsource k h hh ζ K hζsmooth hζ hζpos hζlip hζ0 hζb
  have hh0 := hh.trans hd0
  have hh1 := hh.trans hd1
  have hh2 := hh.trans hd2
  have hroomh := (Metric.cthickening_mono hh _).trans hroom
  let L := (smoothMulH1ComplDirichlet q φ).comp
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroomh)
  let J := H1ComplDirichletToLp q
  let B := (innerSL ℝ).bilinearComp J J
  have hmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (v (a + s)) := by
    filter_upwards [hwmass] with s hs
    ext z
    exact hs z
  have hφ' : ∀ z ∈ Metric.cthickening |h| (tsupport η),
      chartDensity (I := I_hs) q α ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1 := by
    intro z hz
    exact hφ z (hroomh hz)
  obtain ⟨hsymm, hpos, hval⟩ := dirichletNirenbergTest_symmetric_nonpos_of_mul_chartDensity
    q α hΩ hΩc hΩs hη hηc φ k h hroomh hφ'
  have hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ (H1ComplDirichlet q)) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ (H1ComplDirichlet q)) L) := by
    have heq : -(B.bilinearComp (ContinuousLinearMap.id ℝ (H1ComplDirichlet q)) L) =
        -(innerSL ℝ).bilinearComp J (J.comp L) := by ext x z; rfl
    rw [heq]
    exact hsymm
  have hBLpos (x : H1ComplDirichlet q) : 0 ≤ -(B x (L x)) := hpos x
  have hmassbound (x : H1ComplDirichlet q) : -(B x (L x)) ≤ C₁ * ‖x‖^2 := by
    have heq : -(B x (L x)) = ∫ z, (η z * Sobolev.diffQuot k h
        (fun z => H1ComplDirichletToLp q x
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) z)^2 := by
      change (-(innerSL ℝ).bilinearComp J (J.comp L)) x x = _
      rw [hval x x]
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    rw [heq]
    exact hc₁ k h hh1 x
  have hexF := exists_local_dirichlet_bilinear_form_family q hG isCompact_Icc hreg α hΩ hΩc hΩs
  let F := hexF.choose
  have hF (t) (x z : H1ComplDirichlet q) : F t x z = ∑ i, ∑ j, ∫ y in Ω,
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i x y *
        (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
        dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z y := hexF.choose_spec.1 t x z
  have hFm := hexF.choose_spec.2.1
  let CF := hexF.choose_spec.2.2.choose
  have hCF := hexF.choose_spec.2.2.choose_spec.2
  have hpairF (z : Lp (H1ComplDirichlet q) 2 μ) :
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) - ∫ t, F t (v t) (z t) ∂μ := by
    simpa only [hF] using hpair z
  let Ei := fun i t => ∫ z, (η z * Sobolev.diffQuot k h
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2
  let E := fun t => ∑ i, Ei i t
  have hEi (i) : Integrable (Ei i) μ :=
    Sobolev.integrable_integral_sq_cutoff_diffQuot_comp hΩ.measurableSet
      (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroomh
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i) (Lp.memLp v)
  have hEI : Integrable E μ := integrable_finsetSum _ (fun i _ => hEi i)
  have hcoercF : ∀ᵐ t ∂μ, lam / 2 * E t ≤ -(F t (v t) (L (v t))) + C₀ * ‖v t‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [E, Ei, hF, L, ContinuousLinearMap.comp_apply] using hc₀ t ht k h hh0 (v t)
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hχ : MemLp (fun t => ζ (t - a)) ∞ μ := (hζ.comp_measurePreserving hshift).restrict _
  have hχpos : ∀ᵐ t ∂μ, 0 ≤ ζ (t - a) :=
    (hshift.quasiMeasurePreserving.ae hζpos).filter_mono (ae_mono Measure.restrict_le_self)
  have hs := hc₂ v f β hsource k h hh2 (fun t => ζ (t - a)) hχ hχpos hroomh
  have he := integral_energy_le_of_coercivity hab μ rfl F hFm hCF B v ℓ β w hmass hwderiv
    hpairF L hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζb hEI hlam hcoercF hmassbound hs
  let A := (K:ℝ) * (∫ t, ‖v t‖^2 ∂μ)
  let U := ∫ t, ζ (t - a) * ‖v t‖^2 ∂μ
  let P := ∫ t, ζ (t - a) * (∫ z in Ω, (f (t,z))^2) ∂μ
  have hA : 0 ≤ A := mul_nonneg K.coe_nonneg (integral_nonneg fun _ => sq_nonneg _)
  have hU : 0 ≤ U := integral_nonneg_of_ae (hχpos.mono fun t ht => mul_nonneg ht (sq_nonneg _))
  have hP : 0 ≤ P := integral_nonneg_of_ae
    (hχpos.mono fun t ht => mul_nonneg ht (integral_nonneg fun _ => sq_nonneg _))
  have hb0 := mul_le_mul_of_nonneg_right (le_max_left (3/2*C₁) (max (C₀+Cr) Cf)) hA
  have hb1 := mul_le_mul_of_nonneg_right
    ((le_max_left (C₀+Cr) Cf).trans (le_max_right (3/2*C₁) (max (C₀+Cr) Cf))) hU
  have hb2 := mul_le_mul_of_nonneg_right
    ((le_max_right (C₀+Cr) Cf).trans (le_max_right (3/2*C₁) (max (C₀+Cr) Cf))) hP
  apply he.trans
  dsimp only [C, A, U, P, Cr, Cf] at hb0 hb1 hb2 ⊢
  have hx := add_le_add (add_le_add hb0 hb1) hb2
  nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 / lam by positivity)]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergTimeEnergy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergInteriorTime.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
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

theorem exists_local_dirichlet_nirenberg_integral_Icc_bound
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, densityOnEuclid q α z *
      φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc a b, ∀ y ∈ Ω, ∀ ξ : Fin (Module.finrank ℝ EuN) → ℝ,
      lam * ∑ i, (ξ i)^2 ≤ ∑ i, ∑ j, invGramOnEuclid (G.metric t) α i j y * ξ i * ξ j)
    {c d : ℝ} (hac : a < c) (hdb : d < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (v : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)))
        (f : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
        (ℓ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 (volume.restrict (Icc a b)))
        (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a)),
      (∀ᵐ s ∂timeMeasure (b - a), ∀ z,
        w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s))) (H1ComplDirichletToLp q z)) →
      (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) →
      (∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
        (∫ t in Icc a b, ℓ t (z t)) = (∫ t in Icc a b, β t (z t)) -
          ∫ t in Icc a b, (∑ i, ∑ j, ∫ y in Ω,
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
              (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
              dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y)) →
      (∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
        (∫ t in Icc a b, β t (z t)) = ∫ t in Icc a b, (∫ y in Ω,
          f (t,y) * H1ComplDirichletToLp q (z t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y)))) →
      ∀ k h, |h| ≤ δ →
        (∫ t in Icc c d, (∑ i, ∫ z, (η z * Sobolev.diffQuot k h
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2)
            ∂volume.restrict (Icc a b)) ≤
          C * ((∫ t in Icc a b, ‖v t‖^2) +
            (∫ t in Icc a b, (∫ z in Ω, (f (t,z))^2))) := by
  obtain ⟨δ, hδ, C, hC, hroom, henergy⟩ :=
    exists_local_dirichlet_nirenberg_time_energy_bound hG hab hreg q α hΩ hΩc hΩs
      φ hφ hη hηc hηs hηb hlam hcoer
  obtain ⟨ζ, K, hζsmooth, hζc, hζpos, hζle, hζlip, hζ0, hζT, hζone⟩ :=
    Energy.exists_smooth_timeCutoff_eq_one_on_Icc
      (show 0 < c - a by linarith) (show d - a < b - a by linarith)
  have hζ : MemLp ζ ∞ volume := hζsmooth.continuous.memLp_of_hasCompactSupport hζc
  refine ⟨δ, hδ, C * ((K : ℝ) + 1), by positivity, hroom, ?_⟩
  intro v f ℓ β w hwmass hwderiv hpair hsource k h hh
  let μ := volume.restrict (Icc a b)
  let E := fun t => ∑ i, ∫ z, (η z * Sobolev.diffQuot k h
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2
  have hEI : Integrable E μ := by
    apply integrable_finsetSum _
    intro i _
    exact Sobolev.integrable_integral_sq_cutoff_diffQuot_comp hΩ.measurableSet
      (hη.continuous.memLp_of_hasCompactSupport hηc) k h
      ((Metric.cthickening_mono hh _).trans hroom)
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i) (Lp.memLp v)
  have hEpos (t) : 0 ≤ E t :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hχ : MemLp (fun t => ζ (t - a)) ∞ μ := (hζ.comp_measurePreserving hshift).restrict _
  have hχone (t : ℝ) (ht : t ∈ Icc c d) : ζ (t - a) = 1 :=
    hζone (t - a) ⟨sub_le_sub_right ht.1 a, sub_le_sub_right ht.2 a⟩
  have hinner := Energy.integral_Icc_le_integral_mul_cutoff hEI hEpos hχ
    (fun t => hζpos (t - a)) hχone
  have he := henergy v f ℓ β w hwmass hwderiv hpair hsource k h hh ζ K
    (hζsmooth.of_le (by simp)) hζ (Eventually.of_forall hζpos) hζlip hζ0 hζT
  have hU := (Lp.memLp v).norm.integrable_sq
  have hP := (Lp.memLp f).integrable_sq.integral_prod_left
  have hUle : (∫ t, ζ (t - a) * ‖v t‖^2 ∂μ) ≤ ∫ t, ‖v t‖^2 ∂μ := by
    apply integral_mono_ae (hU.mul_of_top_right hχ) hU
    exact Eventually.of_forall fun t => mul_le_of_le_one_left (sq_nonneg _) (hζle (t - a))
  have hPle : (∫ t, ζ (t - a) * (∫ z in Ω, (f (t,z))^2) ∂μ) ≤
      ∫ t, (∫ z in Ω, (f (t,z))^2) ∂μ := by
    apply integral_mono_ae (hP.mul_of_top_right hχ) hP
    exact Eventually.of_forall fun t => mul_le_of_le_one_left
      (integral_nonneg fun _ => sq_nonneg _) (hζle (t - a))
  have hPpos : 0 ≤ ∫ t, (∫ z in Ω, (f (t,z))^2) ∂μ :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  apply hinner.trans (he.trans ?_)
  have hu := mul_le_mul_of_nonneg_left hUle hC
  have hp := mul_le_mul_of_nonneg_left hPle hC
  have hkp := mul_nonneg hC (mul_nonneg K.coe_nonneg hPpos)
  change C * ((K : ℝ) * (∫ t, ‖v t‖^2 ∂μ) +
      (∫ t, ζ (t - a) * ‖v t‖^2 ∂μ) +
      (∫ t, ζ (t - a) * (∫ z in Ω, (f (t,z))^2) ∂μ)) ≤
    C * ((K : ℝ) + 1) * ((∫ t, ‖v t‖^2 ∂μ) +
      (∫ t, (∫ z in Ω, (f (t,z))^2) ∂μ))
  nlinarith only [hu, hp, hkp]


end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalNirenbergInteriorTime.lean ======
