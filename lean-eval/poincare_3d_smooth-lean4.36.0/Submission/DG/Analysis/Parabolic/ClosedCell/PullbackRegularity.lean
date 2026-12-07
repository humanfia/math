-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Handle/ClosedCell/ChartNeighborhood.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/TimeDerivatives.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/AffineTransport.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/AffineLpTransport.lean, DifferentialGeometry/Analysis/Parabolic/ClosedCell/WeakEquation.lean, DifferentialGeometry/Analysis/Parabolic/ClosedCell/TimeDerivatives.lean, DifferentialGeometry/Analysis/Parabolic/ClosedCell/SmoothRegularity.lean, DifferentialGeometry/Analysis/Parabolic/ClosedCell/LipschitzRegularity.lean, DifferentialGeometry/Analysis/Parabolic/ClosedCell/PullbackRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Basic
import Submission.DG.Analysis.Elliptic.MetricExtension.ClosedCellAffineDensity
import Submission.DG.Analysis.Parabolic.Dirichlet.WeakDensity.SpatialTimeDerivatives
import Submission.DG.Analysis.Sobolev.Euclidean.WeakPartialTree.WeightedTimeDerivatives
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Submission.DG.Analysis.Integration.Measure.Affine
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Analysis.Sobolev.Euclidean.SpacetimeRegularity
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.SpatialLp

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Handle/ClosedCell/ChartNeighborhood.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold

namespace DifferentialGeometry.Topology.Handle

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

theorem closedCell_extChartAt_target_eq_ball {m : ℕ}
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) :
    (extChartAt (𝓡∂ (m + 1)) α).target =
      Metric.ball (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) 1 := by
  ext y
  simpa only [closedCellShiftSucc_eq_add, neg_one_smul, sub_eq_add_neg,
    Metric.mem_ball, dist_eq_norm] using
      mem_closedCell_extChartAt_target_iff_of_norm_lt_one α hα y

theorem affine_image_closedCell_extChartAt_target
    {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] F)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r) :
    (fun y : F => e c - r • e (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) + r • y) ''
        (e '' interior (extChartAt (𝓡∂ (m + 1)) α).target) =
      e '' Metric.ball c r := by
  rw [closedCell_extChartAt_target_eq_ball α hα, Metric.isOpen_ball.interior_eq]
  let v₀ := EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨c + r • (x - v₀), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hx' : ‖x - v₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm, v₀] using hx
      simpa only [mul_one] using mul_lt_mul_of_pos_left hx' hr
    · simp only [map_add, map_smul, map_sub, smul_sub]
      abel
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e (v₀ + r⁻¹ • (x - c)), ⟨v₀ + r⁻¹ • (x - c), ?_, rfl⟩, ?_⟩
    · change v₀ + r⁻¹ • (x - c) ∈ Metric.ball v₀ 1
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      have hx' : ‖x - c‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
      calc
        r⁻¹ * ‖x - c‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hx' (inv_pos.mpr hr)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · simp only [map_add, map_smul, map_sub, smul_add, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul, v₀]
      abel

end DifferentialGeometry.Topology.Handle
end
end
-- ====== end DifferentialGeometry/Topology/Handle/ClosedCell/ChartNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/TimeDerivatives.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.Euclidean
  (exists_lp_time_weak_derivative_trees_of_homogeneous_weighted_divergence_equation)

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_time_weak_partial_trees_of_homogeneous_weighted_weak_equation
    (m k : ℕ)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        ∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
    let ρ := fun q : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric q.1) α q.2
    let A := fun i j (q : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (G.metric q.1) α i j q.2
    ∃ X : Fin (k + 2) → ∀ j : ℕ,
        (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (X 0 0 e =ᵐ[ν] U) ∧
      (∀ i, X 0 1 (Fin.cons i e) =ᵐ[ν] K i) ∧
      (∀ j r, r < m + 2 * (k + 1 - j.val) → ∀ β i,
        ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv i
          (fun x => X j (r + 1) (Fin.cons i β) (t, x)) (fun x => X j r β (t, x)) Ω₀) ∧
      (X 1 0 e =ᵐ[ν] fun q => (ρ q)⁻¹ *
        ((∑ i, ∑ j, (A i j q * X 0 2 (Fin.cons j (Fin.cons i e)) q +
          fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
            X 0 1 (Fin.cons i e) q)) - fderiv ℝ ρ q (1, 0) * X 0 0 e q)) ∧
      ∀ j : Fin (k + 1), ∀ r, r ≤ m + 2 * (k - j.val) →
        ∀ β (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
        (∫ q, X j.castSucc r β q * fderiv ℝ φ q (1, 0) ∂ν) =
          -∫ q, X j.succ r β q * φ q ∂ν := by
  intro ν e ρ A
  classical
  let ν₀ := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
  let F : Lp ℝ 2 ν₀ := 0
  let FTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀ :=
    fun _ _ => F
  have hFzero : F =ᵐ[ν₀] fun _ => (0 : ℝ) := Lp.coeFn_zero ℝ 2 ν₀
  have hFweak (j : ℕ) (_hj : j < m + 2 * k) (β : Fin j → Fin (Module.finrank ℝ EuN))
      (i : Fin (Module.finrank ℝ EuN)) : ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => FTree (j + 1) (Fin.cons i β) (t, x)) (fun x => FTree j β (t, x)) Ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hFzero] with t ht
    have hzero : DeGiorgi.HasWeakPartialDeriv i (fun _ => 0) (fun _ => 0) Ω := by
      intro φ _ _ _
      simp only [zero_mul, integral_zero, neg_zero]
    exact hzero.congr_ae (Filter.EventuallyEq.symm ht) (Filter.EventuallyEq.symm ht)
  have hweakF (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) - ∫ p, F p * φ p ∂ν₀ := by
    have hz : (∫ p, F p * φ p ∂ν₀) = 0 := by
      calc
        _ = ∫ p, (0 : ℝ) ∂ν₀ := by
          apply integral_congr_ae
          filter_upwards [hFzero] with p hp
          rw [hp, zero_mul]
        _ = 0 := integral_zero _ _
    simpa only [hz, sub_zero] using hweak φ hφ hφc hφs
  obtain ⟨V, R, hVzero, hVone, hVweak, hRweak, hRformula, htime⟩ :=
    exists_local_lp_spatial_time_weak_partial_trees_of_weighted_weak_equation
      (m + 2 * k) hG hab hreg α hΩ hΩc hΩs U F K hspatial hweakF FTree rfl hFweak
      hac hdb hΩ₀ hΩ₀Ω
  have hI : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hΩsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hν : ν ≤ ν₀ := Measure.prod_mono (Measure.restrict_mono hI le_rfl)
    (Measure.restrict_mono hΩsub le_rfl)
  have hFzero₀ : F =ᵐ[ν] fun _ => (0 : ℝ) := hFzero.filter_mono (ae_mono hν)
  have hRformulaV : R 0 e =ᵐ[ν] fun q => (ρ q)⁻¹ *
      ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
          V 1 (Fin.cons i e) q)) - fderiv ℝ ρ q (1, 0) * V 0 e q) := by
    filter_upwards [hRformula, hVzero, ae_all_iff.mpr hVone, hFzero₀] with q hq hu hk hf
    simpa only [← hu, ← hk, hf, add_zero] using hq
  let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α := image_mono interior_subset
  have hAsmooth (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α Subset.rfl i j
  have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (prod_mono Subset.rfl hOt)
  have hρne (q : ℝ × EuStd) (hq : q ∈ D.regular ×ˢ O) : ρ q ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos (G.metric q.1) α (hOt hq.2)).ne'
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  obtain ⟨X, hXzero, hXone, hXweak, hXtime⟩ :=
    exists_lp_time_weak_derivative_trees_of_homogeneous_weighted_divergence_equation
      (by norm_num) D.regular_isOpen (hI.trans hreg) hO hΩ₀ hΩ₀c hΩ₀s m k
      ρ A hρsmooth hρne hAsmooth V R
      (fun j hj => hVweak j (by omega)) hRweak (htime 0 (by omega) e) hRformulaV
  refine ⟨X, ?_, ?_, hXweak, ?_, hXtime⟩
  · simpa only [hXzero] using hVzero
  · simpa only [hXzero] using hVone
  · simpa only [hXzero, hXone] using hRformulaV

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/TimeDerivatives.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/AffineTransport.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Calculus

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

theorem weighted_weak_equation_comp_add_smul
    (μ : Measure ℝ) [SFinite μ] (J : Set ℝ) (Ω : Set V)
    (ρ U F : ℝ × V → ℝ) (A : Fin n → Fin n → ℝ × V → ℝ)
    (K : Fin n → ℝ × V → ℝ)
    (hweak : ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, A i j p * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂μ.prod (volume.restrict Ω))
    (b : V) {r : ℝ} (hr : r ≠ 0) :
    let S : ℝ × V → ℝ × V := fun p => (p.1, b + r • p.2)
    let δ := |r ^ n|
    ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ J ×ˢ ((fun x => b + r • x) ⁻¹' Ω) →
      (∫ p, (δ * ρ (S p)) * U (S p) * fderiv ℝ φ p (1, 0)
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        (∑ j, ∫ p, (∑ i, (δ / r ^ 2 * A i j (S p)) * (r * K i (S p))) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) -
        ∫ p, (δ * F (S p)) * φ p
          ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω)) := by
  intro S δ φ hφ hφc hφs
  let ψ : ℝ × V → ℝ := fun p => φ (p.1, r⁻¹ • (p.2 - b))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_comp_spatial_affine_inverse b r hφ
  have hψc : HasCompactSupport ψ :=
    hasCompactSupport_comp_spatial_affine_inverse b hr hφc
  have hψs : tsupport ψ ⊆ J ×ˢ Ω :=
    tsupport_comp_spatial_affine_inverse_subset_of_preimage b hr hφs
  have hvalue (p : ℝ × V) : ψ (S p) = φ p := by
    simp only [ψ, S]
    congr 1
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  have htime (p : ℝ × V) :
      fderiv ℝ ψ (S p) (1, 0) = fderiv ℝ φ p (1, 0) :=
    fderiv_comp_spatial_affine_inverse_time_at_image b hr
      ((hφ.differentiable (by simp)) p)
  have hspace (j : Fin n) (p : ℝ × V) :
      fderiv ℝ ψ (S p) (0, EuclideanSpace.single j 1) =
        r⁻¹ * fderiv ℝ φ p (0, EuclideanSpace.single j 1) :=
    fderiv_comp_spatial_affine_inverse_spatial_at_image b hr
      ((hφ.differentiable (by simp)) p) (EuclideanSpace.single j 1)
  have hchange (f : ℝ × V → ℝ) :
      (∫ p, δ * f (S p)
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, f p ∂μ.prod (volume.restrict Ω) := by
    simpa only [S, δ, finrank_euclideanSpace_fin, smul_eq_mul] using
      integral_prod_abs_pow_smul_comp_add_smul μ volume f b hr Ω
  have hleft :
      (∫ p, (δ * ρ (S p)) * U (S p) * fderiv ℝ φ p (1, 0)
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, ρ p * U p * fderiv ℝ ψ p (1, 0) ∂μ.prod (volume.restrict Ω) := by
    rw [← hchange (fun p => ρ p * U p * fderiv ℝ ψ p (1, 0))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp only; rw [htime]; ring
  have hright (j : Fin n) :
      (∫ p, (∑ i, (δ / r ^ 2 * A i j (S p)) * (r * K i (S p))) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)
          ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, (∑ i, A i j p * K i p) *
          fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω) := by
    rw [← hchange (fun p => (∑ i, A i j p * K i p) *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1))]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [hspace]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr]
  have hforcing :
      (∫ p, (δ * F (S p)) * φ p
        ∂μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
        ∫ p, F p * ψ p ∂μ.prod (volume.restrict Ω) := by
    rw [← hchange (fun p => F p * ψ p)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp only; rw [hvalue]; ring
  rw [hleft, hforcing]
  simp only [hright]
  exact hweak ψ hψ hψc hψs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/AffineTransport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/AffineLpTransport.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

theorem exists_lp_weighted_weak_equation_comp_add_smul
    (μ : Measure ℝ) [SFinite μ] (J : Set ℝ) (Ω : Set V)
    (ρ : ℝ × V → ℝ) (A : Fin n → Fin n → ℝ × V → ℝ)
    {p : ℝ≥0∞} (U F : Lp ℝ p (μ.prod (volume.restrict Ω)))
    (K : Fin n → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∫ q, ρ q * U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ q, (∑ i, A i j q * K i q) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
        ∫ q, F q * φ q ∂μ.prod (volume.restrict Ω))
    (b : V) {r : ℝ} (hr : r ≠ 0) :
    let ν := μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))
    let S : ℝ × V → ℝ × V := fun q => (q.1, b + r • q.2)
    let δ := |r ^ n|
    ∃ Uh Fh : Lp ℝ p ν, ∃ Kh : Fin n → Lp ℝ p ν,
      (Uh =ᵐ[ν] fun q => U (S q)) ∧
      (Fh =ᵐ[ν] fun q => δ * F (S q)) ∧
      (∀ i, Kh i =ᵐ[ν] fun q => r * K i (S q)) ∧
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => Kh k (t, x)) (fun x => Uh (t, x))
        ((fun x => b + r • x) ⁻¹' Ω)) ∧
      ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ J ×ˢ ((fun x => b + r • x) ⁻¹' Ω) →
        (∫ q, (δ * ρ (S q)) * Uh q * fderiv ℝ φ q (1, 0) ∂ν) =
          (∑ j, ∫ q, (∑ i, (δ / r ^ 2 * A i j (S q)) * Kh i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ q, Fh q * φ q ∂ν := by
  intro ν S δ
  have hU : MemLp (fun q => U (S q)) p ν :=
    (Lp.memLp U).comp_prod_add_smul μ volume b hr
  have hF : MemLp (fun q => δ * F (S q)) p ν :=
    ((Lp.memLp F).comp_prod_add_smul μ volume b hr).const_mul δ
  have hK (i : Fin n) : MemLp (fun q => r * K i (S q)) p ν :=
    ((Lp.memLp (K i)).comp_prod_add_smul μ volume b hr).const_mul r
  let Uh := hU.toLp (fun q => U (S q))
  let Fh := hF.toLp (fun q => δ * F (S q))
  let Kh := fun i => (hK i).toLp (fun q => r * K i (S q))
  have hUh : Uh =ᵐ[ν] fun q => U (S q) := hU.coeFn_toLp
  have hFh : Fh =ᵐ[ν] fun q => δ * F (S q) := hF.coeFn_toLp
  have hKh (i : Fin n) : Kh i =ᵐ[ν] fun q => r * K i (S q) := (hK i).coeFn_toLp
  refine ⟨Uh, Fh, Kh, hUh, hFh, hKh, ?_, ?_⟩
  · intro k
    filter_upwards [hspatial k, Measure.ae_ae_of_ae_prod hUh,
      Measure.ae_ae_of_ae_prod (hKh k)] with t ht hUt hKt
    exact (ht.comp_add_smul b hr).congr_ae
      (Filter.EventuallyEq.symm hUt) (Filter.EventuallyEq.symm hKt)
  · intro φ hφ hφc hφs
    have hraw := weighted_weak_equation_comp_add_smul μ J Ω ρ U F A
      (fun i => K i) hweak b hr φ hφ hφc hφs
    calc
      _ = ∫ q, (δ * ρ (S q)) * U (S q) * fderiv ℝ φ q (1, 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hUh] with q hq
        rw [hq]
      _ = (∑ j, ∫ q, (∑ i, (δ / r ^ 2 * A i j (S q)) * (r * K i (S q))) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ q, (δ * F (S q)) * φ q ∂ν := hraw
      _ = _ := by
        apply congrArg₂ (fun x y : ℝ => x - y)
        · apply Finset.sum_congr rfl
          intro j _
          apply integral_congr_ae
          filter_upwards [ae_all_iff.mpr hKh] with q hq
          simp only [hq]
        · apply integral_congr_ae
          filter_upwards [hFh] with q hq
          rw [hq]

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/AffineLpTransport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ClosedCell/WeakEquation.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

theorem exists_closedCell_lp_weighted_weak_equation
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    (μ : Measure ℝ) [SFinite μ] (J : Set ℝ) (Ω : Set W) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    ((fun x => b + r • x) ⁻¹' Ω ⊆
      toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) →
    ∀ {p : ℝ≥0∞} (U F : Lp ℝ p (μ.prod (volume.restrict Ω)))
      (K : Fin (Module.finrank ℝ V) → Lp ℝ p (μ.prod (volume.restrict Ω))),
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => K k (t, x)) (fun x => U (t, x)) Ω) →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
          ∂μ.prod (volume.restrict Ω)) =
          (∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
          ∫ q, F q * φ q ∂μ.prod (volume.restrict Ω)) →
      let ν := μ.prod (volume.restrict ((fun x => b + r • x) ⁻¹' Ω))
      ∃ Uh Fh : Lp ℝ p ν, ∃ Kh : Fin (Module.finrank ℝ V) → Lp ℝ p ν,
        (Uh =ᵐ[ν] fun q => U (q.1, b + r • q.2)) ∧
        (Fh =ᵐ[ν] fun q => r ^ Module.finrank ℝ V * F (q.1, b + r • q.2)) ∧
        (∀ i, Kh i =ᵐ[ν] fun q => r * K i (q.1, b + r • q.2)) ∧
        (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
          (fun x => Kh k (t, x)) (fun x => Uh (t, x))
          ((fun x => b + r • x) ⁻¹' Ω)) ∧
        ∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ J ×ˢ ((fun x => b + r • x) ⁻¹' Ω) →
          (∫ q, MetricExtension.densityOnEuclid
              ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α q.2 *
            Uh q * fderiv ℝ φ q (1, 0) ∂ν) =
            (∑ j, ∫ q, (∑ i, MetricExtension.weightedInvGramOnEuclid
                ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α i j q.2 *
              Kh i q) * fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ q, Fh q * φ q ∂ν := by
  intro b Ψ Q hΩ p U F K hspatial hweak ν
  let ρ : ℝ × W → ℝ := fun q => Real.sqrt (Q q).det
  let A := fun i j (q : ℝ × W) => Real.sqrt (Q q).det * (Q q)⁻¹ i j
  let S : ℝ × W → ℝ × W := fun q => (q.1, b + r • q.2)
  let δ := |r ^ Module.finrank ℝ V|
  have hδ : δ = r ^ Module.finrank ℝ V := abs_of_pos (pow_pos hr _)
  obtain ⟨Uh, Fh, Kh, hU, hF, hK, hspatialH, hweakH⟩ :=
    exists_lp_weighted_weak_equation_comp_add_smul μ J Ω ρ A U F K
      hspatial hweak b hr.ne'
  refine ⟨Uh, Fh, Kh, hU, ?_, hK, hspatialH, ?_⟩
  · simpa only [abs_of_pos (pow_pos hr _)] using hF
  · intro φ hφ hφc hφs
    have hρ (q : ℝ × W) (hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω) :
        MetricExtension.densityOnEuclid
            ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α q.2 =
          δ * ρ (S q) := by
      rw [hδ]
      exact MetricExtension.densityOnEuclid_closedCellPullbackMetricFamily_affine
        D g Φ c hr hsource q.1 α hα (hΩ hq)
    have hA (q : ℝ × W) (hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω)
        (i j : Fin (Module.finrank ℝ V)) :
        MetricExtension.weightedInvGramOnEuclid
            ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α i j q.2 =
          (δ / r ^ 2) * A i j (S q) := by
      rw [hδ]
      exact MetricExtension.weightedInvGramOnEuclid_closedCellPullbackMetricFamily_affine
        D g Φ c hr hsource q.1 α hα (hΩ hq) i j
    have hzero (q : ℝ × W) (hq : q.2 ∉ (fun x => b + r • x) ⁻¹' Ω)
        (v : ℝ × W) : fderiv ℝ φ q v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x : ℝ × W => fderiv ℝ φ x v)
        (fun h => hq (hφs ((tsupport_fderiv_apply_subset ℝ v) h)).2)
    have hleft :
        (∫ q, MetricExtension.densityOnEuclid
            ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α q.2 *
          Uh q * fderiv ℝ φ q (1, 0) ∂ν) =
          ∫ q, (δ * ρ (S q)) * Uh q * fderiv ℝ φ q (1, 0) ∂ν := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      dsimp only
      by_cases hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω
      · rw [hρ q hq]
      · simp only [hzero q hq (1, 0), mul_zero]
    have hright (j : Fin (Module.finrank ℝ V)) :
        (∫ q, (∑ i, MetricExtension.weightedInvGramOnEuclid
            ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric q.1) α i j q.2 *
          Kh i q) * fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν) =
          ∫ q, (∑ i, (δ / r ^ 2 * A i j (S q)) * Kh i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      dsimp only
      by_cases hq : q.2 ∈ (fun x => b + r • x) ⁻¹' Ω
      · simp only [hA q hq]
      · simp only [hzero q hq (0, EuclideanSpace.single j 1), mul_zero]
    rw [hleft]
    simp only [hright]
    exact hweakH φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ClosedCell/WeakEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ClosedCell/TimeDerivatives.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

private local instance : MeasurableSpace W :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ V)) → ℝ)

theorem exists_closedCell_time_weak_partial_trees
    (k l : ℕ) (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (Ω : Set W) (hΩ : IsOpen Ω) :
    let z : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun y => Φ ((toEuclidean (E := V)).symm y)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    let Ωh := (fun x => z + r • x) ⁻¹' Ω
    IsCompact (closure Ωh) →
    closure Ωh ⊆ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target →
    ∀ (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (K : Fin (Module.finrank ℝ V) →
        Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω))),
      (∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv i
        (fun x => K i (t, x)) (fun x => U (t, x)) Ω) →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
          ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1)
              ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) →
      ∀ {a' b' : ℝ}, a < a' → b' < b → ∀ {Ω₀ : Set W},
        IsOpen Ω₀ → closure Ω₀ ⊆ Ωh →
        let ν := (volume.restrict (Icc a' b')).prod (volume.restrict Ω₀)
        let e : Fin 0 → Fin (Module.finrank ℝ V) := fun i => Fin.elim0 i
        ∃ X : Fin (l + 2) → ∀ n : ℕ,
            (Fin n → Fin (Module.finrank ℝ V)) → Lp ℝ 2 ν,
          (X 0 0 e =ᵐ[ν] fun q => U (q.1, z + r • q.2)) ∧
          (∀ i, X 0 1 (Fin.cons i e) =ᵐ[ν] fun q => r * K i (q.1, z + r • q.2)) ∧
          (∀ j n, n < k + 2 * (l + 1 - j.val) → ∀ β i,
            ∀ᵐ t ∂volume.restrict (Icc a' b'), DeGiorgi.HasWeakPartialDeriv i
              (fun x => X j (n + 1) (Fin.cons i β) (t, x)) (fun x => X j n β (t, x)) Ω₀) ∧
          (let G := closedCellPullbackMetricFamily D g Φ c hr hsource
           let ρ := fun q : ℝ × W => MetricExtension.densityOnEuclid (G.metric q.1) α q.2
           let A := fun i j (q : ℝ × W) =>
             MetricExtension.weightedInvGramOnEuclid (G.metric q.1) α i j q.2
           X 1 0 e =ᵐ[ν] fun q => (ρ q)⁻¹ *
             ((∑ i, ∑ j, (A i j q * X 0 2 (Fin.cons j (Fin.cons i e)) q +
               fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
                 X 0 1 (Fin.cons i e) q)) - fderiv ℝ ρ q (1, 0) * X 0 0 e q)) ∧
          ∀ j : Fin (l + 1), ∀ n, n ≤ k + 2 * (l - j.val) →
            ∀ β (φ : ℝ × W → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
            HasCompactSupport φ → tsupport φ ⊆ Ioo a' b' ×ˢ Ω₀ →
            (∫ q, X j.castSucc n β q * fderiv ℝ φ q (1, 0) ∂ν) =
              -∫ q, X j.succ n β q * φ q ∂ν := by
  intro z Ψ Q Ωh hΩhc hΩhs U K hspatial hweak a' b' haa hbb Ω₀ hΩ₀ hΩ₀Ω ν e
  classical
  let μ := volume.restrict (Icc a b)
  let νh := μ.prod (volume.restrict Ωh)
  let F : Lp ℝ 2 (μ.prod (volume.restrict Ω)) := 0
  have hFzero : F =ᵐ[μ.prod (volume.restrict Ω)] fun _ => (0 : ℝ) :=
    Lp.coeFn_zero ℝ 2 (μ.prod (volume.restrict Ω))
  have hweakF (φ : ℝ × W → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
        ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
          ∫ q, F q * φ q ∂μ.prod (volume.restrict Ω) := by
    have hz : (∫ q, F q * φ q ∂μ.prod (volume.restrict Ω)) = 0 := by
      calc
        _ = ∫ q, (0 : ℝ) ∂μ.prod (volume.restrict Ω) := by
          apply integral_congr_ae
          filter_upwards [hFzero] with q hq
          rw [hq, zero_mul]
        _ = 0 := integral_zero _ _
    simpa only [hz, sub_zero] using hweak φ hφ hφc hφs
  obtain ⟨Uh, Fh, Kh, hU, hF, hK, hspatialH, hweakH⟩ :=
    exists_closedCell_lp_weighted_weak_equation D g Φ c hr hsource α hα μ (Ioo a b) Ω
      (subset_closure.trans hΩhs) U F K hspatial hweakF
  have hFhzero : Fh =ᵐ[νh] fun _ => (0 : ℝ) := by
    have hmap := quasiMeasurePreserving_prod_add_smul_restrict μ volume z hr.ne' Ω
    filter_upwards [hF, MeasureTheory.QuasiMeasurePreserving.ae hmap hFzero] with q hq hz
    change Fh q = r ^ Module.finrank ℝ V * F (q.1, z + r • q.2) at hq
    rw [hz, mul_zero] at hq
    exact hq
  let G := closedCellPullbackMetricFamily D g Φ c hr hsource
  have hweakZero (φ : ℝ × W → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ωh) :
      (∫ q, MetricExtension.densityOnEuclid (G.metric q.1) α q.2 * Uh q *
        fderiv ℝ φ q (1, 0) ∂νh) =
        ∑ j, ∫ q, (∑ i, MetricExtension.weightedInvGramOnEuclid
          (G.metric q.1) α i j q.2 * Kh i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂νh := by
    have hz : (∫ q, Fh q * φ q ∂νh) = 0 := by
      calc
        _ = ∫ q, (0 : ℝ) ∂νh := by
          apply integral_congr_ae
          filter_upwards [hFhzero] with q hq
          rw [hq, zero_mul]
        _ = 0 := integral_zero _ _
    have h := hweakH φ hφ hφc hφs
    change (∫ q, MetricExtension.densityOnEuclid (G.metric q.1) α q.2 * Uh q *
      fderiv ℝ φ q (1, 0) ∂νh) =
        (∑ j, ∫ q, (∑ i, MetricExtension.weightedInvGramOnEuclid
          (G.metric q.1) α i j q.2 * Kh i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂νh) -
              ∫ q, Fh q * φ q ∂νh at h
    simpa only [hz, sub_zero] using h
  have hΩh : IsOpen Ωh := hΩ.preimage (by fun_prop)
  obtain ⟨X, hXzero, hXone, hXweak, hXformula, hXtime⟩ :=
    Dirichlet.exists_local_lp_time_weak_partial_trees_of_homogeneous_weighted_weak_equation
      k l (metricFamilySmoothOn_closedCellPullbackMetricFamily D g Φ c hr hsource hg)
      hab hreg α hΩh hΩhc hΩhs Uh Kh hspatialH hweakZero haa hbb hΩ₀ hΩ₀Ω
  have hν : ν ≤ νh := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc haa.le hbb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hΩ₀Ω) le_rfl)
  refine ⟨X, hXzero.trans (hU.filter_mono (ae_mono hν)), ?_,
    hXweak, hXformula, hXtime⟩
  intro i
  exact (hXone i).trans ((hK i).filter_mono (ae_mono hν))

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ClosedCell/TimeDerivatives.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ClosedCell/SmoothRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.Sobolev.Euclidean
  (contDiffOn_of_continuousOn_finite_time_weak_partial_trees)

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

private local instance : MeasurableSpace W :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ V)) → ℝ)

theorem contDiffOn_closedCell_of_continuousOn_weighted_weak_equation
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (Ω : Set W) (hΩ : IsOpen Ω) :
    let z : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun y => Φ ((toEuclidean (E := V)).symm y)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    let Ωh := (fun x => z + r • x) ⁻¹' Ω
    IsCompact (closure Ωh) →
    closure Ωh ⊆ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target →
    ∀ (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (K : Fin (Module.finrank ℝ V) →
        Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (u : ℝ × W → ℝ),
      (U =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u) →
      ContinuousOn u (Ioo a b ×ˢ Ω) →
      (∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv i
        (fun x => K i (t, x)) (fun x => U (t, x)) Ω) →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
          ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1)
              ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) →
      ∀ {a' b' : ℝ}, a < a' → b' < b → ∀ {Ω₀ : Set W},
        IsOpen Ω₀ → closure Ω₀ ⊆ Ωh →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × W => u (q.1, z + r • q.2))
          (Ioo a' b' ×ˢ Ω₀) := by
  intro z Ψ Q Ωh hΩhc hΩhs U K u hU hu hspatial hweak a' b' haa hbb Ω₀ hΩ₀ hΩ₀Ω
  let ν := (volume.restrict (Icc a' b')).prod (volume.restrict Ω₀)
  let νh := (volume.restrict (Icc a b)).prod (volume.restrict Ωh)
  have hν : ν ≤ νh := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc haa.le hbb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hΩ₀Ω) le_rfl)
  have hmap := quasiMeasurePreserving_prod_add_smul_restrict
    (volume.restrict (Icc a b)) volume z hr.ne' Ω
  have hUlocal : (fun q : ℝ × W => U (q.1, z + r • q.2)) =ᵐ[ν]
      fun q => u (q.1, z + r • q.2) :=
    (MeasureTheory.QuasiMeasurePreserving.ae hmap hU).filter_mono (ae_mono hν)
  have hulocal : ContinuousOn (fun q : ℝ × W => u (q.1, z + r • q.2))
      (Ioo a' b' ×ˢ Ω₀) := by
    apply hu.comp (by fun_prop)
    intro q hq
    exact ⟨⟨haa.trans hq.1.1, hq.1.2.trans hbb⟩, hΩ₀Ω (subset_closure hq.2)⟩
  rw [contDiffOn_infty]
  intro s
  let L := s + Module.finrank ℝ V + 2
  have hLs : (s : ℝ) + (Module.finrank ℝ V + 1 : ℝ) / 2 < L := by
    dsimp [L]
    push_cast
    have hn : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
    linarith
  obtain ⟨X, hXroot, _, hXspace, _, hXtime⟩ := exists_closedCell_time_weak_partial_trees
    L L D g hg Φ c hr hsource α hα hab hreg Ω hΩ hΩhc hΩhs U K hspatial hweak
    haa hbb hΩ₀ hΩ₀Ω
  let Y : Fin (L + 1) → ∀ n : ℕ, (Fin n → Fin (Module.finrank ℝ V)) → Lp ℝ 2 ν :=
    fun j => X j.castSucc
  apply contDiffOn_of_continuousOn_finite_time_weak_partial_trees
    hΩ₀ hLs (fun q => u (q.1, z + r • q.2)) hulocal Y
  · exact hXroot.trans hUlocal
  · intro j n hjn β i
    exact hXspace j.castSucc n (by dsimp [L] at *; omega) β i
  · intro j n hjn β φ hφ hφc hφs
    have h := hXtime j.castSucc n (by dsimp [L] at *; omega) β φ hφ hφc hφs
    simpa only [Y, Fin.castSucc_succ] using h

theorem contDiffOn_affineImage_of_continuousOn_weighted_weak_equation
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (Ω : Set W) (hΩ : IsOpen Ω) :
    let z : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun y => Φ ((toEuclidean (E := V)).symm y)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    let Ωh := (fun x => z + r • x) ⁻¹' Ω
    IsCompact (closure Ωh) →
    closure Ωh ⊆ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target →
    ∀ (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (K : Fin (Module.finrank ℝ V) →
        Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (u : ℝ × W → ℝ),
      (U =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u) →
      ContinuousOn u (Ioo a b ×ˢ Ω) →
      (∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv i
        (fun x => K i (t, x)) (fun x => U (t, x)) Ω) →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
          ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1)
              ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) →
      ∀ {a' b' : ℝ}, a < a' → b' < b → ∀ {Ω₀ : Set W},
        IsOpen Ω₀ → closure Ω₀ ⊆ Ωh →
        ContDiffOn ℝ (⊤ : ℕ∞) u
          (Ioo a' b' ×ˢ ((fun x : W => z + r • x) '' Ω₀)) := by
  intro z Ψ Q Ωh hΩhc hΩhs U K u hU hu hspatial hweak a' b' haa hbb Ω₀ hΩ₀ hΩ₀Ω
  have hs := contDiffOn_closedCell_of_continuousOn_weighted_weak_equation
    D g hg Φ c hr hsource α hα hab hreg Ω hΩ hΩhc hΩhs U K u hU hu hspatial hweak
    haa hbb hΩ₀ hΩ₀Ω
  let B : ℝ × W → ℝ × W := fun q => (q.1, r⁻¹ • (q.2 - z))
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := by fun_prop
  have hmaps : MapsTo B (Ioo a' b' ×ˢ ((fun x : W => z + r • x) '' Ω₀))
      (Ioo a' b' ×ˢ Ω₀) := by
    rintro q ⟨ht, x, hx, heq⟩
    refine ⟨ht, ?_⟩
    change r⁻¹ • (q.2 - z) ∈ Ω₀
    rw [← heq, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    exact hx
  have hcomp := hs.comp hB.contDiffOn hmaps
  have heq : (fun q : ℝ × W => u (q.1, z + r • q.2)) ∘ B = u := by
    funext q
    dsimp [B]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  rwa [heq] at hcomp

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ClosedCell/SmoothRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ClosedCell/LipschitzRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.Sobolev.Euclidean
  (exists_lp_spatial_weak_derivatives_of_locallyLipschitzOn)

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

private local instance : MeasurableSpace W :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ V)) → ℝ)

theorem contDiffOn_affineImage_of_locallyLipschitzOn_weighted_weak_equation
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (Ω : Set W) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) :
    let z : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun y => Φ ((toEuclidean (E := V)).symm y)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    let Ωh := (fun x => z + r • x) ⁻¹' Ω
    IsCompact (closure Ωh) →
    closure Ωh ⊆ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target →
    ∀ (u : ℝ × W → ℝ), LocallyLipschitzOn (Icc a b ×ˢ closure Ω) u →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * u q * fderiv ℝ φ q (1, 0)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
          ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) *
            fderiv ℝ (fun y => u (q.1, y)) q.2 (EuclideanSpace.single i 1)) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1)
              ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) →
      ∀ {a' b' : ℝ}, a < a' → b' < b → ∀ {Ω₀ : Set W},
        IsOpen Ω₀ → closure Ω₀ ⊆ Ωh →
        ContDiffOn ℝ (⊤ : ℕ∞) u
          (Ioo a' b' ×ˢ ((fun x : W => z + r • x) '' Ω₀)) := by
  intro z Ψ Q Ωh hΩhc hΩhs u hu hweak a' b' haa hbb Ω₀ hΩ₀ hΩ₀Ω
  let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
  obtain ⟨U, K, hU, hK, hspatial⟩ :=
    exists_lp_spatial_weak_derivatives_of_locallyLipschitzOn hΩ hΩc hu 2
  have hucont : ContinuousOn u (Ioo a b ×ˢ Ω) := hu.continuousOn.mono <|
    fun _ hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, subset_closure hq.2⟩
  have hweakLp (φ : ℝ × W → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0) ∂ν) =
        ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := by
    calc
      _ = ∫ q, Real.sqrt (Q q).det * u q * fderiv ℝ φ q (1, 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hU] with q hq
        rw [hq]
      _ = ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) *
          fderiv ℝ (fun y => u (q.1, y)) q.2 (EuclideanSpace.single i 1)) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := hweak φ hφ hφc hφs
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hK] with q hq
        simp only [hq]
  exact contDiffOn_affineImage_of_continuousOn_weighted_weak_equation
    D g hg Φ c hr hsource α hα hab hreg Ω hΩ hΩhc hΩhs U K u hU hucont
    hspatial hweakLp haa hbb hΩ₀ hΩ₀Ω

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ClosedCell/LipschitzRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ClosedCell/PullbackRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.Sobolev.Euclidean
  (exists_lp_spatial_weak_derivatives_of_locallyLipschitzOn)

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

private local instance : MeasurableSpace W :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ V)) → ℝ)

theorem contDiffOn_of_locallyLipschitzOn_pullback_metric_weak_equation
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (Ω : Set W) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩball : closure Ω ⊆ (toEuclidean (E := V)) '' Metric.ball c r) :
    let Ψ : W → M := fun y => Φ ((toEuclidean (E := V)).symm y)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    ∀ (u : ℝ × W → ℝ), LocallyLipschitzOn (Icc a b ×ˢ closure Ω) u →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * u q * fderiv ℝ φ q (1, 0)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
          ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) *
            fderiv ℝ (fun y => u (q.1, y)) q.2 (EuclideanSpace.single i 1)) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1)
              ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) →
      ∀ {a' b' : ℝ}, a < a' → b' < b → ∀ {Ω₀ : Set W},
        IsOpen Ω₀ → closure Ω₀ ⊆ Ω →
        ContDiffOn ℝ (⊤ : ℕ∞) u (Ioo a' b' ×ˢ Ω₀) := by
  intro Ψ Q u hu hweak a' b' haa hbb Ω₀ hΩ₀ hΩ₀Ω
  let α : ClosedCell (m + 1) := ⟨0, by simp⟩
  have hα : ‖α.val‖ < 1 := by simp [α]
  let z : W := (toEuclidean (E := V)) c -
    r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
  let A : W ≃ₜ W := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)
  have hcl (S : Set W) : closure (A ⁻¹' S) = A ⁻¹' closure S :=
    (A.preimage_closure S).symm
  have hcompact : IsCompact (closure (A ⁻¹' Ω)) := by
    rw [hcl]
    exact A.isCompact_preimage.mpr hΩc
  have htarget : closure (A ⁻¹' Ω) ⊆
      toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target := by
    intro y hy
    rw [hcl] at hy
    have hy' := hΩball hy
    have himage := affine_image_closedCell_extChartAt_target
      (toEuclidean (E := V)) α hα c hr
    change (fun y : W => A y) ''
      (toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) = _ at himage
    rw [← himage] at hy'
    rcases hy' with ⟨x, hx, hxy⟩
    rwa [A.injective hxy] at hx
  have hΩ₀A : IsOpen (A ⁻¹' Ω₀) := hΩ₀.preimage A.continuous
  have hΩ₀sub : closure (A ⁻¹' Ω₀) ⊆ A ⁻¹' Ω := by
    rw [hcl]
    exact preimage_mono hΩ₀Ω
  have hs := contDiffOn_affineImage_of_locallyLipschitzOn_weighted_weak_equation
    D g hg Φ c hr hsource α hα hab hreg Ω hΩ hΩc hcompact htarget u hu hweak
    haa hbb hΩ₀A hΩ₀sub
  have himage : (fun y : W => z + r • y) '' (A ⁻¹' Ω₀) = Ω₀ := by
    change A '' (A ⁻¹' Ω₀) = Ω₀
    exact A.surjective.image_preimage Ω₀
  change ContDiffOn ℝ (⊤ : ℕ∞) u
    (Ioo a' b' ×ˢ ((fun y : W => z + r • y) '' (A ⁻¹' Ω₀))) at hs
  rwa [himage] at hs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ClosedCell/PullbackRegularity.lean ======
