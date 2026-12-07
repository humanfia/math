-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalSecondDerivative.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalSecondDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Dirichlet.WeakEquationLocal
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletNirenbergSourceIntegral
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotientProductWeakLimitLocal
import Submission.DG.Analysis.Sobolev.Euclidean.SliceWkp
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalNirenbergInteriorTime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalSecondDerivative.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.Dirichlet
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

private theorem exists_ae_weak_partial_local_partial_of_diffQuot_bound
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (v : Lp (H1ComplDirichlet q) 2 μ)
    {η : EuStd → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1)
    {δ C : ℝ} (hδ : 0 < δ) (hroom : cthickening δ (tsupport η) ⊆ Ω)
    (hbound : ∀ k h, 0 < |h| → |h| ≤ δ →
      (∫ t, (∑ i, ∫ z, (η z * diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z) ^ 2) ∂μ) ≤ C)
    (i k : Fin (Module.finrank ℝ EuN)) :
    ∃ H : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀ := by
  let A := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i
  let w := dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i v
  obtain ⟨L, hL, hinverse⟩ :=
    exists_ae_hasWeakPartialDeriv_of_integral_sq_diffQuot_cutoff_le (μ := μ) hη hηc
  have hnorm : ∀ h : ℝ, 0 < |h| → |h| ≤ δ →
      (∫ t, (∫ z, (η z * diffQuot k h (fun y => w (t, y)) z) ^ 2) ∂μ) ≤ C := by
    intro h hhpos hh
    have hroomh : cthickening |h| (tsupport η) ⊆ Ω :=
      (cthickening_mono hh _).trans hroom
    have heq := integral_sq_cutoff_diffQuot_uncurry_compLpL hΩ.measurableSet A v η k h hroomh
    change (∫ t, (∫ z, (η z * diffQuot k h
      (fun y => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (A.compLpL 2 μ v) (t,y)) z) ^ 2) ∂μ) ≤ C
    rw [heq]
    have hηLp : MemLp η ∞ volume := hη.continuous.memLp_of_hasCompactSupport hηc
    have hI (j) : Integrable (fun t => ∫ z, (η z * diffQuot k h
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v t)) z) ^ 2) μ :=
      integrable_integral_sq_cutoff_diffQuot_comp hΩ.measurableSet hηLp k h hroomh
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j) (Lp.memLp v)
    apply le_trans ?_ (hbound k h hhpos hh)
    apply integral_mono (hI i) (integrable_finsetSum _ fun j _ => hI j)
    intro t
    let f := fun j => ∫ z, (η z * diffQuot k h
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v t)) z) ^ 2
    have hf : ∀ j ∈ Finset.univ, 0 ≤ f j := fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact Finset.single_le_sum hf (Finset.mem_univ i)
  obtain ⟨H, _, hweak⟩ := hinverse hΩ.measurableSet hΩ₀ hηone (Lp.memLp w) k hδ hroom hnorm
  refine ⟨H, ?_⟩
  have hsub : Ω₀ ⊆ Ω := by
    intro z hz
    apply hroom
    apply self_subset_cthickening
    exact subset_tsupport η (by change η z ≠ 0; rw [hηone z hz]; norm_num)
  filter_upwards [hweak, dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs μ i v]
    with t ht hwt
  have hsource := hwt.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  intro ψ hψ hψc hψs
  have he := ht ψ hψ hψc hψs
  have heq : (∫ z in Ω₀, w (t,z) * fderiv ℝ ψ z (EuclideanSpace.single k 1)) =
      ∫ z in Ω₀, dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) z *
        fderiv ℝ ψ z (EuclideanSpace.single k 1) := by
    apply integral_congr_ae
    exact hsource.mono fun z hz => congrArg (fun r => r * fderiv ℝ ψ z (EuclideanSpace.single k 1)) hz
  exact heq.symm.trans he

theorem exists_lp_second_weak_derivative_of_local_diffQuot_bound
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (v : Lp (H1ComplDirichlet q) 2 μ)
    {η : EuStd → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1)
    {δ C : ℝ} (hδ : 0 < δ) (hroom : cthickening δ (tsupport η) ⊆ Ω)
    (hbound : ∀ k h, 0 < |h| → |h| ≤ δ →
      (∫ t, (∑ i, ∫ z, (η z * diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z) ^ 2) ∂μ) ≤ C) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀) ∧
      ∀ᵐ t ∂μ, MemWkp 2 2
        (fun z => H1ComplDirichletToLp q (v t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ := by
  have hsecond (i k : Fin (Module.finrank ℝ EuN)) :=
    exists_ae_weak_partial_local_partial_of_diffQuot_bound q α hΩ hΩc hΩs
      v hη hηc hΩ₀ hηone hδ hroom hbound i k
  choose H hH using hsecond
  refine ⟨H, hH, ?_⟩
  have hsecond' := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hH i))
  have hHLp := ae_all_iff.mpr (fun i => ae_all_iff.mpr
    (fun k => (Lp.memLp (H i k)).prodMk_left (by norm_num)))
  filter_upwards [hsecond', hHLp] with t hwt hHt
  let g := fun i => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)
  have hsub : Ω₀ ⊆ Ω := by
    intro z hz
    apply hroom
    apply self_subset_cthickening
    exact subset_tsupport η (by change η z ≠ 0; rw [hηone z hz]; norm_num)
  apply memWkp_two_of_hasWeakPartialDeriv (by norm_num) hΩ₀
    ((memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs (v t)).memLp.mono_measure
      (Measure.restrict_mono hsub le_rfl)) (g := fun i z => g i z)
  · intro i
    exact ⟨(Lp.memLp (g i)).mono_measure (Measure.restrict_mono hsub le_rfl),
      fun k => ⟨fun z => H i k (t, z), hHt i k, hwt i k⟩⟩
  · intro i
    exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub
      (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t))


theorem exists_lp_second_weak_derivative_of_local_diffQuot_bound_restrict
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {μ : Measure ℝ} (S : Set ℝ) [IsLocallyFiniteMeasure (μ.restrict S)]
    (v : Lp (H1ComplDirichlet q) 2 μ)
    {η : EuStd → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1)
    {δ C : ℝ} (hδ : 0 < δ) (hroom : cthickening δ (tsupport η) ⊆ Ω)
    (hbound : ∀ k h, 0 < |h| → |h| ≤ δ →
      (∫ t, (∑ i, ∫ z, (η z * diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z) ^ 2) ∂μ.restrict S) ≤ C) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 ((μ.restrict S).prod (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂μ.restrict S, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀) ∧
      ∀ᵐ t ∂μ.restrict S, MemWkp 2 2
        (fun z => H1ComplDirichletToLp q (v t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ := by
  have hvS : MemLp (v : ℝ → H1ComplDirichlet q) 2 (μ.restrict S) :=
    (Lp.memLp v).mono_measure Measure.restrict_le_self
  let vS : Lp (H1ComplDirichlet q) 2 (μ.restrict S) := hvS.toLp v
  have hvSeq : (vS : ℝ → H1ComplDirichlet q) =ᵐ[μ.restrict S] v := hvS.coeFn_toLp
  have hboundS : ∀ k h, 0 < |h| → |h| ≤ δ →
      (∫ t, (∑ i, ∫ z, (η z * diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (vS t)) z) ^ 2)
        ∂μ.restrict S) ≤ C := by
    intro k h hhpos hh
    have heq : (∫ t, (∑ i, ∫ z, (η z * diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (vS t)) z) ^ 2)
        ∂μ.restrict S) =
        ∫ t, (∑ i, ∫ z, (η z * diffQuot k h
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z) ^ 2)
          ∂μ.restrict S := by
      apply integral_congr_ae
      filter_upwards [hvSeq] with t ht
      rw [ht]
    rw [heq]
    exact hbound k h hhpos hh
  obtain ⟨H, hH, hW⟩ := exists_lp_second_weak_derivative_of_local_diffQuot_bound
    q α hΩ hΩc hΩs vS hη hηc hΩ₀ hηone hδ hroom hboundS
  refine ⟨H, ?_, ?_⟩
  · intro i k
    filter_upwards [hH i k, hvSeq] with t ht hvt
    simpa only [hvt] using ht
  · filter_upwards [hW, hvSeq] with t ht hvt
    simpa only [hvt] using ht

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalSecondDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalSecondDerivative.lean ======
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

theorem exists_local_dirichlet_second_weak_derivative_of_timeH1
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
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    (v : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)))
    (f : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (ℓ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 (volume.restrict (Icc a b)))
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a))
    (hwmass : ∀ᵐ s ∂timeMeasure (b - a), ∀ z,
      w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s))) (H1ComplDirichletToLp q z))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
      (∫ t in Icc a b, ℓ t (z t)) = (∫ t in Icc a b, β t (z t)) -
        ∫ t in Icc a b, (∑ i, ∑ j, ∫ y in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
            (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y))
    (hsource : ∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
      (∫ t in Icc a b, β t (z t)) = ∫ t in Icc a b, (∫ y in Ω,
        f (t,y) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))))
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (((volume.restrict (Icc a b)).restrict (Icc c d)).prod (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        Sobolev.Euclidean.MemWkp 2 2
          (fun z => H1ComplDirichletToLp q (v t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ := by
  obtain ⟨δ, hδ, C, _, hroom, hbound⟩ :=
    exists_local_dirichlet_nirenberg_integral_Icc_bound hG hab hreg q α hΩ hΩc hΩs
      φ hφ hη hηc hηs hηb hlam hcoer hac hdb
  exact DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet.exists_lp_second_weak_derivative_of_local_diffQuot_bound_restrict q α hΩ hΩc hΩs
    (Icc c d) v (hη.of_le (by simp)) hηc hΩ₀ hηone hδ hroom
    (fun k h _ hh => hbound v f ℓ β w hwmass hwderiv hpair hsource k h hh)


omit [T2Space M] [CompactSpace M] in
private theorem exists_uniform_inv_gram_sum_lower_bound
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {K : Set EuStd} (hKc : IsCompact K)
    (hKs : K ⊆ chartTargetEuclid (I := I_hs) α) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ t ∈ J, ∀ y ∈ K,
      ∀ ξ : Fin (Module.finrank ℝ EuN) → ℝ,
        lam * ∑ i, (ξ i)^2 ≤ ∑ i, ∑ j, invGramOnEuclid (G.metric t) α i j y * ξ i * ξ j := by
  obtain ⟨lam, hlam, hcoer⟩ := exists_uniform_inv_gram_quadratic_lower_bound hG hJc hJ α hKc hKs
  refine ⟨lam, hlam, ?_⟩
  intro t ht y hy ξ
  have hb := hcoer t ht y hy (WithLp.toLp 2 ξ)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    PiLp.inner_apply, DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Real.inner_apply] at hb
  convert hb using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem exists_local_dirichlet_second_weak_derivative_of_timeH1_interior
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    (v : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)))
    (f : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (ℓ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 (volume.restrict (Icc a b)))
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a))
    (hwmass : ∀ᵐ s ∂timeMeasure (b - a), ∀ z,
      w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s))) (H1ComplDirichletToLp q z))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
      (∫ t in Icc a b, ℓ t (z t)) = (∫ t in Icc a b, β t (z t)) -
        ∫ t in Icc a b, (∑ i, ∑ j, ∫ y in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
            (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y))
    (hsource : ∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
      (∫ t in Icc a b, β t (z t)) = ∫ t in Icc a b, (∫ y in Ω,
        f (t,y) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))))
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (((volume.restrict (Icc a b)).restrict (Icc c d)).prod (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        Sobolev.Euclidean.MemWkp 2 2
          (fun z => H1ComplDirichletToLp q (v t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ := by
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨δ, η, _, _, hη, hηc, hηrange, hηone, hηs⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      hΩ₀c hΩ hΩ₀Ω
  have hηb : ∀ z, |η z| ≤ 1 := by
    intro z
    have hz := hηrange (mem_range_self z)
    exact (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
  let U := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hU : IsOpen U := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  obtain ⟨φ, _, hφ0⟩ := DifferentialGeometry.Analysis.Sobolev.Chart.exists_smoothMap_mul_chartDensity_eq_one
    q α hU (Subset.rfl : U ⊆ U) hΩc hΩs
  have hφ : ∀ z ∈ Ω, densityOnEuclid q α z *
      φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1 := by
    intro z hz
    exact hφ0 z (subset_closure hz)
  obtain ⟨lam, hlam, hcoer⟩ := exists_uniform_inv_gram_sum_lower_bound
    hG isCompact_Icc hreg α hΩc (hΩs.trans (image_mono interior_subset))
  exact exists_local_dirichlet_second_weak_derivative_of_timeH1
    hG hab hreg q α hΩ hΩc hΩs φ hφ hη hηc hηs hηb hlam (fun t ht y hy => hcoer t ht y (subset_closure hy)) hac hdb
    v f ℓ β w hwmass hwderiv hpair hsource hΩ₀
    (fun z hz => hηone z (Metric.self_subset_cthickening (closure Ω₀) (subset_closure hz)))

theorem exists_local_dirichlet_second_weak_derivative_of_timeH1_of_measure_eq_volume
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {μ : Measure ℝ} (hμ : μ = volume.restrict (Icc a b))
    (v : Lp (H1ComplDirichlet q) 2 μ)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (ℓ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a))
    (hwmass : ∀ᵐ s ∂timeMeasure (b - a), ∀ z,
      w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s)))
        (H1ComplDirichletToLp q z))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, (∑ i, ∑ j, ∫ y in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
            (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y) ∂μ)
    (hsource : ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω,
        f (t, y) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (((volume.restrict (Icc a b)).restrict (Icc c d)).prod
          (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        Sobolev.Euclidean.MemWkp 2 2
          (fun z => H1ComplDirichletToLp q (v t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ := by
  cases hμ
  exact exists_local_dirichlet_second_weak_derivative_of_timeH1_interior
    hG hab hreg q α hΩ hΩc hΩs hac hdb v f ℓ β w hwmass hwderiv hpair hsource
      hΩ₀ hΩ₀Ω

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/LocalSecondDerivative.lean ======
