-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannLine.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Support/DistanceEikonal.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Support/LineSupportRiccati.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Support/HessianEnergyDecay.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Support/HorosphereHessianZero.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannAffinity.lean, DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Busemann.Ray.CorayGradient
import Submission.DG.Geometry.Comparison.Busemann.Support.LineDistanceSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Submission.DG.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Analysis.Elliptic.Lichnerowicz
import Submission.DG.Geometry.Comparison.Busemann.Support.HorosphereHessianLimit
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Comparison.Busemann.Support.ApproximateSupportConvexity
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Submission.DG.Geometry.Exponential.DiagonalExponential.FixedBasePartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannLine.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Topology

private theorem positive_ray_isometry {X : Type*} [MetricSpace X]
    {γ : ℝ → X} (hγ : Isometry γ) : Isometry (fun t : ℝ≥0 => γ t) := by
  apply Isometry.of_dist_eq
  intro s t
  exact hγ.dist_eq s t

private theorem negative_ray_isometry {X : Type*} [MetricSpace X]
    {γ : ℝ → X} (hγ : Isometry γ) : Isometry (fun t : ℝ≥0 => γ (-(t : ℝ))) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [hγ.dist_eq, dist_neg_neg]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem existsUnique_calibrated_intrinsic_ray
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) (busemann c) p) :
    ∃! u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → busemann c (intrinsicGeodesic (I := I) g hEnorm p u t) =
        busemann c p + t := by
  obtain ⟨u, hu, hi, hcal⟩ := exists_calibrated_intrinsic_ray (I := I) g hEnorm c hc p
  refine ⟨u, ⟨hu, hi, hcal⟩, ?_⟩
  intro v hv
  have hgu := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I) g hEnorm
    c hc p hb u hu hi hcal
  have hgv := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I) g hEnorm
    c hc p hb v hv.1 hv.2.1 hv.2.2
  exact hgv.symm.trans hgu

variable [PreconnectedSpace M]

theorem opposite_busemann_unique_corays
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) :
    (∃! u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → busemann (fun s : ℝ≥0 => γ s)
        (intrinsicGeodesic (I := I) g hEnorm p u t) =
          busemann (fun s : ℝ≥0 => γ s) p + t) ∧
    (∃! u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → busemann (fun s : ℝ≥0 => γ (-(s : ℝ)))
        (intrinsicGeodesic (I := I) g hEnorm p u t) =
          busemann (fun s : ℝ≥0 => γ (-(s : ℝ))) p + t) := by
  have hd := opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ
  exact ⟨existsUnique_calibrated_intrinsic_ray (I := I) g hEnorm
      (fun t : ℝ≥0 => γ t) (positive_ray_isometry hγ) p (hd.1 p),
    existsUnique_calibrated_intrinsic_ray (I := I) g hEnorm
      (fun t : ℝ≥0 => γ (-(t : ℝ))) (negative_ray_isometry hγ) p (hd.2 p)⟩

theorem opposite_busemann_gradient_line
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) :
    let b := busemann (fun t : ℝ≥0 => γ t)
    let eta := intrinsicGeodesic (I := I) g hEnorm p (gradientFun (I := I) g b p)
    Isometry eta ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ eta ∧ IsGeodesic (I := I) g eta ∧
      eta 0 = p ∧ ∀ t : ℝ, b (eta t) = b p + t := by
  let cp : ℝ≥0 → M := fun t => γ t
  let cn : ℝ≥0 → M := fun t => γ (-(t : ℝ))
  have hp : Isometry cp := positive_ray_isometry hγ
  have hn : Isometry cn := negative_ray_isometry hγ
  let u : TangentSpace I p := gradientFun (I := I) g (busemann cp) p
  let eta : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u
  have hd := opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ
  obtain ⟨vp, hvp, hip, hcap⟩ := exists_calibrated_intrinsic_ray (I := I) g hEnorm cp hp p
  obtain ⟨vn, hvn, hin, hcan⟩ := exists_calibrated_intrinsic_ray (I := I) g hEnorm cn hn p
  have hgp : u = vp := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I)
    g hEnorm cp hp p (hd.1 p) vp hvp hip hcap
  have hgn : vn = -u := by
    have h := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I)
      g hEnorm cn hn p (hd.2 p) vn hvn hin hcan
    exact h.symm.trans (opposite_busemann_gradient_neg (I := I) g hEnorm hRic hγ p)
  have hu : g.inner p u u = 1 := by rw [hgp, hvp]
  have hcal (t : ℝ) : busemann cp (eta t) = busemann cp p + t := by
    by_cases ht : 0 ≤ t
    · change busemann cp (intrinsicGeodesic (I := I) g hEnorm p u t) = busemann cp p + t
      rw [hgp]
      exact hcap t ht
    · have hnt : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      have hreverse : intrinsicGeodesic (I := I) g hEnorm p vn (-t) = eta t := by
        rw [hgn]
        have h := intrinsicGeo_smul_apply (I := I) g hEnorm p u (-1) (-t)
        simpa only [neg_one_smul, neg_mul, one_mul, neg_neg] using h
      have hminus := hcan (-t) hnt
      rw [hreverse] at hminus
      have hsumt := opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ (eta t)
      have hsump := opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ p
      change busemann cp (eta t) + busemann cn (eta t) = 0 at hsumt
      change busemann cp p + busemann cn p = 0 at hsump
      linarith
  have hiso : Isometry eta := by
    have hetaLip := lipschitzWith_one_intrinsicGeodesic (I := I) g hEnorm p u hu
    apply Isometry.of_dist_eq
    intro s t
    apply le_antisymm
    · simpa only [NNReal.coe_one, one_mul] using hetaLip.dist_le_mul s t
    · have h := (lipschitzWith_busemann hp).dist_le_mul (eta s) (eta t)
      rw [NNReal.coe_one, one_mul, hcal, hcal, Real.dist_eq] at h
      have hsub : busemann cp p + s - (busemann cp p + t) = s - t := by ring
      rw [hsub] at h
      exact h
  exact ⟨hiso, intrinsicGeodesic_contMDiff (I := I) g hEnorm p u,
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u,
    intrinsicGeodesic_zero (I := I) g hEnorm p u, hcal⟩

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannLine.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Support/DistanceEikonal.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem riemannian_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

private theorem gradient_dist_of_minimizing_exp
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (v : TangentSpace I q) (hv : 0 < g.inner q v v)
    (hmin : Real.sqrt (g.inner q v v) =
      dist q (intrinsicGeodesic (I := I) g hEnorm q v 1))
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => dist q y)
      (intrinsicGeodesic (I := I) g hEnorm q v 1)) :
    gradientFun (I := I) g (fun y => dist q y)
        (intrinsicGeodesic (I := I) g hEnorm q v 1) =
      (Real.sqrt (g.inner q v v))⁻¹ •
        curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1 := by
  obtain ⟨rho, hrho, hcontact, hbound, hgrad⟩ :=
    smooth_distance_upper_support_of_minimizing_exp (I := I) g hEnorm q v hv
      (by simpa only [riemannian_toReal_eq_dist (I := I)] using hmin)
  have heq := gradientFun_eq_of_differentiable_lower_support (I := I) g
    (hrho.mdifferentiableAt (by simp)) hd
    (hmin.symm.trans hcontact.symm)
    (by simpa only [riemannian_toReal_eq_dist (I := I)] using hbound)
  exact heq.symm.trans hgrad

theorem gradient_dist_normSq_eq_one
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q x : M) (hqx : q ≠ x)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => dist q y) x) :
    g.inner x (gradientFun (I := I) g (fun y => dist q y) x)
      (gradientFun (I := I) g (fun y => dist q y) x) = 1 := by
  have hfin : riemannianEDist I q x ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top q x
  obtain ⟨v, hexp, hlen⟩ :=
    hopf_rinow_expMapIntrinsic_surjective_minimizing_of_ne_top (I := I) g hEnorm q x hfin
  rw [riemannian_toReal_eq_dist (I := I)] at hlen
  have hv : 0 < g.inner q v v := Real.sqrt_pos.mp (hlen.symm ▸ dist_pos.mpr hqx)
  have hend : intrinsicGeodesic (I := I) g hEnorm q v 1 = x := hexp
  have hmin : Real.sqrt (g.inner q v v) =
      dist q (intrinsicGeodesic (I := I) g hEnorm q v 1) := by
    rw [hend]
    exact hlen
  rw [← hend] at hd ⊢
  rw [gradient_dist_of_minimizing_exp (I := I) g hEnorm q v hv hmin hd,
    gInner_smul_self (I := I) g]
  have hspeed : g.inner (intrinsicGeodesic (I := I) g hEnorm q v 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1) =
        g.inner q v v := intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q v 1
  rw [hspeed]
  simp only [inv_pow, Real.sq_sqrt hv.le]
  exact inv_mul_cancel₀ hv.ne'

theorem gradient_const_sub_dist_normSq_eq_one
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (a : ℝ) (q x : M) (hxq : x ≠ q)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => dist y q) x) :
    g.inner x (gradientFun (I := I) g (fun y => a - dist y q) x)
      (gradientFun (I := I) g (fun y => a - dist y q) x) = 1 := by
  rw [gradientFun_sub (I := I) g mdifferentiableAt_const hd, gradientFun_const, zero_sub]
  simp only [map_neg, neg_apply, neg_neg]
  have h := gradient_dist_normSq_eq_one (I := I) g hEnorm q x hxq.symm
    (by simpa only [dist_comm] using hd)
  simpa only [dist_comm] using h

theorem exists_open_lineDistanceSupport_eikonal
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (s R : ℝ) (hR : s < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    ∃ U : Set M, IsOpen U ∧ eta s ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (lineDistanceSupport eta R) U ∧
      ∀ x ∈ U, g.inner x (gradientFun (I := I) g (lineDistanceSupport eta R) x)
        (gradientFun (I := I) g (lineDistanceSupport eta R) x) = 1 := by
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
    g hEnorm p u hu hiso s R hR
  have hne : eta s ≠ eta R := fun h => (ne_of_lt hR) (hiso.injective h)
  refine ⟨U \ {eta R}, hU.sdiff isClosed_singleton, ⟨hx, hne⟩,
    hf.mono sdiff_subset, ?_⟩
  intro x hx
  have hphi := (hf x hx.1).mdifferentiableWithinAt (by simp)
  have hphiAt : MDifferentiableAt I 𝓘(ℝ, ℝ) (lineDistanceSupport eta R) x :=
    hphi.mdifferentiableAt (hU.mem_nhds hx.1)
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => dist y (eta R)) x := by
    have ht := (mdifferentiableAt_const (c := R)).sub hphiAt
    change MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => R - lineDistanceSupport eta R y) x at ht
    have heq : (fun y => R - lineDistanceSupport eta R y) = fun y => dist y (eta R) := by
      funext y
      dsimp only [lineDistanceSupport]
      ring
    rwa [heq] at ht
  exact gradient_const_sub_dist_normSq_eq_one (I := I) g hEnorm R (eta R) x hx.2 hd

theorem gradient_lineDistanceSupport_on_line
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (s R : ℝ) (hR : s < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    gradientFun (I := I) g (lineDistanceSupport eta R) (eta s) =
      curveVelocity (I := I) eta s := by
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  have hcont : (fun t => eta (t + s)) = intrinsicGeodesic (I := I) g hEnorm
      (eta s) (curveVelocity (I := I) eta s) := by
    with_unfolding_all exact intrinsicGeodesic_continuation (I := I) g hEnorm p u s
  have hshift : Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm
      (eta s) (curveVelocity (I := I) eta s) (t : ℝ)) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [← hcont]
    change dist (eta ((a : ℝ) + s)) (eta ((b : ℝ) + s)) = dist a b
    rw [hiso.dist_eq, dist_add_right]
    rfl
  have hv : g.inner (eta s) (curveVelocity (I := I) eta s)
      (curveVelocity (I := I) eta s) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u s).trans hu
  have hend : intrinsicGeodesic (I := I) g hEnorm (eta s)
      (curveVelocity (I := I) eta s) (R - s) = eta R := by
    have h := congrFun hcont (R - s)
    simpa only [sub_add_cancel] using h.symm
  have h := gradient_intrinsic_ray_distance_support (I := I) g hEnorm (eta s)
    (curveVelocity (I := I) eta s) hv hshift s (R - s) (sub_pos.mpr hR)
  have heq : (fun x => s + (R - s) - dist x (intrinsicGeodesic (I := I) g hEnorm
      (eta s) (curveVelocity (I := I) eta s) (R - s))) = lineDistanceSupport eta R := by
    funext x
    rw [hend]
    dsimp only [lineDistanceSupport]
    ring
  rw [heq] at h
  exact h

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Support/DistanceEikonal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Support/LineSupportRiccati.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set MeasureTheory
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem gradient_germ (g : SmoothRiemannianMetric I M)
    {f F : M → ℝ} {x : M} (h : F =ᶠ[𝓝 x] f) :
    gradientFun (I := I) g F x = gradientFun (I := I) g f x := by
  unfold gradientFun mvfderiv
  rw [h.mfderiv_eq, h.eq_of_nhds]
  simp [tangentSpaceCast]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem hessian_norm_germ (g : SmoothRiemannianMetric I M)
    {f F : M → ℝ} {x : M} (h : F =ᶠ[𝓝 x] f) :
    chartHessFrobeniusSq (I := I) g F x = chartHessFrobeniusSq (I := I) g f x := by
  have hB := hessFun_congr (I := I) g h
  have hc (i j : Fin (Module.finrank ℝ E)) :
      chartHessianTensor (I := I) g x F i j x = chartHessianTensor (I := I) g x f i j x := by
    rw [← hessFun_basis_apply (I := I) g F x i j,
      ← hessFun_basis_apply (I := I) g f x i j, hB]
  simp only [chartHessFrobeniusSq_def, hc]

omit [NeZero (Module.finrank ℝ E)] in
private theorem laplacian_germ (g : SmoothRiemannianMetric I M)
    {f F : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    {x : M} (hx : x ∈ U) (h : F =ᶠ[𝓝 x] f) :
    ΔG (I := I) g ⟨F, hF⟩ =ᶠ[𝓝 x]
      laplacian (I := I) (LeviCivita (I := I) g) g f := by
  filter_upwards [hU.mem_nhds hx, h.eventuallyEq_nhds] with y hy heq
  rw [← laplacian_levi_eq (I := I) g hF]
  exact laplacian_congr_of_eventuallyEq (I := I) _ g hF.contMDiffAt
    ((hf y hy).contMDiffAt (hU.mem_nhds hy)) heq

omit [NeZero (Module.finrank ℝ E)] in
private theorem laplacian_smooth_at_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (laplacian (I := I) (LeviCivita (I := I) g) g f) x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  exact (Δ_g_contMDiff (I := I) g ⟨F, hF⟩).contMDiffAt.congr_of_eventuallyEq
    (laplacian_germ g hU hf hF hx hFf).symm

private theorem hessian_norm_continuous_at_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    ContinuousAt (fun y => chartHessFrobeniusSq (I := I) g f y) x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  apply (DifferentialGeometry.Analysis.Laplacian.chartHessFrobeniusSq_continuous
    (I := I) g hF).continuousAt.congr
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  exact hessian_norm_germ g hy

private theorem hessian_norm_nonneg_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    0 ≤ chartHessFrobeniusSq (I := I) g f x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  rw [← hessian_norm_germ g hFf]
  exact chartHessFrobeniusSq_nonneg (I := I) g hF x

theorem bochner_eikonal_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hunit : ∀ y ∈ U, g.inner y (gradientFun (I := I) g f y)
      (gradientFun (I := I) g f y) = 1) {x : M} (hx : x ∈ U) :
    chartHessFrobeniusSq (I := I) g f x +
      ricciTensor (I := I) g x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) +
      g.inner x (gradientFun (I := I) g f x)
        (gradientFun (I := I) g (laplacian (I := I) (LeviCivita (I := I) g) g f) x) = 0 := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hnorm : normGradSqFun (I := I) g F =ᶠ[𝓝 x] fun _ : M => (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hx, hFf.eventuallyEq_nhds] with y hy heq
    change g.inner y (gradientFun (I := I) g F y) (gradientFun (I := I) g F y) = 1
    rw [gradient_germ g heq]
    exact hunit y hy
  have hnormSmooth := normGradSqFun_contMDiff (I := I) g hF
  have hzero : ΔG (I := I) g ⟨normGradSqFun (I := I) g F, hnormSmooth⟩ x = 0 := by
    rw [← laplacian_levi_eq (I := I) g hnormSmooth,
      laplacian_congr_of_eventuallyEq (I := I) _ g hnormSmooth.contMDiffAt
        contMDiffAt_const hnorm, laplacian_const]
  have h := bochner_pointwise_half_grad_normSq_of_boundaryless (I := I) g hF x
  change (1 / 2 : ℝ) * ΔG (I := I) g ⟨normGradSqFun (I := I) g F, hnormSmooth⟩ x =
    chartHessFrobeniusSq (I := I) g F x +
      ricciTensor (I := I) g x (gradientFun (I := I) g F x) (gradientFun (I := I) g F x) +
      g.inner x (gradientFun (I := I) g F x)
        (gradientFun (I := I) g (ΔG (I := I) g ⟨F, hF⟩) x) at h
  rw [hzero, mul_zero, gradient_germ g hFf, hessian_norm_germ g hFf,
    gradient_germ g (laplacian_germ g hU hf hF hx hFf)] at h
  exact h.symm

end Local

section Line

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem hasDerivAt_lineDistanceSupport_laplacian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (s R : ℝ) (hR : s < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    HasDerivAt
      (fun t => laplacian (I := I) (LeviCivita (I := I) g) g (lineDistanceSupport eta R) (eta t))
      (-chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta R) (eta s) -
        ricciTensor (I := I) g (eta s) (curveVelocity (I := I) eta s)
          (curveVelocity (I := I) eta s)) s := by
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  let f := lineDistanceSupport eta R
  let m := laplacian (I := I) (LeviCivita (I := I) g) g f
  obtain ⟨U, hU, hx, hf, hunit⟩ := exists_open_lineDistanceSupport_eikonal (I := I)
    g hEnorm p u hu hiso s R hR
  have hm : MDifferentiableAt I 𝓘(ℝ, ℝ) m (eta s) :=
    (laplacian_smooth_at_on g hU hf hx).mdifferentiableAt (by simp)
  have heta : MDifferentiableAt 𝓘(ℝ, ℝ) I eta s :=
    (intrinsicGeodesic_contMDiff (I := I) g hEnorm p u).contMDiffAt.mdifferentiableAt (by simp)
  have hder := hasDerivAt_comp_mfderiv_along I m eta s hm heta
  change HasDerivAt (fun t => m (eta t))
    (mfderiv I 𝓘(ℝ, ℝ) m (eta s) (curveVelocity (I := I) eta s)) s at hder
  have hb := bochner_eikonal_on g hU hf hunit hx
  have hgrad := gradient_lineDistanceSupport_on_line (I := I) g hEnorm p u hu hiso s R hR
  dsimp only at hgrad
  rw [hgrad] at hb
  have hinner : g.inner (eta s) (curveVelocity (I := I) eta s)
      (gradientFun (I := I) g m (eta s)) =
        mfderiv I 𝓘(ℝ, ℝ) m (eta s) (curveVelocity (I := I) eta s) :=
    inner_gradFun_right (I := I) g m (eta s) (curveVelocity (I := I) eta s)
  change chartHessFrobeniusSq (I := I) g f (eta s) +
    ricciTensor (I := I) g (eta s) (curveVelocity (I := I) eta s) (curveVelocity (I := I) eta s) +
    g.inner (eta s) (curveVelocity (I := I) eta s) (gradientFun (I := I) g m (eta s)) = 0 at hb
  rw [hinner] at hb
  have heq : @Eq ℝ (mfderiv I 𝓘(ℝ, ℝ) m (eta s) (curveVelocity (I := I) eta s))
      (-chartHessFrobeniusSq (I := I) g f (eta s) -
        ricciTensor (I := I) g (eta s) (curveVelocity (I := I) eta s)
          (curveVelocity (I := I) eta s)) := by
    have h := eq_neg_of_add_eq_zero_right hb
    simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using h
  rw [heq] at hder
  exact hder

theorem continuousOn_lineDistanceSupport_hessianNorm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (R : ℝ) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    ContinuousOn (fun s => chartHessFrobeniusSq (I := I) g
      (lineDistanceSupport eta R) (eta s)) (Iio R) := by
  intro eta s hs
  obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
    g hEnorm p u hu hiso s R hs
  exact ((hessian_norm_continuous_at_on g hU hf hx).comp
    hiso.continuous.continuousAt).continuousWithinAt

theorem lineDistanceSupport_hessianNorm_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s R : ℝ) (hR : s < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    0 ≤ chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta R) (eta s) := by
  obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
    g hEnorm p u hu hiso s R hR
  exact hessian_norm_nonneg_on g hU hf hx

theorem integral_lineDistanceSupport_hessianNorm_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (a b R : ℝ) (hab : a ≤ b) (hbR : b < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    (∫ s in a..b, chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta R) (eta s)) ≤
      laplacian (I := I) (LeviCivita (I := I) g) g (lineDistanceSupport eta R) (eta a) -
      laplacian (I := I) (LeviCivita (I := I) g) g (lineDistanceSupport eta R) (eta b) := by
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  let m := fun s => laplacian (I := I) (LeviCivita (I := I) g) g
    (lineDistanceSupport eta R) (eta s)
  let N := fun s => chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta R) (eta s)
  let Q := fun s => ricciTensor (I := I) g (eta s) (curveVelocity (I := I) eta s)
    (curveVelocity (I := I) eta s)
  have hd (s : ℝ) (hs : s < R) : HasDerivAt m (-N s - Q s) s :=
    hasDerivAt_lineDistanceSupport_laplacian (I := I) g hEnorm p u hu hiso s R hs
  have hc : ContinuousOn (fun s => -m s) (Icc a b) := by
    intro s hs
    exact (hd s (hs.2.trans_lt hbR)).neg.continuousAt.continuousWithinAt
  have hint : IntegrableOn N (Icc a b) :=
    ((continuousOn_lineDistanceSupport_hessianNorm (I := I) g hEnorm p u hu hiso R).mono
      (t := Icc a b) (fun _ hs => hs.2.trans_lt hbR)).integrableOn_Icc
  have hle := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun s => -m s) (g' := fun s => N s + Q s) (φ := N) hab hc
    (fun s hs => by
      simpa only [hasDerivWithinAt_iff_isLittleO, Pi.neg_apply, neg_sub, neg_neg,
        sub_neg_eq_add, add_comm, smul_eq_mul] using
        (hd s (hs.2.trans hbR)).neg.hasDerivWithinAt (s := Ioi s))
    hint (fun s _ => le_add_of_nonneg_right (hRic (eta s) (curveVelocity (I := I) eta s)))
  change (∫ s in a..b, N s) ≤ m a - m b
  simpa only [neg_sub_neg] using hle

end Line

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Support/LineSupportRiccati.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Support/HessianEnergyDecay.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set MeasureTheory
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem laplacian_eq_sum_hessian (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    laplacian (I := I) (LeviCivita (I := I) g) g f x =
      ∑ i, hessFun (I := I) g f x (b i) (b i) := by
  classical
  rw [lap_eq_hess_on (I := I) g hU hf hx,
    metricTracePair0SAt_eq_sum_basis (I := I) g b
      (fun i j => if i = j then 1 else 0)
      (metricInverseInBasis_of_orthonormal (I := I) g b hON)]
  simp only [hessTensorAt_apply, ite_mul, one_mul, zero_mul]
  simp

theorem lineDistanceSupport_laplacian_nonpos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s R : ℝ) (hsR : s < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    laplacian (I := I) (LeviCivita (I := I) g) g (lineDistanceSupport eta R) (eta s) ≤ 0 := by
  classical
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨L, _, hL, _, htrace⟩ :=
    exists_lineDistanceSupport_opposite_hessian_limits (I := I) g hEnorm hRic p u hu hiso s
  have hb : ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (eta s)),
      ∀ i j, g.inner (eta s) (b i) (b j) = if i = j then 1 else 0 :=
    exists_orthonormal_basis (I := I) g (eta s)
  obtain ⟨b, hON⟩ := hb
  have hlim := tendsto_finsetSum Finset.univ (fun i _ => hL (b i) (b i))
  rw [htrace b hON] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop R] with S hS
  obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
    g hEnorm p u hu hiso s R hsR
  rw [laplacian_eq_sum_hessian g hU hf hx b hON]
  exact Finset.sum_le_sum fun i _ =>
    lineDistanceSupport_hessian_mono (I := I) g hEnorm p u hu hiso s R S hsR hS (b i)

theorem tendsto_lineDistanceSupport_laplacian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s : ℝ) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    Tendsto (fun R => laplacian (I := I) (LeviCivita (I := I) g) g
      (lineDistanceSupport eta R) (eta s)) atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ => R - s) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + s)] with R hR
    linarith
  have hlow : Tendsto (fun R : ℝ => -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (R - s)))
      atTop (𝓝 0) := by
    simpa only [neg_zero] using (hden.const_div_atTop ((Module.finrank ℝ E - 1 : ℕ) : ℝ)).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop s] with R hR
    exact lineDistanceSupport_laplacian_ge (I := I) g hEnorm hRic p u hu hiso s R hR
  · filter_upwards [eventually_gt_atTop s] with R hR
    exact lineDistanceSupport_laplacian_nonpos (I := I) g hEnorm hRic p u hu hiso s R hR

theorem lineDistanceSupport_hessian_energy_bounds
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (a b R : ℝ) (hab : a ≤ b) (hbR : b < R) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    0 ≤ (∫ s in a..b, chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta R) (eta s)) ∧
    (∫ s in a..b, chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta R) (eta s)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (R - b) := by
  constructor
  · exact intervalIntegral.integral_nonneg hab fun s hs =>
      lineDistanceSupport_hessianNorm_nonneg (I := I) g hEnorm p u hu hiso s R (hs.2.trans_lt hbR)
  · have henergy := integral_lineDistanceSupport_hessianNorm_le (I := I)
      g hEnorm hRic p u hu hiso a b R hab hbR
    have ha := lineDistanceSupport_laplacian_nonpos (I := I)
      g hEnorm hRic p u hu hiso a R (hab.trans_lt hbR)
    have hb := lineDistanceSupport_laplacian_ge (I := I)
      g hEnorm hRic p u hu hiso b R hbR
    dsimp only at henergy ha hb
    linarith

theorem tendsto_lineDistanceSupport_hessian_energy_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (a b : ℝ) (hab : a ≤ b) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    Tendsto (fun R => ∫ s in a..b, chartHessFrobeniusSq (I := I) g
      (lineDistanceSupport eta R) (eta s)) atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ => R - b) atTop atTop := by
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [eventually_ge_atTop (c + b)] with R hR
    linarith
  apply squeeze_zero' ?_ ?_ (hden.const_div_atTop ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  · filter_upwards [eventually_gt_atTop b] with R hR
    exact (lineDistanceSupport_hessian_energy_bounds (I := I)
      g hEnorm hRic p u hu hiso a b R hab hR).1
  · filter_upwards [eventually_gt_atTop b] with R hR
    exact (lineDistanceSupport_hessian_energy_bounds (I := I)
      g hEnorm hRic p u hu hiso a b R hab hR).2

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Support/HessianEnergyDecay.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Support/HorosphereHessianZero.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set MeasureTheory
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem nonpos_of_monotone_of_energy_decay
    (B N : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (s R : ℝ) (hsR : s < R)
    (hB : ContinuousAt (B R) s) (hG : ContinuousAt G s)
    (hmono : ∀ t S, t < R → R ≤ S → B R t ≤ B S t)
    (hbound : ∀ t S, t < S → 0 ≤ N S t ∧ |B S t| ≤ Real.sqrt (N S t) * G t)
    (hN : ∀ S, ContinuousOn (N S) (Iio S))
    (henergy : ∀ a b, a ≤ b → Tendsto (fun S => ∫ t in a..b, N S t) atTop (𝓝 0)) :
    B R s ≤ 0 := by
  by_contra! hpos
  let c := B R s / 2
  let C := |G s| + 1
  have hc : 0 < c := half_pos hpos
  have hC : 0 < C := by dsimp only [C]; positivity
  have hnear : ∀ᶠ t in 𝓝 s, c < B R t ∧ G t < C ∧ t < R := by
    have hp := hB.eventually (eventually_gt_nhds (half_lt_self hpos))
    have hg := hG.eventually (eventually_lt_nhds
      ((le_abs_self (G s)).trans_lt (lt_add_one _)))
    filter_upwards [hp, hg, eventually_lt_nhds hsR] with t ht htG htR
    exact ⟨ht, htG, htR⟩
  obtain ⟨l, r, hs, hsub⟩ := hnear.exists_Ioo_subset
  let a := (l + s) / 2
  let b := (s + r) / 2
  have hab : a < b := by dsimp only [a, b]; linarith [hs.1, hs.2]
  have hsmall (t : ℝ) (ht : t ∈ Icc a b) : c < B R t ∧ G t < C ∧ t < R := by
    apply hsub
    dsimp only [a, b] at ht
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hbR : b < R := (hsmall b (right_mem_Icc.mpr hab.le)).2.2
  have hlower : ∀ᶠ S in atTop, (b - a) * c ^ 2 ≤ C ^ 2 * ∫ t in a..b, N S t := by
    filter_upwards [eventually_ge_atTop R] with S hS
    have hNS : ContinuousOn (N S) (Icc a b) :=
      (hN S).mono (fun _ ht => ht.2.trans_lt (hbR.trans_le hS))
    have hpoint (t : ℝ) (ht : t ∈ Icc a b) : c ^ 2 ≤ C ^ 2 * N S t := by
      obtain ⟨htc, htG, htR⟩ := hsmall t ht
      obtain ⟨hn, hnB⟩ := hbound t S (htR.trans_le hS)
      have hle : c ≤ Real.sqrt (N S t) * C :=
        (((htc.le.trans (hmono t S htR hS)).trans (le_abs_self _)).trans hnB).trans
          (mul_le_mul_of_nonneg_left htG.le (Real.sqrt_nonneg _))
      calc c ^ 2 ≤ (Real.sqrt (N S t) * C) ^ 2 :=
            (sq_le_sq₀ hc.le (mul_nonneg (Real.sqrt_nonneg _) hC.le)).2 hle
        _ = C ^ 2 * N S t := by rw [mul_pow, Real.sq_sqrt hn]; ring
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le intervalIntegrable_const
      ((hNS.intervalIntegrable_of_Icc hab.le).const_mul (C ^ 2)) hpoint
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] using hi
  have hlim : Tendsto (fun S => C ^ 2 * ∫ t in a..b, N S t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (henergy a b hab.le).const_mul (C ^ 2)
  have hle : (b - a) * c ^ 2 ≤ 0 := ge_of_tendsto hlim hlower
  exact not_le_of_gt (mul_pos (sub_pos.mpr hab) (sq_pos_of_pos hc)) hle

private theorem bilin_eq_zero_of_nonpos_of_trace_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, B v v ≤ 0)
    (ht : ∑ i, B (b i) (b i) = 0) : B = 0 := by
  classical
  have hd (i : ι) : B (b i) (b i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn (b i))).mp ht i (Finset.mem_univ i)
  have hc (i j : ι) : B (b i) (b j) = 0 := by
    have hp := hn (b i + b j)
    have hm := hn (b i - b j)
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply] at hp hm
    rw [hd i, hd j, hs (b j) (b i)] at hp hm
    linarith
  apply b.ext
  intro i
  apply b.ext
  intro j
  simpa only [LinearMap.zero_apply] using hc i j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
private theorem levi_hessian_apply (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v w : TangentSpace I x) :
    leviHessSec (I := I) g f hf x (vec2 (I := I) v w) = hessFun (I := I) g f x v w := by
  rw [hessFun_eq_cov_grad (I := I) g hf x v w]
  exact hessSec_inner_cov (I := I) (leviCivitaConnectionOfMetric (I := I) g)
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally (I := I) g)
    g (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g) f hf x v w

omit [NeZero (Module.finrank ℝ E)] in
private theorem hessian_diagonal_continuous_at_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) {x : M} (hx : x ∈ U) :
    ContinuousAt (fun y => hessFun (I := I) g f y (X y) (X y)) x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hc := (tensor0SField_eval_smooth_slots_contMDiffAt (I := I)
    (leviHessSec (I := I) g F hF) (fun _ : Fin 2 => X) x).continuousAt
  apply hc.congr
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  have hvec : (fun _ : Fin 2 => X y) = vec2 (I := I) (X y) (X y) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, levi_hessian_apply g hF, hessFun_congr (I := I) g hy]

omit [NeZero (Module.finrank ℝ E)] in
private theorem hessian_diagonal_bound_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    |hessFun (I := I) g f x v v| ≤
      Real.sqrt (chartHessFrobeniusSq (I := I) g f x) * g.inner x v v := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hb := abs_apply_le_norm0S (I := I) g x 2 (leviHessSec (I := I) g F hF x)
    (vec2 (I := I) v v)
  rw [levi_hessian_apply g hF, hessSec_normSq (I := I) g hF x,
    hessFun_congr (I := I) g hFf] at hb
  have hnorm : chartHessFrobeniusSq (I := I) g F x = chartHessFrobeniusSq (I := I) g f x := by
    have heq := hessFun_congr (I := I) g hFf
    have hcomp (i j : Fin (Module.finrank ℝ E)) :
        chartHessianTensor (I := I) g x F i j x = chartHessianTensor (I := I) g x f i j x := by
      rw [← hessFun_basis_apply (I := I) g F x i j,
        ← hessFun_basis_apply (I := I) g f x i j, heq]
    simp only [chartHessFrobeniusSq_def, hcomp]
  rw [hnorm] at hb
  have hv : 0 ≤ g.inner x v v := by
    by_cases hzero : v = 0
    · simp [hzero]
    · exact (g.pos x v hzero).le
  simpa only [Fin.prod_univ_two, vec2, Fin.isValue, ite_true, zero_ne_one,
    one_ne_zero, ite_false, ← sq, Real.sq_sqrt hv] using hb

end Local

section Line

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem lineDistanceSupport_hessian_nonpos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s R : ℝ) (hsR : s < R)
    (v : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u s)) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    hessFun (I := I) g (lineDistanceSupport eta R) (eta s) v v ≤ 0 := by
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) (eta s) v
  let B := fun S t => hessFun (I := I) g (lineDistanceSupport eta S) (eta t) (X (eta t)) (X (eta t))
  let N := fun S t => chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta S) (eta t)
  let G := fun t => g.inner (eta t) (X (eta t)) (X (eta t))
  have hdiag : B R s ≤ 0 := by
    apply nonpos_of_monotone_of_energy_decay B N G s R hsR
    · obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
        g hEnorm p u hu hiso s R hsR
      exact (hessian_diagonal_continuous_at_on g hU hf X hx).comp hiso.continuous.continuousAt
    · exact (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) g X X).continuousAt.comp
        hiso.continuous.continuousAt
    · intro t S ht hS
      exact lineDistanceSupport_hessian_mono (I := I) g hEnorm p u hu hiso t R S ht hS (X (eta t))
    · intro t S ht
      refine ⟨lineDistanceSupport_hessianNorm_nonneg (I := I) g hEnorm p u hu hiso t S ht, ?_⟩
      obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
        g hEnorm p u hu hiso t S ht
      exact hessian_diagonal_bound_on g hU hf hx (X (eta t))
    · exact continuousOn_lineDistanceSupport_hessianNorm (I := I) g hEnorm p u hu hiso
    · exact fun a b hab => tendsto_lineDistanceSupport_hessian_energy_zero (I := I)
        g hEnorm hRic p u hu hiso a b hab
  dsimp only [B] at hdiag
  rw [hX] at hdiag
  exact hdiag

theorem tendsto_lineDistanceSupport_hessian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s : ℝ)
    (v w : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u s)) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    Tendsto (fun R => hessFun (I := I) g (lineDistanceSupport eta R) (eta s) v w)
      atTop (𝓝 0) ∧
    Tendsto (fun R => hessFun (I := I) g (lineDistanceSupport (fun t => eta (-t)) R)
      (eta s) v w) atTop (𝓝 0) := by
  classical
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨L, hsym, hp, hm, htrace⟩ :=
    exists_lineDistanceSupport_opposite_hessian_limits (I := I) g hEnorm hRic p u hu hiso s
  have hb : ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (eta s)),
      ∀ i j, g.inner (eta s) (b i) (b j) = if i = j then 1 else 0 :=
    exists_orthonormal_basis (I := I) g (eta s)
  obtain ⟨b, hON⟩ := hb
  have hnonpos (z : TangentSpace I (eta s)) : L z z ≤ 0 := by
    apply le_of_tendsto (hp z z)
    filter_upwards [eventually_gt_atTop s] with R hR
    exact lineDistanceSupport_hessian_nonpos (I := I) g hEnorm hRic p u hu hiso s R hR z
  have hzero : L = 0 := bilin_eq_zero_of_nonpos_of_trace_zero b L hsym hnonpos (htrace b hON)
  constructor
  · simpa only [hzero, LinearMap.zero_apply] using hp v w
  · simpa only [hzero, LinearMap.zero_apply, neg_zero] using hm v w

theorem tendstoUniformlyOn_lineDistanceSupport_hessian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (b : (s : ℝ) → Module.Basis (Fin (Module.finrank ℝ E)) ℝ
      (TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u s)))
    (hON : ∀ s i j, g.inner (intrinsicGeodesic (I := I) g hEnorm p u s)
      (b s i) (b s j) = if i = j then 1 else 0) (A : ℝ) (i j : Fin (Module.finrank ℝ E)) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    TendstoUniformlyOn (fun R s => hessFun (I := I) g (lineDistanceSupport eta R)
      (eta s) (b s i) (b s j)) (fun _ => 0) atTop (Icc (-A) A) ∧
    TendstoUniformlyOn (fun R s => hessFun (I := I) g (lineDistanceSupport (fun t => eta (-t)) R)
      (eta s) (b s i) (b s j)) (fun _ => 0) atTop (Icc (-A) A) := by
  obtain ⟨L, _, _, hL⟩ :=
    exists_lineDistanceSupport_hessian_limits_locally_uniform (I := I) g hEnorm hRic p u hu hiso
  obtain ⟨hp, hm⟩ := hL b hON A i j
  have heq : ∀ s ∈ Icc (-A) A, L s (b s i) (b s j) = 0 := by
    intro s hs
    exact tendsto_nhds_unique (hp.tendsto_at hs)
      (tendsto_lineDistanceSupport_hessian_zero (I := I) g hEnorm hRic p u hu hiso s
        (b s i) (b s j)).1
  refine ⟨hp.congr_right (fun s hs => heq s hs), hm.congr_right ?_⟩
  intro s hs
  simp only [heq s hs, neg_zero]

end Line

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Support/HorosphereHessianZero.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannAffinity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Topology

private theorem affine_of_convex_of_neg_convex {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hn : ConvexOn ℝ univ (fun t => -f t)) (x : ℝ) :
    f x = f 0 + x * (f 1 - f 0) := by
  have hseg (a b t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      f ((1 - t) * a + t * b) = (1 - t) * f a + t * f b := by
    have hp := hf.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)
    have hm := hn.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hp hm
    linarith
  by_cases hx : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · have h := hseg 0 1 x hx hx1
      simp only [mul_zero, mul_one, zero_add] at h
      linarith
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have hxpos : 0 < x := zero_lt_one.trans hx1'
      have h := hseg 0 x (1 / x) (by positivity) ((div_le_one hxpos).mpr hx1'.le)
      simp only [mul_zero, zero_add, one_div_mul_cancel (ne_of_gt hxpos)] at h
      field_simp [ne_of_gt hxpos] at h
      nlinarith
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hden : 0 < 1 - x := by linarith
    have ht : 0 ≤ -x / (1 - x) := div_nonneg (neg_nonneg.mpr hxneg.le) hden.le
    have ht1 : -x / (1 - x) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h := hseg x 1 (-x / (1 - x)) ht ht1
    have harg : (1 - -x / (1 - x)) * x + (-x / (1 - x)) * 1 = 0 := by
      field_simp [ne_of_gt hden]
      ring
    rw [harg] at h
    field_simp [ne_of_gt hden] at h
    nlinarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_busemann_support_hessian_gt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) (v : TangentSpace I p) (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : M → ℝ) (U : Set M), IsOpen U ∧ p ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
      φ p = busemann (fun t : ℝ≥0 => γ t) p ∧
      (∀ x, φ x ≤ busemann (fun t : ℝ≥0 => γ t) x) ∧
      -ε < hessFun (I := I) g φ p v v := by
  let cp := fun t : ℝ≥0 => γ t
  let b := busemann cp
  have hcp : Isometry cp := by
    apply Isometry.of_dist_eq
    intro s t
    exact hγ.dist_eq s t
  let u := gradientFun (I := I) g b p
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  have hu : g.inner p u u = 1 := (opposite_busemann_gradient_unit (I := I) g hEnorm hRic hγ p).1
  obtain ⟨heta, _, _, hzero, hcal⟩ := opposite_busemann_gradient_line (I := I) g hEnorm hRic hγ p
  change Isometry eta at heta
  change eta 0 = p at hzero
  change ∀ t, b (eta t) = b p + t at hcal
  have hlim := (tendsto_lineDistanceSupport_hessian_zero (I := I) g hEnorm hRic p u hu heta 0 v v).1
  change Tendsto (fun R => hessFun (I := I) g (lineDistanceSupport eta R) (eta 0) (v : E) (v : E))
    atTop (𝓝 0) at hlim
  erw [hzero] at hlim
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (eventually_gt_nhds (neg_lt_zero.mpr hε)))).exists
  obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I) g hEnorm p u hu heta 0 R hR
  have hpU : p ∈ U := by simpa only [intrinsicGeodesic_zero] using hx
  refine ⟨fun x => b p + lineDistanceSupport eta R x, U, hU, hpU, contMDiffOn_const.add hf, ?_, ?_, ?_⟩
  · have hz := lineDistanceSupport_on_line heta hR.le
    rw [hzero] at hz
    change b p + lineDistanceSupport eta R p = b p
    rw [hz, add_zero]
  · intro x
    have h := (lipschitzWith_busemann hcp).dist_le_mul (eta R) x
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    change |b (eta R) - b x| ≤ dist (eta R) x at h
    rw [hcal R, dist_comm] at h
    change b p + (R - dist x (eta R)) ≤ b x
    linarith [(abs_le.mp h).2]
  · rw [hessFun_add_const (I := I) g (b p) hU hf hpU]
    exact hsmall

theorem busemann_comp_geodesic_convex
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hgeo : IsGeodesic (I := I) g c) :
    ConvexOn ℝ univ ((busemann (fun t : ℝ≥0 => γ t)) ∘ c) := by
  have hcp : Isometry (fun t : ℝ≥0 => γ t) := by
    apply Isometry.of_dist_eq
    intro s t
    exact hγ.dist_eq s t
  apply convexOn_of_approximate_lower_support convex_univ
    (((lipschitzWith_busemann hcp).continuous.comp hc.continuous).continuousOn)
  intro s _ ε hε
  let v : TangentSpace I (c s) := mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)
  obtain ⟨φ, U, hU, hsU, hφ, hcontact, hbelow, hsmall⟩ :=
    exists_busemann_support_hessian_gt (I := I) g hEnorm hRic hγ (c s) v ε hε
  refine ⟨φ ∘ c, ?_, hcontact, Eventually.of_forall (fun t => hbelow (c t)), ?_⟩
  · have hcomp := ((hφ (c s) hsU).contMDiffAt (hU.mem_nhds hsU)).comp s hc.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  · have hd := deriv2_comp_geo_on (I := I) g hU hφ hc hgeo hsU
    change deriv (deriv (φ ∘ c)) s = hessFun (I := I) g φ (c s) v v at hd
    rw [hd]
    exact hsmall

theorem opposite_busemann_comp_geodesic_convex
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hgeo : IsGeodesic (I := I) g c) :
    ConvexOn ℝ univ ((busemann (fun t : ℝ≥0 => γ t)) ∘ c) ∧
    ConvexOn ℝ univ ((busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) ∘ c) := by
  refine ⟨busemann_comp_geodesic_convex (I := I) g hEnorm hRic hγ hc hgeo, ?_⟩
  have hrev : Isometry (fun t : ℝ => γ (-t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hγ.dist_eq, dist_neg_neg]
  exact busemann_comp_geodesic_convex (I := I) g hEnorm hRic hrev hc hgeo

theorem busemann_comp_geodesic_affine
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hgeo : IsGeodesic (I := I) g c) (t : ℝ) :
    let b := busemann (fun s : ℝ≥0 => γ s)
    b (c t) = b (c 0) + t * (b (c 1) - b (c 0)) := by
  obtain ⟨hp, hm⟩ := opposite_busemann_comp_geodesic_convex (I := I) g hEnorm hRic hγ hc hgeo
  have heq : ((busemann (fun s : ℝ≥0 => γ (-(s : ℝ)))) ∘ c) =
      fun t => -busemann (fun s : ℝ≥0 => γ s) (c t) := by
    funext t
    have h := opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ (c t)
    change busemann (fun s : ℝ≥0 => γ s) (c t) +
      busemann (fun s : ℝ≥0 => γ (-(s : ℝ))) (c t) = 0 at h
    dsimp only [Function.comp_apply]
    linarith
  rw [heq] at hm
  exact affine_of_convex_of_neg_convex hp hm t

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannAffinity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannSmooth.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem busemann_expMapIntrinsic_affine
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) (v : TangentSpace I p) :
    let b := busemann (fun t : ℝ≥0 => γ t)
    b (expMapIntrinsic (I := I) g hEnorm p v) = b p + mvfderiv (I := I) b p v := by
  let b := busemann (fun t : ℝ≥0 => γ t)
  let eta := intrinsicGeodesic (I := I) g hEnorm p v
  let K := b (eta 1) - b (eta 0)
  have heta : ContMDiff 𝓘(ℝ, ℝ) I ∞ eta := intrinsicGeodesic_contMDiff (I := I) g hEnorm p v
  have hgeo : IsGeodesic (I := I) g eta := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v
  have hline (t : ℝ) : b (eta t) = b (eta 0) + t * K :=
    busemann_comp_geodesic_affine (I := I) g hEnorm hRic hγ heta hgeo t
  have hfun : (fun t => b (eta t)) = (fun t => b (eta 0) + t * K) := funext hline
  have hk : deriv (fun t => b (eta t)) 0 = K := by
    rw [hfun]
    simpa only [one_mul] using!
      (((hasDerivAt_id (0 : ℝ)).mul_const K).const_add (b (eta 0))).deriv
  have hd := deriv_comp_mfderiv_along I b eta 0
    ((opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ).1 (eta 0))
    (heta.contMDiffAt.mdifferentiableAt (by simp))
  change deriv (fun t => b (eta t)) 0 =
    mvfderiv (I := I) b (eta 0) (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) at hd
  have hv : (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v
  have hzero : eta 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
  rw [hv, hk] at hd
  erw [hzero] at hd
  have h := hline 1
  rw [one_mul, hzero, hd] at h
  exact h

theorem busemann_contMDiff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (busemann (fun t : ℝ≥0 => γ t)) := by
  let b := busemann (fun t : ℝ≥0 => γ t)
  intro p
  let B := standardDiagonalInverseBranch (I := I) g hEnorm p
  let Φ := B.fixedBasePartialDiffeomorph
  have hp : p ∈ Φ.target := B.fixedBasePartialDiffeomorph_center_mem_target
  have hinv : ContMDiffAt I 𝓘(ℝ, E) ∞ (Φ.symm : M → E) p :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hp)
  let L : E →L[ℝ] ℝ := mvfderiv (I := I) b p
  have hlin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v : E => b p + L v) :=
    contMDiff_const.add L.contMDiff
  have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => b p + L (Φ.symm y)) p :=
    hlin.contMDiffAt.comp p hinv
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [Φ.open_target.mem_nhds hp] with y hy
  have h := busemann_expMapIntrinsic_affine (I := I) g hEnorm hRic hγ p (Φ.symm y)
  have hexp : expMapIntrinsic (I := I) g hEnorm p (Φ.symm y) = y := Φ.right_inv hy
  dsimp only at h
  rw [hexp] at h
  exact h

theorem busemann_hessian_eq_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) :
    hessFun (I := I) g (busemann (fun t : ℝ≥0 => γ t)) p = 0 := by
  let b := busemann (fun t : ℝ≥0 => γ t)
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b := busemann_contMDiff (I := I) g hEnorm hRic hγ
  have hdiag (v : TangentSpace I p) : hessFun (I := I) g b p v v = 0 := by
    let eta := intrinsicGeodesic (I := I) g hEnorm p v
    let K := b (eta 1) - b (eta 0)
    have heta : ContMDiff 𝓘(ℝ, ℝ) I ∞ eta := intrinsicGeodesic_contMDiff (I := I) g hEnorm p v
    have hgeo : IsGeodesic (I := I) g eta := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v
    have hfun : b ∘ eta = fun t => b (eta 0) + t * K := by
      funext t
      exact busemann_comp_geodesic_affine (I := I) g hEnorm hRic hγ heta hgeo t
    have hder : deriv (b ∘ eta) = fun _ => K := by
      funext t
      rw [hfun]
      simpa only [one_mul] using!
        (((hasDerivAt_id t).mul_const K).const_add (b (eta 0))).deriv
    have hd := deriv2_comp_geo_on (I := I) g isOpen_univ hb.contMDiffOn heta hgeo
      (t := 0) (mem_univ (eta 0))
    change deriv (deriv (b ∘ eta)) 0 = hessFun (I := I) g b (eta 0)
      (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E)
      (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) at hd
    have hv : (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) = (v : E) :=
      intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v
    have hzero : eta 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
    rw [hder, deriv_const, hv] at hd
    erw [hzero] at hd
    exact hd.symm
  ext v w
  change hessFun (I := I) g b p v w = 0
  have h := hdiag (v + w)
  simp only [map_add, LinearMap.add_apply] at h
  rw [hdiag v, hdiag w, hessFun_symm_of_boundaryless (I := I) g hb p w v] at h
  linarith

theorem opposite_busemann_smooth_hessian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (busemann (fun t : ℝ≥0 => γ t)) ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) ∧
    ∀ p, hessFun (I := I) g (busemann (fun t : ℝ≥0 => γ t)) p = 0 ∧
      hessFun (I := I) g (busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) p = 0 := by
  have hrev : Isometry (fun t : ℝ => γ (-t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hγ.dist_eq, dist_neg_neg]
  exact ⟨busemann_contMDiff (I := I) g hEnorm hRic hγ,
    busemann_contMDiff (I := I) g hEnorm hRic hrev,
    fun p => ⟨busemann_hessian_eq_zero (I := I) g hEnorm hRic hγ p,
      busemann_hessian_eq_zero (I := I) g hEnorm hRic hrev p⟩⟩

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Ray/BusemannSmooth.lean ======
