-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/ConvexTangentParallel.lean, DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryConcavityTangent.lean, DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryShiftTangent.lean, DifferentialGeometry/Geometry/Comparison/SliceParallelTransport.lean, DifferentialGeometry/Geometry/Comparison/Soul/SoulExists.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.ConvexTangentSpace
import Submission.DG.Geometry.Comparison.Nonnegative.FocalRiccati
import Submission.DG.Geometry.Comparison.Nonnegative.BoundaryConcavity
import Submission.DG.Geometry.Comparison.Soul.SoulShaving
import Submission.DG.Geometry.Comparison.ConvexAcuteCone
import Submission.DG.Geometry.Comparison.Hessian.AlongGeodesic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/ConvexTangentParallel.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem mfderiv_shift {f : ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f s) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun σ : ℝ => f (s + σ)) 0 1 : E)
      = (mfderiv 𝓘(ℝ, ℝ) I f s 1 : E) := by
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun σ : ℝ => s + σ) 0
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).const_add s).hasMFDerivAt
  have hf0 : MDifferentiableAt 𝓘(ℝ, ℝ) I f ((fun σ : ℝ => s + σ) 0) := by
    simpa only [add_zero] using hf
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun σ : ℝ => f (s + σ)) 0
      ((mfderiv 𝓘(ℝ, ℝ) I f ((fun σ : ℝ => s + σ) 0)).comp
        (ContinuousLinearMap.id ℝ ℝ)) :=
    HasMFDerivAt.comp (0 : ℝ) hf0.hasMFDerivAt hline
  rw [hcomp.mfderiv]
  exact congrArg (fun t : ℝ => (mfderiv 𝓘(ℝ, ℝ) I f t 1 : E)) (add_zero s)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem curveVelocity_mem_sliceTangent {S : Set M} {c : ℝ → M} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t)
    (hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), c (t + σ) ∈ S) :
    (mfderiv 𝓘(ℝ, ℝ) I c t 1 : TangentSpace I (c t)) ∈ sliceTangent I S (c t) := by
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun σ : ℝ => t + σ) 0 :=
    (((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt).mdifferentiableAt
  have hf0 : MDifferentiableAt 𝓘(ℝ, ℝ) I c ((fun σ : ℝ => t + σ) 0) := by
    simpa only [add_zero] using hc
  have hshift : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun σ : ℝ => c (t + σ)) 0 :=
    MDifferentiableAt.comp (0 : ℝ) hf0 hline
  have h := mem_sliceTangent_of_curve (I := I) (S := S) (f := fun σ : ℝ => c (t + σ))
    (x := c t) (by simp) hev hshift
  have heq : (mfderiv 𝓘(ℝ, ℝ) I c t 1 : TangentSpace I (c t))
      = (mfderiv 𝓘(ℝ, ℝ) I (fun σ : ℝ => c (t + σ)) 0 1 : TangentSpace I (c t)) :=
    (mfderiv_shift hc).symm
  rw [heq]
  exact h

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem curveVelocity_intrinsicGeodesic_mem_sliceTangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} {y : M} {u : TangentSpace I y} {L : ℝ}
    (hτ : ∀ s ∈ Icc (0 : ℝ) L,
      intrinsicGeodesic (I := I) g hEnorm y u s ∈ maxSliceLocus I C)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) L) :
    curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm y u) t
      ∈ sliceTangent I (maxSliceLocus I C) (intrinsicGeodesic (I := I) g hEnorm y u t) := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (intrinsicGeodesic (I := I) g hEnorm y u) :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm y u
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) t :=
    hsmooth.contMDiffAt.mdifferentiableAt (by simp)
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      intrinsicGeodesic (I := I) g hEnorm y u (t + σ) ∈ maxSliceLocus I C := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht.2)] with σ hσ
    exact hτ (t + σ) ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2]⟩
  exact curveVelocity_mem_sliceTangent hc hev



theorem parallelShift_mem_maxSliceLocus
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {y : M} {u : TangentSpace I y}
    {ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)} {t : ℝ}
    (hτt : intrinsicGeodesic (I := I) g hEnorm y u t ∈ maxSliceLocus I C)
    (hunit : g.inner (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) (ξ t) = 1)
    (hξt : ξ t ∈
      sliceTangent I (maxSliceLocus I C) (intrinsicGeodesic (I := I) g hEnorm y u t))
    {h : ℝ} (hh : |h| < Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t)
      (relBoundary I C)) :
    parallelShift (I := I) g hEnorm y u ξ h t ∈ maxSliceLocus I C := by
  have hmem : h • ξ t ∈
      sliceTangent I (maxSliceLocus I C) (intrinsicGeodesic (I := I) g hEnorm y u t) :=
    (sliceTangent I (maxSliceLocus I C)
      (intrinsicGeodesic (I := I) g hEnorm y u t)).smul_mem h hξt
  have hlen : Real.sqrt (g.inner (intrinsicGeodesic (I := I) g hEnorm y u t)
      (h • ξ t) (h • ξ t)) = |h| := by
    rw [gInner_smul_self (I := I) g (intrinsicGeodesic (I := I) g hEnorm y u t) h (ξ t),
      hunit, mul_one, Real.sqrt_sq_eq_abs]
  have hexp := expMapIntrinsic_mem_maxSliceLocus hEnorm hC hCclosed hτt hmem
    (by rw [hlen]; exact hh)
  rw [parallelShift]
  exact hexp

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem mem_sliceTangent_of_parallelShift_mem
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
    {C : Set M} {y : M} {u : TangentSpace I y}
    {ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)} {t : ℝ}
    (hmem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      parallelShift (I := I) g hEnorm y u ξ h t ∈ maxSliceLocus I C) :
    ξ t ∈ sliceTangent I (maxSliceLocus I C)
      (intrinsicGeodesic (I := I) g hEnorm y u t) := by
  refine mem_sliceTangent_of_isInnerDirection (g := g) (hEnorm := hEnorm) (C := C) ?_
  exact hmem



def HasSliceParallelTransport (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (C : Set M) : Prop :=
  ∀ (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)) (L : ℝ),
    IsParallelPerpUnitField (I := I) g hEnorm y u ξ L →
      (∀ t ∈ Icc (0 : ℝ) L,
        intrinsicGeodesic (I := I) g hEnorm y u t ∈ maxSliceLocus I C) →
        ξ 0 ∈ sliceTangent I (maxSliceLocus I C)
            (intrinsicGeodesic (I := I) g hEnorm y u 0) →
          ∀ t ∈ Icc (0 : ℝ) L, ξ t ∈ sliceTangent I (maxSliceLocus I C)
            (intrinsicGeodesic (I := I) g hEnorm y u t)

theorem parallelShift_mem_maxSliceLocus_of_sliceParallelTransport
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C)
    {y : M} {u : TangentSpace I y}
    {ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)} {L : ℝ}
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L)
    (hτ : ∀ t ∈ Icc (0 : ℝ) L,
      intrinsicGeodesic (I := I) g hEnorm y u t ∈ maxSliceLocus I C)
    (hξ0 : ξ 0 ∈ sliceTangent I (maxSliceLocus I C)
      (intrinsicGeodesic (I := I) g hEnorm y u 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L)
    {h : ℝ} (hh : |h| < Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t)
      (relBoundary I C)) :
    parallelShift (I := I) g hEnorm y u ξ h t ∈ maxSliceLocus I C :=
  parallelShift_mem_maxSliceLocus hEnorm hC hCclosed (hτ t ht) (hξ.2.2.1 t ht)
    (hpar y u ξ L hξ hτ hξ0 t ht) hh

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/ConvexTangentParallel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryConcavityTangent.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Topology

private theorem tangent_hinge_foot_start_aux {D a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hge : b ≤ D) (hab : a ≤ b * t)
    (hhinge : D ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * t) : False := by
  nlinarith [mul_pos (mul_pos ha hb) ht, mul_self_le_mul_self hb.le hge,
    mul_le_mul_of_nonneg_left hab ha.le]

private theorem tangent_hinge_perp_aux {D a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hge : a ≤ D) (hba : b ≤ a * t)
    (hhinge : D ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * t) : False := by
  nlinarith [mul_pos (mul_pos ha hb) ht, mul_self_le_mul_self ha.le hge,
    mul_le_mul_of_nonneg_left hba hb.le]


private theorem tangent_hinge_pyth_aux {h a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : K ≤ 0)
    (hhinge : h ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * -K) : h ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [mul_nonneg ha hb]


private theorem tangent_hinge_foot_lower_aux {a h c b : ℝ} (ha : 0 < a)
    (h1 : b ^ 2 ≤ a ^ 2 + h ^ 2 - 2 * a * h * c) (h2 : h ^ 2 ≤ a ^ 2 + b ^ 2) :
    h * c ≤ a := by
  nlinarith [ha]

private theorem tangent_sub_le_sub_mul_aux {l h c : ℝ} (hh : 0 ≤ h) (hc : c ≤ 1) :
    l - h ≤ l - h * c := by nlinarith

private theorem tangent_infDist_support_aux {A D n c y s : ℝ}
    (h : A ≤ D - n * (y - s) * c) : A ≤ D + -(n * c) * (y - s) := by linarith

private theorem tangent_infDist_support_aux' {A D n c y s : ℝ}
    (h : A ≤ D - n * (s - y) * (-1 * c)) : A ≤ D + -(n * c) * (y - s) := by linarith

private theorem tangent_superlevel_aux {t A D F α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α + β = 1) (hA : t ≤ A) (hD : t ≤ D) (hkey : α * A + β * D ≤ F) :
    t ≤ F := by
  have h1 : 0 ≤ α * (A - t) := mul_nonneg hα (sub_nonneg.2 hA)
  have h2 : 0 ≤ β * (D - t) := mul_nonneg hβ (sub_nonneg.2 hD)
  have h3 : α * t + β * t = t := by linear_combination t * hsum
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

def HasOrthogonalBoundaryShiftTangent (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (C B : Set M) : Prop :=
  ∀ x ∈ C \ B, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ C \ B, dist x y < ρ →
    ∀ u w : TangentSpace I y, g.inner y u u = 1 → g.inner y w w = 1 →
      g.inner y u w = 0 →
      w ∈ sliceTangent I (maxSliceLocus I C) y →
      intrinsicGeodesic (I := I) g hEnorm y u (Metric.infDist y B) ∈ B →
      ∀ h : ℝ, 0 ≤ h → h < ρ →
        Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y w h) B
          ≤ Metric.infDist y B

omit [ConnectedSpace M] in
private theorem tangent_dist_intrinsicGeodesic_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {s t : ℝ} (hst : s ≤ t) :
    dist (intrinsicGeodesic (I := I) g hEnorm p v s)
        (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * (t - s) := by
  have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hst
  rw [← tangent_toReal_eq_dist (I := I)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]

omit [ConnectedSpace M] in
private theorem tangent_infDist_intrinsicGeodesic_of_minimizing
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {B : Set M} {x : M} {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B)
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ Metric.infDist x B) :
    dist x (intrinsicGeodesic (I := I) g hEnorm x u t) = t ∧
      Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x u t) B
        = Metric.infDist x B - t := by
  set l : ℝ := Metric.infDist x B with hldef
  set τ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x u with hτdef
  have hsp : Real.sqrt (g.inner x u u) = 1 := by rw [hu, Real.sqrt_one]
  have hτ0 : τ 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x u
  have hl0 : 0 ≤ l := Metric.infDist_nonneg
  have h1 : dist x (τ t) ≤ t := by
    have h := tangent_dist_intrinsicGeodesic_le (I := I) g hEnorm x u ht0
    rw [← hτdef, hτ0, hsp, one_mul, sub_zero] at h
    exact h
  have h2 : dist (τ t) (τ l) ≤ l - t := by
    have h := tangent_dist_intrinsicGeodesic_le (I := I) g hEnorm x u htl
    rw [← hτdef, hsp, one_mul] at h
    exact h
  have h3 : dist x (τ l) ≤ l := by
    have h := tangent_dist_intrinsicGeodesic_le (I := I) g hEnorm x u hl0
    rw [← hτdef, hτ0, hsp, one_mul, sub_zero] at h
    exact h
  have h4 : l ≤ dist x (τ l) := Metric.infDist_le_dist_of_mem hmem
  have h5 : dist x (τ l) ≤ dist x (τ t) + dist (τ t) (τ l) := dist_triangle _ _ _
  have hxt : dist x (τ t) = t := by linarith
  have htl' : dist (τ t) (τ l) = l - t := by linarith
  refine ⟨hxt, le_antisymm ?_ ?_⟩
  · have := Metric.infDist_le_dist_of_mem (x := τ t) hmem
    linarith [this, htl'.le, htl'.ge]
  · have h6 : Metric.infDist x B ≤ Metric.infDist (τ t) B + dist x (τ t) :=
      Metric.infDist_le_infDist_add_dist
    rw [hxt] at h6
    linarith

omit [ConnectedSpace M] in
private theorem tangent_exists_unit_direction_to_boundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {B : Set M} (hB : IsClosed B) (hBne : B.Nonempty) {x : M} (hx : x ∉ B) :
    0 < Metric.infDist x B ∧ ∃ u : TangentSpace I x, g.inner x u u = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B := by
  have hproper : ProperSpace M := ⟨soul_isCompact_closedBall (I := I) g hEnorm⟩
  obtain ⟨z, hz, hdist⟩ := hB.exists_infDist_eq_dist hBne x
  have hpos : 0 < dist x z := by
    rcases eq_or_lt_of_le (dist_nonneg : (0 : ℝ) ≤ dist x z) with h | h
    · exact absurd (by rw [dist_eq_zero.1 h.symm]; exact hz) hx
    · exact h
  obtain ⟨u, hu, huz⟩ := soul_unit_minimizing_initial (I := I) g hEnorm x z hpos
  refine ⟨by rw [hdist]; exact hpos, u, hu, ?_⟩
  rw [hdist, huz]
  exact hz


private theorem tangent_hinge_dist_sq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (o : M) (u v : TangentSpace I o) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hmin : dist o (intrinsicGeodesic (I := I) g hEnorm o u a) = a) :
    dist (intrinsicGeodesic (I := I) g hEnorm o u a)
        (intrinsicGeodesic (I := I) g hEnorm o v b) ^ 2
      ≤ a ^ 2 + b ^ 2 - 2 * a * b * g.inner o u v := by
  have hmin' : (riemannianEDist I o
      (intrinsicGeodesic (I := I) g hEnorm o u a)).toReal = a := by
    rw [tangent_toReal_eq_dist (I := I)]; exact hmin
  have h := complete_hinge_sq (I := I) g hEnorm hsec o u v a b ha hb hu hv hmin'
  rwa [tangent_toReal_eq_dist (I := I)] at h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_gInner_smul_left (g : SmoothRiemannianMetric I M) (p : M)
    (r : ℝ) (a b : TangentSpace I p) : g.inner p (r • a) b = r * g.inner p a b := by
  rw [(g.inner p).map_smul r a, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_gInner_smul_right (g : SmoothRiemannianMetric I M) (p : M)
    (r : ℝ) (a b : TangentSpace I p) : g.inner p a (r • b) = r * g.inner p a b := by
  rw [(g.inner p a).map_smul r b, smul_eq_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_gInner_sub_left (g : SmoothRiemannianMetric I M) (p : M)
    (a b d : TangentSpace I p) :
    g.inner p (a - b) d = g.inner p a d - g.inner p b d := by
  rw [ContinuousLinearMap.map_sub₂]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_gInner_sub_right (g : SmoothRiemannianMetric I M) (p : M)
    (a b d : TangentSpace I p) :
    g.inner p a (b - d) = g.inner p a b - g.inner p a d := by
  rw [(g.inner p a).map_sub]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_gInner_unit_sq_le_one (g : SmoothRiemannianMetric I M) {p : M}
    {a b : TangentSpace I p} (ha : g.inner p a a = 1) (hb : g.inner p b b = 1) :
    g.inner p a b ^ 2 ≤ 1 := by
  have hexp : g.inner p (b - g.inner p a b • a) (b - g.inner p a b • a)
      = 1 - g.inner p a b ^ 2 := by
    simp only [tangent_gInner_sub_left, tangent_gInner_sub_right, tangent_gInner_smul_left,
      tangent_gInner_smul_right, ha, hb, g.symm p b a]
    ring
  have hnn := gInner_self_nonneg (I := I) g p (b - g.inner p a b • a)
  rw [hexp] at hnn
  linarith

omit [ConnectedSpace M] in
private theorem tangent_exists_radial_dist_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {u : TangentSpace I p}, g.inner p u u = 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ < ρ →
        dist p (intrinsicGeodesic (I := I) g hEnorm p u δ) = δ := by
  obtain ⟨ρ, hρ, hradial⟩ := radial_riemannianEDist_eq_of_small (I := I) g hEnorm p
  refine ⟨ρ, hρ, ?_⟩
  intro u hu δ hδ0 hδ
  have h := hradial hu hδ0 hδ
  rw [expMapIntrinsic_def, intrinsicGeodesic_smul] at h
  rw [← tangent_toReal_eq_dist (I := I), h, ENNReal.toReal_ofReal hδ0]



omit [ConnectedSpace M] in
private theorem tangent_mem_sliceTangent_of_minimizing
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hBC : B ⊆ C)
    (hCB : C \ B = maxSliceLocus I C) {x : M} (hx : x ∈ C \ B)
    {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B) :
    u ∈ sliceTangent I (maxSliceLocus I C) x := by
  have hτ0 : intrinsicGeodesic (I := I) g hEnorm x u 0 = x :=
    intrinsicGeodesic_zero (I := I) g hEnorm x u
  have hlpos : 0 < Metric.infDist x B := by
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := B)) with hzero | hpos
    · exfalso
      apply hx.2
      rw [← hzero, hτ0] at hmem
      exact hmem
    · exact hpos
  have hτC : MapsTo (intrinsicGeodesic (I := I) g hEnorm x u)
      (Icc (0 : ℝ) (Metric.infDist x B)) C :=
    hconv hlpos.le ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm x u).isGeodesicOn _)
      (intrinsicGeodesic_continuous (I := I) g hEnorm x u).continuousOn
      (by rw [hτ0]; exact hx.1) (hBC hmem)
  refine mem_sliceTangent_of_isInnerDirection (g := g) (hEnorm := hEnorm) (C := C) ?_
  refine isInnerDirection_iff.2 ?_
  filter_upwards [Ioo_mem_nhdsGT hlpos] with s hs
  rw [← hCB]
  refine ⟨hτC ⟨hs.1.le, hs.2.le⟩, fun hsB => ?_⟩
  have h := (tangent_infDist_intrinsicGeodesic_of_minimizing (I := I) g hEnorm hu hmem
    hs.1.le hs.2.le).2
  rw [Metric.infDist_zero_of_mem hsB] at h
  linarith [hs.2]



private theorem tangent_infDist_step_of_inner_nonpos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hBC : B ⊆ C)
    (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    {x : M} (hx : x ∈ C \ B)
    {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B)
    {e : TangentSpace I x} (he : g.inner x e e = 1)
    (heT : e ∈ sliceTangent I (maxSliceLocus I C) x)
    (hcnonpos : g.inner x u e ≤ 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x e h) B
        ≤ Metric.infDist x B - h * g.inner x u e := by
  obtain ⟨ρ₀, hρ₀, hshiftx⟩ := hshift x hx
  obtain ⟨ρ₁, hρ₁, hradx⟩ := tangent_exists_radial_dist_radius (I := I) g hEnorm x
  have huT : u ∈ sliceTangent I (maxSliceLocus I C) x :=
    tangent_mem_sliceTangent_of_minimizing (I := I) g hEnorm hconv hBC hCB hx hu hmem
  set c : ℝ := g.inner x u e with hcdef
  have hsmul₂ : ∀ (r : ℝ) (a b : TangentSpace I x),
      g.inner x (r • a) b = r * g.inner x a b := by
    intro r a b
    rw [(g.inner x).map_smul r a, smul_apply, smul_eq_mul]
  have hsmulr : ∀ (r : ℝ) (a b : TangentSpace I x),
      g.inner x a (r • b) = r * g.inner x a b := by
    intro r a b
    rw [(g.inner x a).map_smul r b, smul_eq_mul]
  have hsub₂ : ∀ (a b d : TangentSpace I x),
      g.inner x (a - b) d = g.inner x a d - g.inner x b d := by
    intro a b d
    rw [ContinuousLinearMap.map_sub₂]
  have hsubr : ∀ (a b d : TangentSpace I x),
      g.inner x a (b - d) = g.inner x a b - g.inner x a d := by
    intro a b d
    rw [(g.inner x a).map_sub]
  have hue : g.inner x u e = c := hcdef.symm
  have heu : g.inner x e u = c := (g.symm x e u).trans hcdef.symm
  have hw2 : g.inner x (e - c • u) (e - c • u) = 1 - c ^ 2 := by
    simp only [hsub₂, hsubr, hsmul₂, hsmulr, he, hu, hue, heu]
    ring
  have hc2 : c ^ 2 ≤ 1 := by
    have hnn := gInner_self_nonneg (I := I) g x (e - c • u)
    rw [hw2] at hnn
    linarith
  set n : ℝ := Real.sqrt (1 - c ^ 2) with hndef
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hnsq : n ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hn1 : n ≤ 1 := by nlinarith [sq_nonneg c]
  rcases eq_or_lt_of_le hn0 with hnzero | hnpos
  · have hn0' : n = 0 := hnzero.symm
    have hcsq : c ^ 2 = 1 := by
      have h := hnsq
      rw [hn0'] at h
      linear_combination h
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hcsq
    have hc1 : c = -1 := by
      rcases mul_eq_zero.1 hfac with h | h
      · linarith
      · linarith
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    have hdle : dist (intrinsicGeodesic (I := I) g hEnorm x e h) x ≤ h := by
      have hd := tangent_dist_intrinsicGeodesic_le (I := I) g hEnorm x e hh0.le
      rw [intrinsicGeodesic_zero (I := I) g hEnorm x e, he, Real.sqrt_one, one_mul,
        sub_zero] at hd
      rw [dist_comm]
      exact hd
    have htri := Metric.infDist_le_infDist_add_dist
      (x := intrinsicGeodesic (I := I) g hEnorm x e h) (y := x) (s := B)
    rw [hc1]
    linarith
  · have hne : n ≠ 0 := ne_of_gt hnpos
    set w : TangentSpace I x := n⁻¹ • (e - c • u) with hwdef
    have hw : g.inner x w w = 1 := by
      rw [hwdef, gInner_smul_self (I := I) g x, hw2, ← hnsq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hne)]
    have huw : g.inner x u w = 0 := by
      rw [hwdef, hsmulr, hsubr, hsmulr, hu, hue]
      ring
    have hwT : w ∈ sliceTangent I (maxSliceLocus I C) x := by
      rw [hwdef]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ heT (Submodule.smul_mem _ _ huT))
    have hwe : g.inner x w e = n := by
      have haux : g.inner x (e - c • u) e = n ^ 2 := by
        rw [hsub₂, hsmul₂, he, hue, hnsq]
        ring
      rw [hwdef, hsmul₂, haux, pow_two, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hδ : 0 < min ρ₀ ρ₁ := lt_min hρ₀ hρ₁
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    obtain ⟨hh0, hhδ⟩ := hh
    have hhρ₀ : h < ρ₀ := lt_of_lt_of_le hhδ (min_le_left _ _)
    have hhρ₁ : h < ρ₁ := lt_of_lt_of_le hhδ (min_le_right _ _)
    have hhn0 : 0 < h * n := mul_pos hh0 hnpos
    have hhnle : h * n ≤ h := by nlinarith
    have hshiftbound :
        Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x w (h * n)) B
          ≤ Metric.infDist x B :=
      hshiftx x hx (by simpa using hρ₀) u w hu hw huw hwT hmem (h * n) hhn0.le
        (lt_of_le_of_lt hhnle hhρ₀)
    have hminw : dist x (intrinsicGeodesic (I := I) g hEnorm x w (h * n)) = h * n :=
      hradx hw hhn0.le (lt_of_le_of_lt hhnle hhρ₁)
    have hhinge := tangent_hinge_dist_sq (I := I) g hEnorm hsec x w e hhn0 hh0 hw he hminw
    rw [hwe] at hhinge
    have hnn : (0 : ℝ) ≤ h * (-c) := mul_nonneg hh0.le (by linarith)
    have heqq : (h * n) ^ 2 + h ^ 2 - 2 * (h * n) * h * n = (h * (-c)) ^ 2 := by
      linear_combination (-h ^ 2) * hnsq
    have hsq : dist (intrinsicGeodesic (I := I) g hEnorm x w (h * n))
        (intrinsicGeodesic (I := I) g hEnorm x e h) ^ 2 ≤ (h * (-c)) ^ 2 :=
      hhinge.trans_eq heqq
    have hdle : dist (intrinsicGeodesic (I := I) g hEnorm x w (h * n))
        (intrinsicGeodesic (I := I) g hEnorm x e h) ≤ h * (-c) := by
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hnn] at hroot
    have hfinal := Metric.infDist_le_infDist_add_dist
      (x := intrinsicGeodesic (I := I) g hEnorm x e h)
      (y := intrinsicGeodesic (I := I) g hEnorm x w (h * n)) (s := B)
    rw [dist_comm] at hfinal
    linarith

private theorem tangent_exists_perp_unit_of_local_min
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {y q : M} {u : TangentSpace I y} (hu : g.inner y u u = 1)
    (hpos : 0 < dist y q)
    (hloc : ∀ᶠ s in 𝓝 (0 : ℝ),
      dist q y ≤ dist q (intrinsicGeodesic (I := I) g hEnorm y u s)) :
    ∃ w : TangentSpace I y, g.inner y w w = 1 ∧ g.inner y u w = 0 ∧
      intrinsicGeodesic (I := I) g hEnorm y w (dist y q) = q := by
  obtain ⟨W, hW, hWq⟩ := soul_unit_minimizing_initial (I := I) g hEnorm y q hpos
  set d : ℝ := dist y q with hddef
  refine ⟨W, hW, ?_, hWq⟩
  have hsmulr : ∀ (r : ℝ) (a b : TangentSpace I y),
      g.inner y a (r • b) = r * g.inner y a b := by
    intro r a b
    rw [(g.inner y a).map_smul r b, smul_eq_mul]
  have hmin : dist y (intrinsicGeodesic (I := I) g hEnorm y W d) = d := by rw [hWq]
  have hqy : dist q y = d := by rw [hddef, dist_comm]
  obtain ⟨δ, hδ, hδloc⟩ := Metric.eventually_nhds_iff.1 hloc
  have key : ∀ v : TangentSpace I y, g.inner y v v = 1 →
      (∀ s : ℝ, 0 < s → s < δ →
        dist q y ≤ dist q (intrinsicGeodesic (I := I) g hEnorm y v s)) →
      g.inner y W v ≤ 0 := by
    intro v hv hcond
    by_contra hcon
    rw [not_le] at hcon
    set s : ℝ := min (δ / 2) (d * g.inner y W v) with hsdef
    have hs0 : 0 < s := lt_min (by linarith) (mul_pos hpos hcon)
    have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsdk : s ≤ d * g.inner y W v := min_le_right _ _
    have hhinge := tangent_hinge_dist_sq (I := I) g hEnorm hsec y W v hpos hs0 hW hv hmin
    rw [hWq] at hhinge
    have hge := hcond s hs0 hsδ
    have hsq : d ^ 2 ≤ dist q (intrinsicGeodesic (I := I) g hEnorm y v s) ^ 2 := by
      have h1 : d ≤ dist q (intrinsicGeodesic (I := I) g hEnorm y v s) := by
        rw [← hqy]; exact hge
      nlinarith [hpos.le, h1]
    have h2 : 2 * d * s * g.inner y W v ≤ s ^ 2 := by nlinarith [hhinge, hsq]
    have h3 : s ^ 2 ≤ s * (d * g.inner y W v) := by nlinarith [hsdk, hs0.le]
    nlinarith [mul_pos (mul_pos hpos hs0) hcon]
  have hpos1 : g.inner y W u ≤ 0 := by
    refine key u hu fun s hs0 hsδ => hδloc ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hsδ
  have hneg1 : g.inner y W ((-1 : ℝ) • u) ≤ 0 := by
    refine key ((-1 : ℝ) • u) ?_ fun s hs0 hsδ => ?_
    · rw [gInner_smul_self (I := I) g y, hu]
      norm_num
    · have hgeo : intrinsicGeodesic (I := I) g hEnorm y ((-1 : ℝ) • u) s
          = intrinsicGeodesic (I := I) g hEnorm y u (-s) := by
        rw [intrinsicGeo_smul_apply (I := I) g hEnorm y u (-1) s]
        norm_num
      rw [hgeo]
      refine hδloc ?_
      rw [Real.dist_eq, sub_zero, abs_of_neg (neg_neg_iff_pos.mpr hs0), neg_neg]
      exact hsδ
  rw [hsmulr] at hneg1
  have hzero : g.inner y W u = 0 := by linarith
  rw [g.symm y u W]
  exact hzero

private theorem tangent_infDist_step_of_inner_pos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hBC : B ⊆ C)
    (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    {x : M} (hx : x ∈ C \ B)
    {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B)
    {e : TangentSpace I x} (he : g.inner x e e = 1)
    (hcore : ∀ᶠ h in 𝓝[>] (0 : ℝ), intrinsicGeodesic (I := I) g hEnorm x e h ∈ C \ B)
    (hcpos : 0 < g.inner x u e) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x e h) B
        ≤ Metric.infDist x B - h * g.inner x u e := by
  have hlpos : 0 < Metric.infDist x B := by
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := B)) with hzero | hposl
    · exfalso
      apply hx.2
      rw [← hzero, intrinsicGeodesic_zero (I := I) g hEnorm x u] at hmem
      exact hmem
    · exact hposl
  have hc1 : g.inner x u e ≤ 1 := by
    have h := tangent_gInner_unit_sq_le_one (I := I) g hu he
    nlinarith
  obtain ⟨ρ₀, hρ₀, hshiftx⟩ := hshift x hx
  obtain ⟨ρ₁, hρ₁, hradx⟩ := tangent_exists_radial_dist_radius (I := I) g hEnorm x
  set l : ℝ := Metric.infDist x B with hldef
  set c : ℝ := g.inner x u e with hcdef
  set τ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x u with hτdef
  have hτ0 : τ 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x u
  have hτcont : Continuous τ := intrinsicGeodesic_continuous (I := I) g hEnorm x u
  have hτfacts : ∀ t : ℝ, 0 ≤ t → t ≤ l →
      dist x (τ t) = t ∧ Metric.infDist (τ t) B = l - t := fun t ht0 htl =>
    tangent_infDist_intrinsicGeodesic_of_minimizing (I := I) g hEnorm hu hmem ht0 htl
  have hτC : ∀ t ∈ Icc (0 : ℝ) l, τ t ∈ C := by
    have h0 : intrinsicGeodesic (I := I) g hEnorm x u 0 ∈ C := by
      rw [intrinsicGeodesic_zero (I := I) g hEnorm x u]
      exact hx.1
    have hlc : intrinsicGeodesic (I := I) g hEnorm x u l ∈ C := hBC hmem
    exact fun t ht => hconv hlpos.le
      ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm x u).isGeodesicOn _)
      hτcont.continuousOn h0 hlc ht
  have hτshift : ∀ t₀ s : ℝ, intrinsicGeodesic (I := I) g hEnorm (τ t₀)
      (curveVelocity (I := I) τ t₀) s = τ (s + t₀) := fun t₀ s =>
    (congrFun (intrinsicGeodesic_continuation (I := I) g hEnorm x u t₀) s).symm
  have hτvel : ∀ t₀ : ℝ, g.inner (τ t₀) (curveVelocity (I := I) τ t₀)
      (curveVelocity (I := I) τ t₀) = 1 := fun t₀ =>
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm x u t₀).trans hu
  have hδpos : 0 < min (min (ρ₀ / 4) ρ₁) (l / 4) :=
    lt_min (lt_min (by linarith) hρ₁) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hδpos, hcore] with h hh hzcore
  obtain ⟨hh0, hhδ⟩ := hh
  have hhρ₀ : h < ρ₀ / 4 := lt_of_lt_of_le hhδ ((min_le_left _ _).trans (min_le_left _ _))
  have hhρ₁ : h < ρ₁ := lt_of_lt_of_le hhδ ((min_le_left _ _).trans (min_le_right _ _))
  have hhl : h < l / 4 := lt_of_lt_of_le hhδ (min_le_right _ _)
  set z : M := intrinsicGeodesic (I := I) g hEnorm x e h with hzdef
  have hxz : dist x z = h := hradx he hh0.le hhρ₁
  have hcontf : ContinuousOn (fun t => dist z (τ t)) (Icc 0 l) :=
    (continuous_const.dist hτcont).continuousOn
  obtain ⟨t₀, ht₀mem, ht₀min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlpos.le) hcontf
  have ht₀0 : 0 ≤ t₀ := ht₀mem.1
  have ht₀l : t₀ ≤ l := ht₀mem.2
  have hxt₀ : dist x (τ t₀) = t₀ := (hτfacts t₀ ht₀0 ht₀l).1
  have hψt₀ : Metric.infDist (τ t₀) B = l - t₀ := (hτfacts t₀ ht₀0 ht₀l).2
  set r : ℝ := dist z (τ t₀) with hrdef
  have hrnn : 0 ≤ r := by rw [hrdef]; exact dist_nonneg
  have hmin0 : dist z (τ t₀) ≤ dist z (τ 0) := ht₀min ⟨le_rfl, hlpos.le⟩
  have hzτ0 : dist z (τ 0) = h := by rw [hτ0, dist_comm]; exact hxz
  have hr_le_h : r ≤ h := by rw [hrdef]; exact hmin0.trans hzτ0.le
  have ht₀_le : t₀ ≤ 2 * h := by
    have htri : dist x (τ t₀) ≤ dist x z + dist z (τ t₀) := dist_triangle _ _ _
    rw [hxt₀, hxz] at htri
    linarith
  have ht₀pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀0 with hzero | hposi
    · exfalso
      have hr_eq : r = h := by rw [hrdef, ← hzero]; exact hzτ0
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min l (h * c) := ⟨_, rfl⟩
      have hspos : 0 < s := by rw [hs]; exact lt_min hlpos (mul_pos hh0 hcpos)
      have hsl : s ≤ l := by rw [hs]; exact min_le_left _ _
      have hshc : s ≤ h * c := by rw [hs]; exact min_le_right _ _
      have hminu : dist x (τ s) = s := (hτfacts s hspos.le hsl).1
      have hhinge : dist (τ s) z ^ 2 ≤ s ^ 2 + h ^ 2 - 2 * s * h * c :=
        tangent_hinge_dist_sq (I := I) g hEnorm hsec x u e hspos hh0 hu he hminu
      rw [dist_comm (τ s) z] at hhinge
      have hmins : r ≤ dist z (τ s) := by rw [hrdef]; exact ht₀min ⟨hspos.le, hsl⟩
      have hge : h ≤ dist z (τ s) := hr_eq ▸ hmins
      exact tangent_hinge_foot_start_aux hspos hh0 hcpos hge hshc hhinge
    · exact hposi
  have ht₀lt : t₀ < l := by linarith
  rcases eq_or_lt_of_le hrnn with hr0 | hrpos
  · have hzeq : z = τ t₀ := by
      have hd0 : dist z (τ t₀) = 0 := by rw [← hrdef]; exact hr0.symm
      exact dist_eq_zero.1 hd0
    have ht₀h : t₀ = h := by
      have hxz' := hxz
      rw [hzeq, hxt₀] at hxz'
      exact hxz'
    rw [hzeq, hψt₀, ht₀h]
    exact tangent_sub_le_sub_mul_aux hh0.le hc1
  · have hrz : 0 < dist (τ t₀) z := by rw [dist_comm, ← hrdef]; exact hrpos
    have hdrz : dist (τ t₀) z = r := by rw [dist_comm, ← hrdef]
    obtain ⟨W, hW, hWz⟩ := soul_unit_minimizing_initial (I := I) g hEnorm (τ t₀) z hrz
    rw [hdrz] at hWz
    have hminW : dist (τ t₀) (intrinsicGeodesic (I := I) g hEnorm (τ t₀) W r) = r := by
      rw [hWz]; exact hdrz
    have hWcv : g.inner (τ t₀) W (curveVelocity (I := I) τ t₀) ≤ 0 := by
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min ((l - t₀) / 2)
          (r * g.inner (τ t₀) W (curveVelocity (I := I) τ t₀)) := ⟨_, rfl⟩
      have hs0 : 0 < s := by
        rw [hs]; exact lt_min (by linarith) (mul_pos hrpos hcon)
      have hsl : s ≤ (l - t₀) / 2 := by rw [hs]; exact min_le_left _ _
      have hsr : s ≤ r * g.inner (τ t₀) W (curveVelocity (I := I) τ t₀) := by
        rw [hs]; exact min_le_right _ _
      have hhinge : dist (intrinsicGeodesic (I := I) g hEnorm (τ t₀) W r)
          (intrinsicGeodesic (I := I) g hEnorm (τ t₀) (curveVelocity (I := I) τ t₀) s) ^ 2
            ≤ r ^ 2 + s ^ 2
              - 2 * r * s * g.inner (τ t₀) W (curveVelocity (I := I) τ t₀) :=
        tangent_hinge_dist_sq (I := I) g hEnorm hsec (τ t₀) W (curveVelocity (I := I) τ t₀)
          hrpos hs0 hW (hτvel t₀) hminW
      rw [hWz, hτshift t₀ s] at hhinge
      have hge : r ≤ dist z (τ (s + t₀)) := by
        rw [hrdef]
        exact ht₀min ⟨by linarith, by linarith⟩
      exact tangent_hinge_perp_aux hrpos hs0 hcon hge hsr hhinge
    have hnegcv : g.inner (τ t₀) ((-1 : ℝ) • curveVelocity (I := I) τ t₀)
        ((-1 : ℝ) • curveVelocity (I := I) τ t₀) = 1 := by
      rw [gInner_smul_self (I := I) g (τ t₀), hτvel t₀]
      norm_num
    have hbackeq : intrinsicGeodesic (I := I) g hEnorm (τ t₀)
        ((-1 : ℝ) • curveVelocity (I := I) τ t₀) t₀ = x := by
      rw [intrinsicGeo_smul_apply (I := I) g hEnorm (τ t₀) (curveVelocity (I := I) τ t₀) (-1) t₀,
        hτshift t₀ (-1 * t₀), show (-1 : ℝ) * t₀ + t₀ = 0 by ring, hτ0]
    have hminback : dist (τ t₀) (intrinsicGeodesic (I := I) g hEnorm (τ t₀)
        ((-1 : ℝ) • curveVelocity (I := I) τ t₀) t₀) = t₀ := by
      rw [hbackeq, dist_comm]; exact hxt₀
    have hhinge2 : dist x z ^ 2 ≤ t₀ ^ 2 + r ^ 2
        - 2 * t₀ * r * g.inner (τ t₀) ((-1 : ℝ) • curveVelocity (I := I) τ t₀) W := by
      have hraw := tangent_hinge_dist_sq (I := I) g hEnorm hsec (τ t₀)
        ((-1 : ℝ) • curveVelocity (I := I) τ t₀) W ht₀pos hrpos hnegcv hW hminback
      rwa [hbackeq, hWz] at hraw
    have hinner2 : g.inner (τ t₀) ((-1 : ℝ) • curveVelocity (I := I) τ t₀) W
        = -g.inner (τ t₀) W (curveVelocity (I := I) τ t₀) := by
      rw [tangent_gInner_smul_left, g.symm (τ t₀) (curveVelocity (I := I) τ t₀) W]
      ring
    rw [hinner2, hxz] at hhinge2
    have hpyth : h ^ 2 ≤ t₀ ^ 2 + r ^ 2 :=
      tangent_hinge_pyth_aux ht₀pos.le hrpos.le hWcv hhinge2
    have hhinge1 : dist (τ t₀) z ^ 2 ≤ t₀ ^ 2 + h ^ 2 - 2 * t₀ * h * c :=
      tangent_hinge_dist_sq (I := I) g hEnorm hsec x u e ht₀pos hh0 hu he hxt₀
    rw [hdrz] at hhinge1
    have ht₀ge : h * c ≤ t₀ := tangent_hinge_foot_lower_aux ht₀pos hhinge1 hpyth
    have hτt₀mem : τ t₀ ∈ C \ B := by
      refine ⟨hτC t₀ ⟨ht₀0, ht₀l⟩, fun hb => ?_⟩
      have hzero : Metric.infDist (τ t₀) B = 0 := Metric.infDist_zero_of_mem hb
      rw [hψt₀] at hzero
      linarith
    have hloc : ∀ᶠ s in 𝓝 (0 : ℝ),
        dist z (τ t₀) ≤ dist z (intrinsicGeodesic (I := I) g hEnorm (τ t₀)
          (curveVelocity (I := I) τ t₀) s) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -t₀ < (0 : ℝ))
        (by linarith : (0 : ℝ) < l - t₀)] with s hs
      rw [hτshift t₀ s]
      exact ht₀min ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨w, hw, hperp, hwz⟩ :=
      tangent_exists_perp_unit_of_local_min (I := I) g hEnorm hsec (hτvel t₀) hrz hloc
    rw [hdrz] at hwz
    have hrlt : r < l - t₀ := by linarith
    have hwsegC : MapsTo (intrinsicGeodesic (I := I) g hEnorm (τ t₀) w) (Icc (0 : ℝ) r) C :=
      hconv hrnn ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm (τ t₀) w).isGeodesicOn _)
        (intrinsicGeodesic_continuous (I := I) g hEnorm (τ t₀) w).continuousOn
        (by rw [intrinsicGeodesic_zero]; exact hτt₀mem.1) (by rw [hwz]; exact hzcore.1)
    have hwT : w ∈ sliceTangent I (maxSliceLocus I C) (τ t₀) := by
      refine mem_sliceTangent_of_isInnerDirection (g := g) (hEnorm := hEnorm) (C := C) ?_
      refine isInnerDirection_iff.2 ?_
      filter_upwards [Ioo_mem_nhdsGT hrpos] with s hs
      rw [← hCB]
      refine ⟨hwsegC ⟨hs.1.le, hs.2.le⟩, fun hmemB => ?_⟩
      have hdw := tangent_dist_intrinsicGeodesic_le (I := I) g hEnorm (τ t₀) w
        (s := 0) (t := s) hs.1.le
      rw [intrinsicGeodesic_zero, hw, Real.sqrt_one, one_mul, sub_zero] at hdw
      have hle := Metric.infDist_le_dist_of_mem (x := τ t₀) hmemB
      rw [hψt₀] at hle
      linarith [hs.2]
    have hmemB : intrinsicGeodesic (I := I) g hEnorm (τ t₀)
        (curveVelocity (I := I) τ t₀) (Metric.infDist (τ t₀) B) ∈ B := by
      rw [hψt₀, hτshift t₀ (l - t₀), show l - t₀ + t₀ = l by ring]
      exact hmem
    have hshiftres :
        Metric.infDist (intrinsicGeodesic (I := I) g hEnorm (τ t₀) w r) B
          ≤ Metric.infDist (τ t₀) B :=
      hshiftx (τ t₀) hτt₀mem (by rw [hxt₀]; linarith)
        (curveVelocity (I := I) τ t₀) w (hτvel t₀) hw hperp hwT hmemB r hrnn
        (by linarith)
    rw [hwz, hψt₀] at hshiftres
    linarith

private theorem tangent_infDist_step
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hBC : B ⊆ C)
    (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    {x : M} (hx : x ∈ C \ B)
    {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B)
    {e : TangentSpace I x} (he : g.inner x e e = 1)
    (hcore : ∀ᶠ h in 𝓝[>] (0 : ℝ), intrinsicGeodesic (I := I) g hEnorm x e h ∈ C \ B) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x e h) B
        ≤ Metric.infDist x B - h * g.inner x u e := by
  rcases le_or_gt (g.inner x u e) 0 with hc | hc
  · have heT : e ∈ sliceTangent I (maxSliceLocus I C) x := by
      refine mem_sliceTangent_of_isInnerDirection (g := g) (hEnorm := hEnorm) (C := C) ?_
      refine isInnerDirection_iff.2 ?_
      filter_upwards [hcore] with s hs
      rwa [← hCB]
    exact tangent_infDist_step_of_inner_nonpos (I := I) g hEnorm hsec hconv hBC hCB hshift
      hx hu hmem he heT hc
  · exact tangent_infDist_step_of_inner_pos (I := I) g hEnorm hsec hconv hBC hCB hshift
      hx hu hmem he hcore hc

omit [ConnectedSpace M] in
private theorem tangent_geodesicSegment_eqOn_intrinsic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {gamma : ℝ → M} {a b : ℝ} (hab : a < b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g gamma (Icc a b))
    (hcont : ContinuousOn gamma (Icc a b)) :
    ∃ (q : M) (v : TangentSpace I q) (r : ℝ),
      EqOn gamma (fun t => intrinsicGeodesic (I := I) g hEnorm q v (t - r)) (Icc a b) := by
  let r : ℝ := (a + b) / 2
  let delta : ℝ → M := fun t => gamma (t + r)
  let q : M := delta 0
  let v : TangentSpace I q := mfderiv 𝓘(ℝ, ℝ) I delta 0 1
  let eta := intrinsicGeodesic (I := I) g hEnorm q v
  have hrleft : a < r := by dsimp [r]; linarith
  have hrright : r < b := by dsimp [r]; linarith
  have hmap : MapsTo (fun t : ℝ => t + r) (Icc (a - r) (b - r)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hdcont : ContinuousOn delta (Icc (a - r) (b - r)) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn hmap
  have hdgeo : Geodesic.IsGeodesicOn (I := I) g delta (Ioo (a - r) (b - r)) := by
    have h := Geodesic.isGeodesicOn_comp_affine (I := I) (c := 1) (d := r) hgeo
    intro t ht
    simpa only [one_mul] using h t (by
      change 1 * t + r ∈ Icc a b
      simpa only [one_mul] using hmap (Ioo_subset_Icc_self ht))
  have heq : EqOn delta eta (Ioo (a - r) (b - r)) := by
    apply geo_eqOn_of_initial (I := I) g isOpen_Ioo isPreconnected_Ioo
      (show (0 : ℝ) ∈ Ioo (a - r) (b - r) by constructor <;> linarith)
      hdgeo ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm q v).isGeodesicOn _)
      (hdcont.mono Ioo_subset_Icc_self)
      (intrinsicGeodesic_continuous g hEnorm q v).continuousOn
    · exact (intrinsicGeodesic_zero (I := I) g hEnorm q v).symm
    · exact (intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q v).symm
  have heqClosed : EqOn delta eta (Icc (a - r) (b - r)) := by
    apply heq.of_subset_closure hdcont
      (intrinsicGeodesic_continuous g hEnorm q v).continuousOn Ioo_subset_Icc_self
    rw [closure_Ioo (by linarith : a - r ≠ b - r)]
  refine ⟨q, v, r, ?_⟩
  intro t ht
  have ht' : t - r ∈ Icc (a - r) (b - r) := by constructor <;> linarith [ht.1, ht.2]
  simpa only [delta, sub_add_cancel] using heqClosed ht'

private theorem tangent_exists_local_upper_support
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hB : IsClosed B)
    (hBne : B.Nonempty) (hBC : B ⊆ C) (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) C)
    (hIoo : ∀ t ∈ Ioo a b, γ t ∉ B) {s : ℝ} (hs : s ∈ Ioo a b) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 s,
      Metric.infDist (γ y) B ≤ Metric.infDist (γ s) B + c * (y - s) := by
  obtain ⟨q, v, r, heq⟩ :=
    tangent_geodesicSegment_eqOn_intrinsic (I := I) g hEnorm hab hgeo hcont
  set σ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q v with hσdef
  have hγeq : ∀ y ∈ Icc a b, γ y = σ (y - r) := fun y hy => heq hy
  have hγs : γ s = σ (s - r) := hγeq s (Ioo_subset_Icc_self hs)
  have hsB : γ s ∉ B := hIoo s hs
  have hsB' : σ (s - r) ∉ B := by rw [← hγs]; exact hsB
  have hxC : σ (s - r) ∈ C := by
    rw [← hγs]; exact hmaps (Ioo_subset_Icc_self hs)
  have hx : σ (s - r) ∈ C \ B := ⟨hxC, hsB'⟩
  rw [hγs]
  rcases eq_or_lt_of_le (gInner_self_nonneg (I := I) g q v) with hv0 | hvpos
  · have hveq : v = 0 := by
      by_contra hne
      exact absurd hv0.symm (ne_of_gt (g.pos q v hne))
    have hσconst : ∀ t : ℝ, σ t = q := by
      intro t
      have hz := intrinsicGeo_smul_apply (I := I) g hEnorm q (0 : TangentSpace I q) 0 t
      rw [smul_zero, zero_mul, intrinsicGeodesic_zero] at hz
      rw [hσdef, hveq]
      exact hz
    refine ⟨0, ?_⟩
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    rw [hγeq y (Ioo_subset_Icc_self hy), hσconst (y - r), hσconst (s - r)]
    simp
  · have hn : 0 < Real.sqrt (g.inner q v v) := Real.sqrt_pos.mpr hvpos
    obtain ⟨n, hndef⟩ : ∃ n : ℝ, n = Real.sqrt (g.inner q v v) := ⟨_, rfl⟩
    rw [← hndef] at hn
    have hnne : n ≠ 0 := ne_of_gt hn
    have hnsq : n ^ 2 = g.inner q v v := by rw [hndef]; exact Real.sq_sqrt hvpos.le
    have hcvsq : g.inner (σ (s - r)) (curveVelocity (I := I) σ (s - r))
        (curveVelocity (I := I) σ (s - r)) = n ^ 2 := by
      rw [hnsq]
      exact intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q v (s - r)
    have he : g.inner (σ (s - r)) (n⁻¹ • curveVelocity (I := I) σ (s - r))
        (n⁻¹ • curveVelocity (I := I) σ (s - r)) = 1 := by
      rw [gInner_smul_self (I := I) g (σ (s - r)), hcvsq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hnne)]
    have hgeoe : ∀ t : ℝ, intrinsicGeodesic (I := I) g hEnorm (σ (s - r))
        (n⁻¹ • curveVelocity (I := I) σ (s - r)) t = σ (n⁻¹ * t + (s - r)) := by
      intro t
      rw [intrinsicGeo_smul_apply (I := I) g hEnorm (σ (s - r))
        (curveVelocity (I := I) σ (s - r)) n⁻¹ t]
      exact (congrFun (intrinsicGeodesic_continuation (I := I) g hEnorm q v (s - r))
        (n⁻¹ * t)).symm
    have hnege : g.inner (σ (s - r))
        ((-1 : ℝ) • (n⁻¹ • curveVelocity (I := I) σ (s - r)))
        ((-1 : ℝ) • (n⁻¹ • curveVelocity (I := I) σ (s - r))) = 1 := by
      rw [gInner_smul_self (I := I) g (σ (s - r)), he]
      norm_num
    have hgeone : ∀ t : ℝ, intrinsicGeodesic (I := I) g hEnorm (σ (s - r))
        ((-1 : ℝ) • (n⁻¹ • curveVelocity (I := I) σ (s - r))) t
          = σ (n⁻¹ * (-1 * t) + (s - r)) := by
      intro t
      rw [intrinsicGeo_smul_apply (I := I) g hEnorm (σ (s - r))
        (n⁻¹ • curveVelocity (I := I) σ (s - r)) (-1) t, hgeoe (-1 * t)]
    have hcoree : ∀ᶠ t in 𝓝[>] (0 : ℝ), intrinsicGeodesic (I := I) g hEnorm (σ (s - r))
        (n⁻¹ • curveVelocity (I := I) σ (s - r)) t ∈ C \ B := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < n * (b - s) from
        mul_pos hn (by linarith [hs.2]))] with t ht
      have hmemIoo : n⁻¹ * t + s ∈ Ioo a b := by
        constructor
        · have : 0 < n⁻¹ * t := mul_pos (inv_pos.2 hn) ht.1
          linarith [hs.1]
        · have h1 : n⁻¹ * t < b - s :=
            calc n⁻¹ * t < n⁻¹ * (n * (b - s)) :=
                  mul_lt_mul_of_pos_left ht.2 (inv_pos.2 hn)
              _ = b - s := by field_simp
          linarith
      have hshow : n⁻¹ * t + (s - r) = (n⁻¹ * t + s) - r := by ring
      rw [hgeoe t, hshow, ← hγeq _ (Ioo_subset_Icc_self hmemIoo)]
      exact ⟨hmaps (Ioo_subset_Icc_self hmemIoo), hIoo _ hmemIoo⟩
    have hcorene : ∀ᶠ t in 𝓝[>] (0 : ℝ), intrinsicGeodesic (I := I) g hEnorm (σ (s - r))
        ((-1 : ℝ) • (n⁻¹ • curveVelocity (I := I) σ (s - r))) t ∈ C \ B := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < n * (s - a) from
        mul_pos hn (by linarith [hs.1]))] with t ht
      have hmemIoo : s - n⁻¹ * t ∈ Ioo a b := by
        constructor
        · have h1 : n⁻¹ * t < s - a :=
            calc n⁻¹ * t < n⁻¹ * (n * (s - a)) :=
                  mul_lt_mul_of_pos_left ht.2 (inv_pos.2 hn)
              _ = s - a := by field_simp
          linarith
        · have : 0 < n⁻¹ * t := mul_pos (inv_pos.2 hn) ht.1
          linarith [hs.2]
      have hshow : n⁻¹ * (-1 * t) + (s - r) = (s - n⁻¹ * t) - r := by ring
      rw [hgeone t, hshow, ← hγeq _ (Ioo_subset_Icc_self hmemIoo)]
      exact ⟨hmaps (Ioo_subset_Icc_self hmemIoo), hIoo _ hmemIoo⟩
    obtain ⟨hlpos, u, hu, humem⟩ :=
      tangent_exists_unit_direction_to_boundary (I := I) g hEnorm hB hBne hsB'
    have hstep1 := tangent_infDist_step (I := I) g hEnorm hsec hconv hBC hCB hshift hx hu
      humem he hcoree
    have hstep2 := tangent_infDist_step (I := I) g hEnorm hsec hconv hBC hCB hshift hx hu
      humem hnege hcorene
    obtain ⟨δ₁, hδ₁, hP₁⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hstep1)
    obtain ⟨δ₂, hδ₂, hP₂⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hstep2)
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ,
        ε = min (min (s - a) (b - s)) (min δ₁ δ₂ / n) := ⟨_, rfl⟩
    have hεa : ε ≤ s - a := by rw [hεdef]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hεb : ε ≤ b - s := by rw [hεdef]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hεδ : ε ≤ min δ₁ δ₂ / n := by rw [hεdef]; exact min_le_right _ _
    have hε : 0 < ε := by
      rw [hεdef]
      exact lt_min (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
        (div_pos (lt_min hδ₁ hδ₂) hn)
    have hndiv : n * (min δ₁ δ₂ / n) = min δ₁ δ₂ := by field_simp
    refine ⟨-(n * g.inner (σ (s - r)) u (n⁻¹ • curveVelocity (I := I) σ (s - r))), ?_⟩
    filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)]
      with y hy
    have hyab : y ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hγeq y hyab]
    rcases lt_trichotomy y s with hlt | hyeq | hgt
    · have hh0 : (0 : ℝ) < n * (s - y) := mul_pos hn (by linarith)
      have hlt2 : n * (s - y) < min δ₁ δ₂ := by
        have h1 : s - y < min δ₁ δ₂ / n := lt_of_lt_of_le (by linarith [hy.1]) hεδ
        have h2 := mul_lt_mul_of_pos_left h1 hn
        rwa [hndiv] at h2
      have hres := hP₂ (y := n * (s - y)) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact lt_of_lt_of_le hlt2 (min_le_right _ _)) hh0
      rw [hgeone, tangent_gInner_smul_right,
        show n⁻¹ * (-1 * (n * (s - y))) + (s - r) = y - r by
          rw [show (-1 : ℝ) * (n * (s - y)) = n * (-1 * (s - y)) by ring,
            inv_mul_cancel_left₀ hnne]; ring] at hres
      exact tangent_infDist_support_aux' hres
    · rw [hyeq, sub_self, mul_zero, add_zero]
    · have hh0 : (0 : ℝ) < n * (y - s) := mul_pos hn (by linarith)
      have hlt2 : n * (y - s) < min δ₁ δ₂ := by
        have h1 : y - s < min δ₁ δ₂ / n := lt_of_lt_of_le (by linarith [hy.2]) hεδ
        have h2 := mul_lt_mul_of_pos_left h1 hn
        rwa [hndiv] at h2
      have hres := hP₁ (y := n * (y - s)) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact lt_of_lt_of_le hlt2 (min_le_left _ _)) hh0
      rw [hgeoe, show n⁻¹ * (n * (y - s)) + (s - r) = y - r by
        rw [inv_mul_cancel_left₀ hnne]; ring] at hres
      exact tangent_infDist_support_aux hres

theorem concaveOn_infDist_boundary_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hB : IsClosed B)
    (hBne : B.Nonempty) (hBC : B ⊆ C) (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    (hcore : HasOpenCore (I := I) g C B)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) C) :
    ConcaveOn ℝ (Icc a b) (fun s => Metric.infDist (γ s) B) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · refine ⟨convex_Icc a a, ?_⟩
    intro p hp z hz α β hα hβ hsum
    have hpa : p = a := le_antisymm hp.2 hp.1
    have hza : z = a := le_antisymm hz.2 hz.1
    rw [hpa, hza]
    have hpt : α • a + β • a = a := by
      simp only [smul_eq_mul]
      linear_combination a * hsum
    rw [hpt]
    simp only [smul_eq_mul]
    have hone : α * Metric.infDist (γ a) B + β * Metric.infDist (γ a) B
        = Metric.infDist (γ a) B := by
      linear_combination Metric.infDist (γ a) B * hsum
    linarith
  · refine concaveOn_of_linear_upper_support (convex_Icc a b)
      ((Metric.continuous_infDist_pt B).comp_continuousOn hcont) ?_
    intro s hs
    rw [interior_Icc] at hs
    by_cases hex : ∃ t ∈ Icc a b, γ t ∉ B
    · exact tangent_exists_local_upper_support (I := I) g hEnorm hsec hconv hB hBne hBC
        hCB hshift hab' hgeo hcont hmaps (hcore hab hgeo hcont hmaps hex) hs
    · have hall : ∀ t ∈ Icc a b, γ t ∈ B := by
        intro t ht
        by_contra hb
        exact hex ⟨t, ht, hb⟩
      refine ⟨0, ?_⟩
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      rw [Metric.infDist_zero_of_mem (hall y (Ioo_subset_Icc_self hy)),
        Metric.infDist_zero_of_mem (hall s (Ioo_subset_Icc_self hs))]
      simp

theorem concaveOn_infDist_intrinsicGeodesic_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hB : IsClosed B)
    (hBne : B.Nonempty) (hBC : B ⊆ C) (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    (hcore : HasOpenCore (I := I) g C B)
    (q : M) (v : TangentSpace I q) {a b : ℝ} (hab : a ≤ b)
    (hmaps : MapsTo (intrinsicGeodesic (I := I) g hEnorm q v) (Icc a b) C) :
    ConcaveOn ℝ (Icc a b)
      (fun s => Metric.infDist (intrinsicGeodesic (I := I) g hEnorm q v s) B) :=
  concaveOn_infDist_boundary_tangent (I := I) g hEnorm hsec hconv hB hBne hBC hCB hshift
    hcore hab ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm q v).isGeodesicOn _)
    (intrinsicGeodesic_continuous (I := I) g hEnorm q v).continuousOn hmaps

theorem isTotallyConvex_superlevel_infDist_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C B : Set M} (hconv : IsTotallyConvex (I := I) g C) (hB : IsClosed B)
    (hBne : B.Nonempty) (hBC : B ⊆ C) (hCB : C \ B = maxSliceLocus I C)
    (hshift : HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C B)
    (hcore : HasOpenCore (I := I) g C B) (t : ℝ) :
    IsTotallyConvex (I := I) g {x ∈ C | t ≤ Metric.infDist x B} := by
  intro γ a b hab hgeo hcont ha hbb y hy
  have hmaps : MapsTo γ (Icc a b) C := hconv hab hgeo hcont ha.1 hbb.1
  refine ⟨hmaps hy, ?_⟩
  have hconc := concaveOn_infDist_boundary_tangent (I := I) g hEnorm hsec hconv hB hBne
    hBC hCB hshift hcore hab hgeo hcont hmaps
  rw [← segment_eq_Icc hab] at hy
  obtain ⟨α, β, hα, hβ, hsum, hyeq⟩ := hy
  have hkey := hconc.2 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hα hβ hsum
  rw [hyeq] at hkey
  simp only [smul_eq_mul] at hkey
  exact tangent_superlevel_aux hα hβ hsum ha.2 hbb.2 hkey

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryConcavityTangent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryShiftTangent.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem shiftT_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shiftT_dist_intrinsicGeodesic_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {s t : ℝ} (hst : s ≤ t) :
    dist (intrinsicGeodesic (I := I) g hEnorm p v s)
        (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * (t - s) := by
  have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hst
  rw [← shiftT_toReal_eq_dist (I := I)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shiftT_dist_le_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {t : ℝ} (ht : 0 ≤ t) :
    dist p (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * t := by
  have h := shiftT_dist_intrinsicGeodesic_le (I := I) g hEnorm p v ht
  rwa [intrinsicGeodesic_zero, sub_zero] at h

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shiftT_infDist_of_minimizing
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {B : Set M} {x : M} {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B)
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ Metric.infDist x B) :
    dist x (intrinsicGeodesic (I := I) g hEnorm x u t) = t ∧
      Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x u t) B
        = Metric.infDist x B - t := by
  have hsp : Real.sqrt (g.inner x u u) = 1 := by rw [hu, Real.sqrt_one]
  have hτ0 : intrinsicGeodesic (I := I) g hEnorm x u 0 = x :=
    intrinsicGeodesic_zero (I := I) g hEnorm x u
  have hl0 : (0 : ℝ) ≤ Metric.infDist x B := Metric.infDist_nonneg
  have h1 : dist x (intrinsicGeodesic (I := I) g hEnorm x u t) ≤ t := by
    have h := shiftT_dist_intrinsicGeodesic_le (I := I) g hEnorm x u ht0
    rw [hτ0, hsp, one_mul, sub_zero] at h
    exact h
  have h2 : dist (intrinsicGeodesic (I := I) g hEnorm x u t)
      (intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B))
      ≤ Metric.infDist x B - t := by
    have h := shiftT_dist_intrinsicGeodesic_le (I := I) g hEnorm x u htl
    rw [hsp, one_mul] at h
    exact h
  have h3 : dist x (intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B))
      ≤ Metric.infDist x B := by
    have h := shiftT_dist_intrinsicGeodesic_le (I := I) g hEnorm x u hl0
    rw [hτ0, hsp, one_mul, sub_zero] at h
    exact h
  have h4 : Metric.infDist x B
      ≤ dist x (intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B)) :=
    Metric.infDist_le_dist_of_mem hmem
  have h5 : dist x (intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B))
      ≤ dist x (intrinsicGeodesic (I := I) g hEnorm x u t)
        + dist (intrinsicGeodesic (I := I) g hEnorm x u t)
          (intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B)) :=
    dist_triangle _ _ _
  have hxt : dist x (intrinsicGeodesic (I := I) g hEnorm x u t) = t := by linarith
  have htl' : dist (intrinsicGeodesic (I := I) g hEnorm x u t)
      (intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B))
      = Metric.infDist x B - t := by linarith
  refine ⟨hxt, le_antisymm ?_ ?_⟩
  · have := Metric.infDist_le_dist_of_mem
      (x := intrinsicGeodesic (I := I) g hEnorm x u t) hmem
    linarith [this, htl'.le, htl'.ge]
  · have h6 : Metric.infDist x B
        ≤ Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x u t) B
          + dist x (intrinsicGeodesic (I := I) g hEnorm x u t) :=
      Metric.infDist_le_infDist_add_dist
    rw [hxt] at h6
    linarith

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem shiftT_mem_sliceTangent_congr {S : Set M} {x x' : M} (hx : x = x')
    {v : TangentSpace I x} (hv : v ∈ sliceTangent I S x) :
    (v : TangentSpace I x') ∈ sliceTangent I S x' := by
  subst hx
  exact hv

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shiftT_isParallelPerpUnitField_mono
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {y : M} {u : TangentSpace I y}
    {ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)} {L L' : ℝ}
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L) (hL : L' ≤ L) :
    IsParallelPerpUnitField (I := I) g hEnorm y u ξ L' :=
  ⟨fun t ht => hξ.1 t (Icc_subset_Icc le_rfl hL ht),
    fun t ht => hξ.2.1 t (Icc_subset_Icc le_rfl hL ht),
    fun t ht => hξ.2.2.1 t (Icc_subset_Icc le_rfl hL ht),
    fun t ht => hξ.2.2.2 t (Icc_subset_Icc le_rfl hL ht)⟩



omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shiftT_source_tube
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    ∃ A ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ A, ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) < r → (⟨y, v⟩ : TangentBundle I M) ∈ B.hom.source := by
  let e := trivializationAt E (TangentSpace I) p
  let O : Set (M × E) := e '' (e.source ∩ B.hom.source)
  have hpbase : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hO : IsOpen O := e.toOpenPartialHomeomorph.isOpen_image_source_inter B.hom.open_source
  have hpO : (p, (0 : E)) ∈ O := by
    refine ⟨⟨p, 0⟩, ⟨?_, B.zero_mem⟩, e.zeroSection ℝ hpbase⟩
    rwa [e.mem_source]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hpO)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨Cb, hCb, hbound⟩ :=
    eventually_norm_trivializationAt_lt E (fun x : M => TangentSpace I x) p
  change ∀ᶠ y in 𝓝 p, ‖e.continuousLinearMapAt ℝ y‖ < Cb at hbound
  let A := (U ∩ {y | ‖e.continuousLinearMapAt ℝ y‖ < Cb}) ∩ e.baseSet
  have hA : A ∈ 𝓝 p := inter_mem (inter_mem hU hbound) (e.open_baseSet.mem_nhds hpbase)
  refine ⟨A, hA, r / Cb, div_pos hr hCb, ?_⟩
  intro y hy v hv
  have hnorm : ‖v‖ = Real.sqrt (g.inner y v v) := by
    have h := hEnorm y v
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).1 h
  let w := e.continuousLinearMapAt ℝ y v
  have hw : ‖w‖ < r := by
    calc
      ‖w‖ ≤ ‖e.continuousLinearMapAt ℝ y‖ * ‖v‖ := (e.continuousLinearMapAt ℝ y).le_opNorm v
      _ ≤ Cb * ‖v‖ := mul_le_mul_of_nonneg_right hy.1.2.le (norm_nonneg v)
      _ < Cb * (r / Cb) := mul_lt_mul_of_pos_left (by rwa [hnorm]) hCb
      _ = r := mul_div_cancel₀ r hCb.ne'
  have hwV : w ∈ V := hrV (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  obtain ⟨z, hz, hez⟩ := hUV (Set.mk_mem_prod hy.1.1 hwV)
  have hvsource : (⟨y, v⟩ : TangentBundle I M) ∈ e.source := by
    rw [e.mem_source]
    exact hy.2
  have hev : e (⟨y, v⟩ : TangentBundle I M) = (y, w) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hy.2 v]
    exact congrArg (fun a : E => (y, a)) (congrFun (e.coe_continuousLinearEquivAt_eq hy.2) v)
  have hzv := e.toOpenPartialHomeomorph.injOn hz.1 hvsource (hez.trans hev.symm)
  exact hzv ▸ hz.2

private theorem shiftT_exists_minimizingVec_radius_near
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M) :
    ∃ A ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ A, ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) < r →
      minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v) = v := by
  obtain ⟨A, hA, r, hr, hsrc⟩ := shiftT_source_tube (standardDiagonalInverseBranch (I := I) g hEnorm p)
  refine ⟨A, hA, r, hr, ?_⟩
  intro y hy v hv
  have hvsrc : (⟨y, v⟩ : TangentBundle I M) ∈ (standardDiagonalInverseBranch (I := I) g hEnorm p).hom.source :=
    hsrc y hy v hv
  have h1 : (standardDiagonalInverseBranch (I := I) g hEnorm p).inv (y, expMapIntrinsic (I := I) g hEnorm y v)
      = (⟨y, v⟩ : TangentBundle I M) :=
    (standardDiagonalInverseBranch (I := I) g hEnorm p).inv_eq_of_exp hvsrc rfl
  have hdist : dist y (expMapIntrinsic (I := I) g hEnorm y v)
      ≤ Real.sqrt (g.inner y v v) := by
    have h := shiftT_dist_le_radius (I := I) g hEnorm y v (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [mul_one, ← expMapIntrinsic_def] at h
  have hlen : Real.sqrt (g.inner y
      (minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v))
      (minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v)))
      = dist y (expMapIntrinsic (I := I) g hEnorm y v) := by
    rw [minimizingVec_len, shiftT_toReal_eq_dist (I := I)]
  have hmsrc : (⟨y, minimizingVec (I := I) g hEnorm y
      (expMapIntrinsic (I := I) g hEnorm y v)⟩ : TangentBundle I M)
      ∈ (standardDiagonalInverseBranch (I := I) g hEnorm p).hom.source :=
    hsrc y hy _ (by rw [hlen]; exact lt_of_le_of_lt hdist hv)
  have h2 : (standardDiagonalInverseBranch (I := I) g hEnorm p).inv (y, expMapIntrinsic (I := I) g hEnorm y v)
      = (⟨y, minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v)⟩ :
        TangentBundle I M) :=
    (standardDiagonalInverseBranch (I := I) g hEnorm p).inv_eq_of_exp hmsrc
      (minimizingVec_exp (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v))
  exact congrArg (fun b : TangentBundle I M => (b.snd : E)) (h2.symm.trans h1)

private theorem shiftT_exists_uniform_cone_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) {K : Set M} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, p ∈ C → ∀ v : TangentSpace I p,
      Real.sqrt (g.inner p v v) < r →
      expMapIntrinsic (I := I) g hEnorm p v ∈ maxSliceLocus I C →
      ∀ s ∈ Ioc (0 : ℝ) 1,
        expMapIntrinsic (I := I) g hEnorm p (s • v) ∈ maxSliceLocus I C := by
  classical
  have hloc : ∀ c : M, ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ Metric.ball c (2 * δ), ∀ v : TangentSpace I y,
        Real.sqrt (g.inner y v v) < 2 * δ →
        minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v) = v) ∧
      (∀ q ∈ Metric.ball c (2 * δ), ∀ p ∈ Metric.ball c (2 * δ),
        q ∈ maxSliceLocus I C → p ∈ C → ∀ t ∈ Ioc (0 : ℝ) 1,
          minJoin (I := I) g hEnorm p q t ∈ maxSliceLocus I C) := by
    intro c
    obtain ⟨A, hA, r₀, hr₀, hmin⟩ :=
      shiftT_exists_minimizingVec_radius_near (I := I) g hEnorm c
    obtain ⟨P, Q, hP, hcP, hQ, hcQ, hPQ⟩ := mem_nhds_prod_iff'.1
      (maxSliceLocus_pair (I := I) hEnorm hC (standardDiagonalInverseBranch (I := I) g hEnorm c))
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 hA
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 (hP.mem_nhds hcP)
    obtain ⟨ε₃, hε₃, hb₃⟩ := Metric.mem_nhds_iff.1 (hQ.mem_nhds hcQ)
    have hmul : 2 * (min (min ε₁ ε₂) (min ε₃ r₀) / 2) = min (min ε₁ ε₂) (min ε₃ r₀) := by ring
    refine ⟨min (min ε₁ ε₂) (min ε₃ r₀) / 2, by positivity, ?_, ?_⟩
    · intro y hy v hv
      rw [hmul] at hy hv
      exact hmin y (hb₁ (Metric.ball_subset_ball
        (le_trans (min_le_left _ _) (min_le_left _ _)) hy)) v
        (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_right _ _)))
    · intro q hq p hp hqN hpC t ht
      rw [hmul] at hq hp
      exact hPQ (Set.mk_mem_prod
        (hb₂ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hq))
        (hb₃ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hp)))
        hqN hpC t ht
  choose δ hδpos hδmin hδjoin using hloc
  obtain ⟨tt, _, hsub⟩ := hK.elim_nhds_subcover (fun c => Metric.ball c (δ c))
    fun c _ => Metric.ball_mem_nhds c (hδpos c)
  rcases tt.eq_empty_or_nonempty with rfl | htne
  · refine ⟨1, one_pos, ?_⟩
    intro p hp
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hsub
    exact absurd (hsub hp) (by simp)
  refine ⟨tt.inf' htne δ, (Finset.lt_inf'_iff htne).2 fun c _ => hδpos c, ?_⟩
  intro p hp hpC v hv hexp s hs
  obtain ⟨c, hct, hpc⟩ : ∃ c ∈ tt, p ∈ Metric.ball c (δ c) := by
    simpa only [mem_iUnion, exists_prop] using hsub hp
  have hδle : tt.inf' htne δ ≤ δ c := Finset.inf'_le δ hct
  have hpball : p ∈ Metric.ball c (2 * δ c) :=
    Metric.ball_subset_ball (by linarith [hδpos c]) hpc
  have hpq : dist p (expMapIntrinsic (I := I) g hEnorm p v) ≤ Real.sqrt (g.inner p v v) := by
    have h := shiftT_dist_le_radius (I := I) g hEnorm p v (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [mul_one, ← expMapIntrinsic_def] at h
  have hvδ : Real.sqrt (g.inner p v v) < δ c := lt_of_lt_of_le hv hδle
  have hqball : expMapIntrinsic (I := I) g hEnorm p v ∈ Metric.ball c (2 * δ c) := by
    have h1 : dist c p < δ c := by
      rw [dist_comm]
      simpa only [Metric.mem_ball] using hpc
    have h2 : dist c (expMapIntrinsic (I := I) g hEnorm p v)
        ≤ dist c p + dist p (expMapIntrinsic (I := I) g hEnorm p v) := dist_triangle _ _ _
    have h3 : dist (expMapIntrinsic (I := I) g hEnorm p v) c < 2 * δ c := by
      rw [dist_comm]; linarith
    simpa only [Metric.mem_ball] using h3
  have hvmin : minimizingVec (I := I) g hEnorm p (expMapIntrinsic (I := I) g hEnorm p v) = v :=
    hδmin c p hpball v (by linarith [hδpos c])
  have hjoin := hδjoin c _ hqball p hpball hexp hpC s hs
  rw [minJoin, hvmin] at hjoin
  rw [expMapIntrinsic_def, intrinsicGeodesic_smul]
  exact hjoin



private theorem shiftT_no_escape
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {p : M} (hp : p ∈ maxSliceLocus I C) {v : TangentSpace I p}
    (hv : v ∈ sliceTangent I (maxSliceLocus I C) p) {T : ℝ} (hT : 0 ≤ T)
    (hstay : ∀ s ∈ Icc (0 : ℝ) T,
      intrinsicGeodesic (I := I) g hEnorm p v s ∉ relBoundary I C) :
    ∀ s ∈ Icc (0 : ℝ) T,
      intrinsicGeodesic (I := I) g hEnorm p v s ∈ maxSliceLocus I C := by
  refine mem_maxSliceLocus_of_mem_sliceTangent hEnorm hC hCclosed hp hv
    (O := (relBoundary I C)ᶜ) ?_ hT hstay
  intro z hz
  rw [← diff_relBoundary (I := I) C]
  exact ⟨hz.2, hz.1⟩

private theorem shiftT_locus_propagation
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (q : M) (v : TangentSpace I q)
    (t₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s₁ s₂ : ℝ, |s₁ - t₀| < δ → |s₂ - t₀| < δ →
      intrinsicGeodesic (I := I) g hEnorm q v s₁ ∈ maxSliceLocus I C →
      intrinsicGeodesic (I := I) g hEnorm q v s₂ ∈ C →
      ∀ t ∈ Ioc (0 : ℝ) 1,
        intrinsicGeodesic (I := I) g hEnorm q v (t * (s₁ - s₂) + s₂)
          ∈ maxSliceLocus I C := by
  have hcont : Continuous (intrinsicGeodesic (I := I) g hEnorm q v) :=
    intrinsicGeodesic_continuous (I := I) g hEnorm q v
  have h1 := minJoin_intrinsicGeodesic_near (I := I) (g := g) (hEnorm := hEnorm) v t₀
    (standardDiagonalInverseBranch (I := I) g hEnorm (intrinsicGeodesic (I := I) g hEnorm q v t₀))
  have hmap : Tendsto (fun st : ℝ × ℝ => (intrinsicGeodesic (I := I) g hEnorm q v st.1,
        intrinsicGeodesic (I := I) g hEnorm q v st.2)) (𝓝 (t₀, t₀))
      (𝓝 (intrinsicGeodesic (I := I) g hEnorm q v t₀,
        intrinsicGeodesic (I := I) g hEnorm q v t₀)) :=
    ((hcont.comp continuous_fst).continuousAt).prodMk
      ((hcont.comp continuous_snd).continuousAt)
  have h2 := hmap.eventually (maxSliceLocus_pair (I := I) hEnorm hC
    (standardDiagonalInverseBranch (I := I) g hEnorm (intrinsicGeodesic (I := I) g hEnorm q v t₀)))
  obtain ⟨P, Q, hP, hcP, hQ, hcQ, hPQ⟩ := mem_nhds_prod_iff'.1 (h1.and h2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hP.inter hQ).mem_nhds ⟨hcP, hcQ⟩)
  refine ⟨δ, hδ, ?_⟩
  intro s₁ s₂ hs₁ hs₂ hN hCmem t ht
  have hm₁ : s₁ ∈ P ∩ Q := hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hs₁)
  have hm₂ : s₂ ∈ P ∩ Q := hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hs₂)
  obtain ⟨he1, he2⟩ := hPQ (Set.mk_mem_prod hm₁.1 hm₂.2)
  rw [← he1 t]
  exact he2 hN hCmem t ht

private theorem shiftT_mem_of_before_after
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) {q : M} {v : TangentSpace I q}
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hbefore : ∀ s : ℝ, 0 ≤ s → s < s₀ →
      intrinsicGeodesic (I := I) g hEnorm q v s ∈ maxSliceLocus I C)
    {s₁ : ℝ} (hs₁ : s₀ < s₁)
    (hafter : ∀ s : ℝ, s₀ ≤ s → s ≤ s₁ → intrinsicGeodesic (I := I) g hEnorm q v s ∈ C) :
    intrinsicGeodesic (I := I) g hEnorm q v s₀ ∈ maxSliceLocus I C := by
  obtain ⟨δ, hδ, hkey⟩ := shiftT_locus_propagation (I := I) g hEnorm hC q v s₀
  set ε : ℝ := min (δ / 2) (s₀ / 2) with hεdef
  set ε' : ℝ := min (δ / 2) ((s₁ - s₀) / 2) with hε'def
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε'pos : 0 < ε' := lt_min (by linarith) (by linarith)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε'δ : ε' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεs : ε ≤ s₀ / 2 := min_le_right _ _
  have hε's : ε' ≤ (s₁ - s₀) / 2 := min_le_right _ _
  have hb₁ : |(s₀ - ε) - s₀| < δ := by
    rw [show (s₀ - ε) - s₀ = -ε by ring, abs_neg, abs_of_pos hεpos]
    exact hεδ
  have hb₂ : |(s₀ + ε') - s₀| < δ := by
    rw [show (s₀ + ε') - s₀ = ε' by ring, abs_of_pos hε'pos]
    exact hε'δ
  have hN₁ : intrinsicGeodesic (I := I) g hEnorm q v (s₀ - ε) ∈ maxSliceLocus I C :=
    hbefore _ (by linarith) (by linarith)
  have hC₂ : intrinsicGeodesic (I := I) g hEnorm q v (s₀ + ε') ∈ C :=
    hafter _ (by linarith) (by linarith)
  have hsum : (0 : ℝ) < ε + ε' := by linarith
  have hres := hkey (s₀ - ε) (s₀ + ε') hb₁ hb₂ hN₁ hC₂ (ε' / (ε + ε'))
    ⟨div_pos hε'pos hsum, (div_le_one hsum).2 (by linarith)⟩
  have hval : ε' / (ε + ε') * ((s₀ - ε) - (s₀ + ε')) + (s₀ + ε') = s₀ := by
    field_simp
    ring
  rwa [hval] at hres



theorem hasOrthogonalBoundaryShiftTangent_relBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C) :
    HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C (relBoundary I C) := by
  have hBclosed : IsClosed (relBoundary I C) :=
    isClosed_relBoundary (I := I) hEnorm hC hCclosed
  have hproper : ProperSpace M := ⟨soul_isCompact_closedBall (I := I) g hEnorm⟩
  intro x hx
  have hxN : x ∈ maxSliceLocus I C := by rwa [← diff_relBoundary (I := I) C]
  have hlx : 0 < Metric.infDist x (relBoundary I C) :=
    infDist_relBoundary_pos (I := I) hEnorm hC hCclosed hBne hxN
  set L : ℝ := Metric.infDist x (relBoundary I C) + 1 with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  obtain ⟨ρ₂, hρ₂, hrb⟩ := hrauch x L hL
  obtain ⟨r, hr, hcone⟩ := shiftT_exists_uniform_cone_radius (I := I) g hEnorm hC
    (isCompact_closedBall x (L + 1))
  refine ⟨min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1), by positivity, ?_⟩
  intro y hy hxy u w hu hw huw hwT hend h hh0 hhρ
  have hmin1 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1)
      ≤ Metric.infDist x (relBoundary I C) / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1) ≤ ρ₂ :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1) ≤ r :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hmin4 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1) ≤ 1 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  set l : ℝ := Metric.infDist y (relBoundary I C) with hldef
  have hlpos : 0 < l := (hBclosed.notMem_iff_infDist_pos hBne).1 hy.2
  have hlL : l < L := by
    have h1 : Metric.infDist y (relBoundary I C)
        ≤ Metric.infDist x (relBoundary I C) + dist y x := Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at h1
    have h2 : dist x y < 1 := lt_of_lt_of_le hxy hmin4
    rw [hldef, hLdef]
    linarith
  have hhl : h < l := by
    have h1 : Metric.infDist x (relBoundary I C)
        ≤ Metric.infDist y (relBoundary I C) + dist x y := Metric.infDist_le_infDist_add_dist
    have h2 : dist x y < Metric.infDist x (relBoundary I C) / 2 :=
      lt_of_lt_of_le hxy hmin1
    have h3 : h < Metric.infDist x (relBoundary I C) / 2 := lt_of_lt_of_le hhρ hmin1
    rw [hldef]
    linarith
  rcases hh0.eq_or_lt with hzero | hhpos
  · rw [← hzero, intrinsicGeodesic_zero]
  obtain ⟨ξ, hξ0, hξ⟩ := exists_isParallelPerpUnitField (I := I) g hEnorm u w hw huw hL
  have hlIcc : l ∈ Icc (0 : ℝ) L := ⟨hlpos.le, hlL.le⟩
  have hdistc : ∀ s : ℝ, 0 ≤ s → s < ρ₂ → ∀ t₁ ∈ Icc (0 : ℝ) L, ∀ t₂ ∈ Icc (0 : ℝ) L,
      dist (parallelShift (I := I) g hEnorm y u ξ s t₁)
        (parallelShift (I := I) g hEnorm y u ξ s t₂) ≤ |t₁ - t₂| :=
    fun s hs0 hsρ => hrb y (lt_of_lt_of_le hxy hmin2) u hu ξ hξ s hs0 hsρ
  have hhρ₂ : h < ρ₂ := lt_of_lt_of_le hhρ hmin2
  have hc0 : parallelShift (I := I) g hEnorm y u ξ h 0
      = intrinsicGeodesic (I := I) g hEnorm y w h :=
    parallelShift_zero_time (I := I) g hEnorm y u w ξ hξ0 h
  have hPS : ∀ s t : ℝ, parallelShift (I := I) g hEnorm y u ξ s t
      = intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) s := fun s t =>
    expMapIntrinsic_smul_eq_intrinsicGeodesic (I := I) g hEnorm _ (ξ t) s
  have hτ0 : intrinsicGeodesic (I := I) g hEnorm y u 0 = y :=
    intrinsicGeodesic_zero (I := I) g hEnorm y u
  have hτfacts : ∀ t : ℝ, 0 ≤ t → t ≤ l →
      dist y (intrinsicGeodesic (I := I) g hEnorm y u t) = t ∧
        Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t) (relBoundary I C)
          = l - t := fun t ht0 htl =>
    shiftT_infDist_of_minimizing (I := I) g hEnorm hu hend ht0 htl
  have hτC : ∀ t ∈ Icc (0 : ℝ) l, intrinsicGeodesic (I := I) g hEnorm y u t ∈ C :=
    hC hlpos.le ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm y u).isGeodesicOn _)
      (intrinsicGeodesic_continuous (I := I) g hEnorm y u).continuousOn
      (by rw [hτ0]; exact hy.1) (relBoundary_subset hend)
  have hτN : ∀ t : ℝ, 0 ≤ t → t < l →
      intrinsicGeodesic (I := I) g hEnorm y u t ∈ maxSliceLocus I C := by
    intro t ht0 htl
    rw [← diff_relBoundary (I := I) C]
    refine ⟨hτC t ⟨ht0, htl.le⟩, fun hb => ?_⟩
    have h := (hτfacts t ht0 htl.le).2
    rw [Metric.infDist_zero_of_mem hb] at h
    linarith
  have hξ0T : ξ 0 ∈ sliceTangent I (maxSliceLocus I C)
      (intrinsicGeodesic (I := I) g hEnorm y u 0) := by
    refine shiftT_mem_sliceTangent_congr (S := maxSliceLocus I C) hτ0.symm ?_
    rw [hξ0]
    exact hwT
  have hξT : ∀ t : ℝ, 0 ≤ t → t < l →
      ξ t ∈ sliceTangent I (maxSliceLocus I C)
        (intrinsicGeodesic (I := I) g hEnorm y u t) := by
    intro t ht0 htl
    refine hpar y u ξ t (shiftT_isParallelPerpUnitField_mono hξ (by linarith)) ?_
      hξ0T t ⟨ht0, le_rfl⟩
    exact fun s hs => hτN s hs.1 (lt_of_le_of_lt hs.2 htl)
  have hclN : parallelShift (I := I) g hEnorm y u ξ h l ∉ maxSliceLocus I C := by
    intro hmem
    have hpC : intrinsicGeodesic (I := I) g hEnorm y u l ∈ C := relBoundary_subset hend
    have hyp : dist y (intrinsicGeodesic (I := I) g hEnorm y u l) ≤ l := by
      have h := shiftT_dist_le_radius (I := I) g hEnorm y u hlpos.le
      rwa [hu, Real.sqrt_one, one_mul] at h
    have hpK : intrinsicGeodesic (I := I) g hEnorm y u l ∈ Metric.closedBall x (L + 1) := by
      rw [Metric.mem_closedBall, dist_comm]
      have h2 : dist x (intrinsicGeodesic (I := I) g hEnorm y u l)
          ≤ dist x y + dist y (intrinsicGeodesic (I := I) g hEnorm y u l) := dist_triangle _ _ _
      have h3 : dist x y < 1 := lt_of_lt_of_le hxy hmin4
      linarith
    have hvlen : Real.sqrt (g.inner (intrinsicGeodesic (I := I) g hEnorm y u l)
        (h • ξ l) (h • ξ l)) = h := by
      rw [sqrt_gInner_smul_self (I := I) g _ hh0, hξ.2.2.1 l hlIcc, Real.sqrt_one, mul_one]
    have hmem' : expMapIntrinsic (I := I) g hEnorm
        (intrinsicGeodesic (I := I) g hEnorm y u l) (h • ξ l) ∈ maxSliceLocus I C := by
      rwa [parallelShift_apply] at hmem
    have hstar := hcone _ hpK hpC (h • ξ l)
      (by rw [hvlen]; exact lt_of_lt_of_le hhρ hmin3) hmem'
    have hperp : 0 ≤ g.inner (intrinsicGeodesic (I := I) g hEnorm y u l) (ξ l)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm y u) l) :=
      le_of_eq (hξ.2.2.2 l hlIcc).symm
    have hev := hsupp y hy u hu hend (ξ l) hperp
    have hIoo : Ioo (0 : ℝ) h ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hhpos
    have hcomb : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        (expMapIntrinsic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u l) (z • ξ l) ∉ C \ relBoundary I C)
          ∧ z ∈ Ioo (0 : ℝ) h := by
      filter_upwards [hev, hIoo] with z hz1 hz2 using ⟨hz1, hz2⟩
    obtain ⟨s, hs1, hs2⟩ := hcomb.exists
    have hsmall := hstar (s / h) ⟨div_pos hs2.1 hhpos, (div_le_one hhpos).2 hs2.2.le⟩
    rw [smul_smul, div_mul_cancel₀ s (ne_of_gt hhpos)] at hsmall
    rw [diff_relBoundary (I := I) C] at hs1
    exact hs1 hsmall
  set A : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) l ∧ ∃ s ∈ Icc (0 : ℝ) h,
    parallelShift (I := I) g hEnorm y u ξ s t ∈ relBoundary I C} with hAdef
  have hlA : l ∈ A := by
    refine ⟨⟨hlpos.le, le_rfl⟩, 0, ⟨le_rfl, hh0⟩, ?_⟩
    rw [parallelShift_zero]
    exact hend
  have hAne : A.Nonempty := ⟨l, hlA⟩
  have hAbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  have hAlow : ∀ t ∈ A, l - h ≤ t := by
    rintro t ⟨htIcc, s, hsIcc, hsB⟩
    have hspeed : dist (intrinsicGeodesic (I := I) g hEnorm y u t)
        (parallelShift (I := I) g hEnorm y u ξ s t) ≤ s := by
      rw [hPS s t]
      have h := shiftT_dist_le_radius (I := I) g hEnorm
        (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) hsIcc.1
      rwa [hξ.2.2.1 t ⟨htIcc.1, le_trans htIcc.2 hlL.le⟩, Real.sqrt_one, one_mul] at h
    have hle : Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t) (relBoundary I C)
        ≤ s := le_trans (Metric.infDist_le_dist_of_mem hsB) hspeed
    rw [(hτfacts t htIcc.1 htIcc.2).2] at hle
    linarith [hsIcc.2]
  set t₀ : ℝ := sInf A with ht₀def
  have ht₀ge : l - h ≤ t₀ := le_csInf hAne hAlow
  have ht₀pos : 0 < t₀ := by linarith
  have ht₀l : t₀ ≤ l := csInf_le hAbdd hlA
  have ht₀L : t₀ ∈ Icc (0 : ℝ) L := ⟨ht₀pos.le, le_trans ht₀l hlL.le⟩
  have hbefore : ∀ t : ℝ, 0 ≤ t → t < t₀ → ∀ s ∈ Icc (0 : ℝ) h,
      parallelShift (I := I) g hEnorm y u ξ s t ∈ maxSliceLocus I C := by
    intro t ht0 htt s hs
    have htl : t < l := lt_of_lt_of_le htt ht₀l
    have hnotA : ¬ ∃ s' ∈ Icc (0 : ℝ) h,
        parallelShift (I := I) g hEnorm y u ξ s' t ∈ relBoundary I C := by
      intro hex
      exact absurd (csInf_le hAbdd (show t ∈ A from ⟨⟨ht0, htl.le⟩, hex⟩)) (not_le.2 htt)
    have hstay : ∀ s' ∈ Icc (0 : ℝ) h,
        intrinsicGeodesic (I := I) g hEnorm
            (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) s' ∉ relBoundary I C := by
      intro s' hs' hb
      exact hnotA ⟨s', hs', by rw [hPS s' t]; exact hb⟩
    have h := shiftT_no_escape (I := I) g hEnorm hC hCclosed (hτN t ht0 htl)
      (hξT t ht0 htl) hh0 hstay s hs
    rw [hPS s t]
    exact h
  obtain ⟨s₁, hs₁Icc, hs₁B⟩ : ∃ s ∈ Icc (0 : ℝ) h,
      parallelShift (I := I) g hEnorm y u ξ s t₀ ∈ relBoundary I C := by
    have hgeoeq : (fun s => parallelShift (I := I) g hEnorm y u ξ s t₀)
        = intrinsicGeodesic (I := I) g hEnorm
            (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) := by
      funext s
      exact hPS s t₀
    have hcont : Continuous fun s => parallelShift (I := I) g hEnorm y u ξ s t₀ := by
      rw [hgeoeq]
      exact intrinsicGeodesic_continuous (I := I) g hEnorm _ (ξ t₀)
    have hφcont : Continuous fun s =>
        Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s t₀) (relBoundary I C) :=
      (Metric.continuous_infDist_pt (relBoundary I C)).comp hcont
    obtain ⟨s₁, hs₁mem, hs₁min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hh0) hφcont.continuousOn
    refine ⟨s₁, hs₁mem, ?_⟩
    rw [hBclosed.mem_iff_infDist_zero hBne]
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨t, htA, htlt⟩ := exists_lt_of_csInf_lt hAne (show t₀ < t₀ + ε by linarith)
    obtain ⟨htIcc, s, hsIcc, hsB⟩ := htA
    have ht₀t : t₀ ≤ t := csInf_le hAbdd ⟨htIcc, s, hsIcc, hsB⟩
    have hd : dist (parallelShift (I := I) g hEnorm y u ξ s t₀)
        (parallelShift (I := I) g hEnorm y u ξ s t) ≤ |t₀ - t| :=
      hdistc s hsIcc.1 (lt_of_le_of_lt hsIcc.2 hhρ₂) t₀ ht₀L t
        ⟨htIcc.1, le_trans htIcc.2 hlL.le⟩
    have h1 : Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s t₀) (relBoundary I C)
        ≤ dist (parallelShift (I := I) g hEnorm y u ξ s t₀)
          (parallelShift (I := I) g hEnorm y u ξ s t) :=
      Metric.infDist_le_dist_of_mem hsB
    have h2 : |t₀ - t| ≤ ε := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h3 : Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s₁ t₀)
        (relBoundary I C)
        ≤ Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s t₀)
          (relBoundary I C) := hs₁min hsIcc
    linarith
  obtain ⟨tstar, htstarIcc, htstarB⟩ : ∃ t ∈ Icc (0 : ℝ) l,
      parallelShift (I := I) g hEnorm y u ξ h t ∈ relBoundary I C := by
    rcases eq_or_lt_of_le ht₀l with ht₀eq | ht₀lt
    · refine ⟨l, ⟨hlpos.le, le_rfl⟩, ?_⟩
      have hclC : parallelShift (I := I) g hEnorm y u ξ h l ∈ C := by
        have hcl : parallelShift (I := I) g hEnorm y u ξ h l
            ∈ closure (maxSliceLocus I C) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hm0 : (0 : ℝ) ≤ max (l / 2) (l - ε / 2) :=
            le_trans (by linarith) (le_max_left _ _)
          have hmlt : max (l / 2) (l - ε / 2) < t₀ := by
            rw [← ht₀eq]
            exact max_lt (by linarith) (by linarith)
          refine ⟨parallelShift (I := I) g hEnorm y u ξ h (max (l / 2) (l - ε / 2)),
            hbefore _ hm0 hmlt h ⟨hh0, le_rfl⟩, ?_⟩
          have hmle : max (l / 2) (l - ε / 2) ≤ l :=
            max_le (by linarith) (by linarith)
          have hmL : max (l / 2) (l - ε / 2) ∈ Icc (0 : ℝ) L :=
            ⟨hm0, le_trans hmle hlL.le⟩
          have hd := hdistc h hh0 hhρ₂ l hlIcc _ hmL
          have hge : l - ε / 2 ≤ max (l / 2) (l - ε / 2) := le_max_right _ _
          rw [abs_of_nonneg (show (0 : ℝ) ≤ l - max (l / 2) (l - ε / 2) by linarith)] at hd
          linarith
        have h1 : closure (maxSliceLocus I C) ⊆ closure C := closure_mono maxSliceLocus_subset
        rw [hCclosed.closure_eq] at h1
        exact h1 hcl
      exact mem_relBoundary.2 ⟨hclC, hclN⟩
    · refine ⟨t₀, ⟨ht₀pos.le, ht₀l⟩, ?_⟩
      have hCt₀ : ∀ s ∈ Icc (0 : ℝ) h,
          parallelShift (I := I) g hEnorm y u ξ s t₀ ∈ C := by
        intro s hs
        have hcl : parallelShift (I := I) g hEnorm y u ξ s t₀ ∈ closure C := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hm0 : (0 : ℝ) ≤ max (t₀ / 2) (t₀ - ε / 2) :=
            le_trans (by linarith) (le_max_left _ _)
          have hmlt : max (t₀ / 2) (t₀ - ε / 2) < t₀ := max_lt (by linarith) (by linarith)
          refine ⟨parallelShift (I := I) g hEnorm y u ξ s (max (t₀ / 2) (t₀ - ε / 2)),
            maxSliceLocus_subset (hbefore _ hm0 hmlt s hs), ?_⟩
          have hmle : max (t₀ / 2) (t₀ - ε / 2) ≤ t₀ :=
            max_le (by linarith) (by linarith)
          have hmL : max (t₀ / 2) (t₀ - ε / 2) ∈ Icc (0 : ℝ) L :=
            ⟨hm0, le_trans hmle ht₀L.2⟩
          have hd := hdistc s hs.1 (lt_of_le_of_lt hs.2 hhρ₂) t₀ ht₀L _ hmL
          have hge : t₀ - ε / 2 ≤ max (t₀ / 2) (t₀ - ε / 2) := le_max_right _ _
          rw [abs_of_nonneg (show (0 : ℝ) ≤ t₀ - max (t₀ / 2) (t₀ - ε / 2) by linarith)] at hd
          linarith
        rwa [hCclosed.closure_eq] at hcl
      set S : Set ℝ := Icc (0 : ℝ) h ∩
        (fun s => parallelShift (I := I) g hEnorm y u ξ s t₀) ⁻¹' (relBoundary I C) with hSdef
      have hScont : Continuous fun s => parallelShift (I := I) g hEnorm y u ξ s t₀ := by
        have hgeoeq : (fun s => parallelShift (I := I) g hEnorm y u ξ s t₀)
            = intrinsicGeodesic (I := I) g hEnorm
                (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) := by
          funext s
          exact hPS s t₀
        rw [hgeoeq]
        exact intrinsicGeodesic_continuous (I := I) g hEnorm _ (ξ t₀)
      have hSclosed : IsClosed S := isClosed_Icc.inter (hBclosed.preimage hScont)
      have hSne : S.Nonempty := ⟨s₁, hs₁Icc, hs₁B⟩
      have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
      set s₀ : ℝ := sInf S with hs₀def
      have hs₀S : s₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
      have hs₀0 : 0 < s₀ := by
        rcases eq_or_lt_of_le hs₀S.1.1 with hz | hz
        · exfalso
          have hb : parallelShift (I := I) g hEnorm y u ξ 0 t₀ ∈ relBoundary I C := by
            rw [hz]
            exact hs₀S.2
          rw [parallelShift_zero] at hb
          exact not_mem_relBoundary_of_mem_maxSliceLocus (hτN t₀ ht₀pos.le ht₀lt) hb
        · exact hz
      have hbeforeS : ∀ s : ℝ, 0 ≤ s → s < s₀ →
          intrinsicGeodesic (I := I) g hEnorm
              (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) s
            ∈ maxSliceLocus I C := by
        intro s hs0 hss
        have hsh : s ≤ h := le_trans hss.le hs₀S.1.2
        have hnotS : s ∉ S := fun hmem => absurd (csInf_le hSbdd hmem) (not_le.2 hss)
        have hnb : parallelShift (I := I) g hEnorm y u ξ s t₀ ∉ relBoundary I C := by
          intro hb
          exact hnotS ⟨⟨hs0, hsh⟩, hb⟩
        rw [← hPS s t₀, ← diff_relBoundary (I := I) C]
        exact ⟨hCt₀ s ⟨hs0, hsh⟩, hnb⟩
      rcases eq_or_lt_of_le hs₀S.1.2 with hs₀h | hs₀h
      · rw [← hs₀h]
        exact hs₀S.2
      · exfalso
        have hafter : ∀ s : ℝ, s₀ ≤ s → s ≤ h →
            intrinsicGeodesic (I := I) g hEnorm
                (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) s ∈ C := by
          intro s hs0 hsh
          rw [← hPS s t₀]
          exact hCt₀ s ⟨le_trans hs₀S.1.1 hs0, hsh⟩
        have hmemN := shiftT_mem_of_before_after (I := I) g hEnorm hC hs₀0 hbeforeS
          hs₀h hafter
        rw [← hPS s₀ t₀] at hmemN
        exact not_mem_relBoundary_of_mem_maxSliceLocus hmemN hs₀S.2
  calc Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y w h) (relBoundary I C)
      = Metric.infDist (parallelShift (I := I) g hEnorm y u ξ h 0) (relBoundary I C) := by
        rw [hc0]
    _ ≤ dist (parallelShift (I := I) g hEnorm y u ξ h 0)
        (parallelShift (I := I) g hEnorm y u ξ h tstar) :=
      Metric.infDist_le_dist_of_mem htstarB
    _ ≤ |(0 : ℝ) - tstar| :=
      hdistc h hh0 hhρ₂ 0 ⟨le_rfl, hL.le⟩ tstar ⟨htstarIcc.1, le_trans htstarIcc.2 hlL.le⟩
    _ = tstar := by rw [zero_sub, abs_neg, abs_of_nonneg htstarIcc.1]
    _ ≤ l := htstarIcc.2



theorem concaveOn_infDist_relBoundary_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) C) :
    ConcaveOn ℝ (Icc a b) (fun s => Metric.infDist (γ s) (relBoundary I C)) :=
  concaveOn_infDist_boundary_tangent (I := I) g hEnorm hsec hC
    (isClosed_relBoundary (I := I) hEnorm hC hCclosed) hBne relBoundary_subset
    (diff_relBoundary (I := I) C)
    (hasOrthogonalBoundaryShiftTangent_relBoundary (I := I) g hEnorm hC hCclosed hBne
      hsupp hrauch hpar)
    (hasOpenCore_relBoundary (I := I) g hEnorm hC) hab hgeo hcont hmaps

theorem isTotallyConvex_superlevel_infDist_relBoundary_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C) (t : ℝ) :
    IsTotallyConvex (I := I) g {z ∈ C | t ≤ Metric.infDist z (relBoundary I C)} :=
  isTotallyConvex_superlevel_infDist_tangent (I := I) g hEnorm hsec hC
    (isClosed_relBoundary (I := I) hEnorm hC hCclosed) hBne relBoundary_subset
    (diff_relBoundary (I := I) C)
    (hasOrthogonalBoundaryShiftTangent_relBoundary (I := I) g hEnorm hC hCclosed hBne
      hsupp hrauch hpar)
    (hasOpenCore_relBoundary (I := I) g hEnorm hC) t



theorem shavingConcavity_of_sec_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hpar : ∀ C : Set M, IsTotallyConvex (I := I) g C → IsClosed C →
      HasSliceParallelTransport (I := I) g hEnorm C) :
    ShavingConcavity (I := I) g := fun C hCcomp hCne hconv hBne t =>
  isTotallyConvex_superlevel_infDist_relBoundary_tangent (I := I) g hEnorm hsec
    hconv hCcomp.isClosed hBne
    (hasSupportingHalfSpaces_relBoundary_of_totallyConvex (I := I) g hEnorm hsec hconv
      hCcomp.isClosed ((hconv.isPathConnected g hEnorm hCne).isConnected.isPreconnected))
    (hasParallelShiftBound_of_sec_nonneg (I := I) g hEnorm hsec)
    (hpar C hconv hCcomp.isClosed) t

theorem exists_soul_set_of_sec_nonneg [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hpar : ∀ C : Set M, IsTotallyConvex (I := I) g C → IsClosed C →
      HasSliceParallelTransport (I := I) g hEnorm C) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E :=
  exists_soul_set (I := I) g hEnorm hsec
    (shavingConcavity_of_sec_nonneg (I := I) g hEnorm hsec hpar) p

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryShiftTangent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/SliceParallelTransport.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]



omit [T2Space (TangentBundle I M)] in
theorem eventually_intrinsicGeodesic_mem_maxSliceLocus
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {x : M} (hx : x ∈ maxSliceLocus I C) {v : TangentSpace I x}
    (hv : v ∈ sliceTangent I (maxSliceLocus I C) x) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      intrinsicGeodesic (I := I) g hEnorm x v s ∈ maxSliceLocus I C := by
  obtain ⟨O, hOopen, hOeq⟩ := exists_isOpen_inter_eq_maxSliceLocus (I := I) hEnorm hC
  have hOsub : O ∩ C ⊆ maxSliceLocus I C := by
    intro z hz
    rw [← hOeq]
    exact ⟨hz.2, hz.1⟩
  have hxO : x ∈ O := by
    rw [← hOeq] at hx
    exact hx.2
  set γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x v with hγdef
  have hγcont : Continuous γ := intrinsicGeodesic_continuous (I := I) g hEnorm x v
  have hγ0 : γ 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x v
  have hpre : γ ⁻¹' O ∈ 𝓝 (0 : ℝ) := by
    refine hγcont.continuousAt.preimage_mem_nhds ?_
    rw [hγ0]
    exact hOopen.mem_nhds hxO
  obtain ⟨R, hRpos, hRsub⟩ := Metric.mem_nhds_iff.mp hpre
  set T : ℝ := R / 2 with hTdef
  have hTpos : 0 < T := by rw [hTdef]; linarith
  have hTmem : ∀ s ∈ Icc (-T) T, γ s ∈ O := by
    intro s hs
    refine hRsub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> [linarith [hs.1]; linarith [hs.2]]
  have hstay : ∀ s ∈ Icc (0 : ℝ) T, γ s ∈ O := fun s hs =>
    hTmem s ⟨by linarith [hs.1, hTpos], hs.2⟩
  have hfwd := mem_maxSliceLocus_of_mem_sliceTangent hEnorm hC hCclosed hx hv hOsub
    hTpos.le hstay
  have hvneg : -v ∈ sliceTangent I (maxSliceLocus I C) x :=
    (sliceTangent I (maxSliceLocus I C) x).neg_mem hv
  have hstayneg : ∀ s ∈ Icc (0 : ℝ) T,
      intrinsicGeodesic (I := I) g hEnorm x (-v) s ∈ O := by
    intro s hs
    rw [intrinsicGeodesic_neg]
    exact hTmem (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hbwd := mem_maxSliceLocus_of_mem_sliceTangent hEnorm hC hCclosed hx hvneg hOsub
    hTpos.le hstayneg
  filter_upwards [Icc_mem_nhds (by linarith : -T < (0 : ℝ)) hTpos] with s hs
  rcases le_or_gt 0 s with hs0 | hs0
  · exact hfwd s ⟨hs0, hs.2⟩
  · have hmem := hbwd (-s) ⟨by linarith, by linarith [hs.1]⟩
    rwa [intrinsicGeodesic_neg, neg_neg] at hmem



omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem hessFun_transfer
    {g : SmoothRiemannianMetric I M} {F : M → ℝ} {γ : ℝ → M} {t : ℝ} {x : M}
    {a : TangentSpace I x} (hx : γ t = x)
    (ha : (curveVelocity (I := I) γ t : E) = (a : E))
    (h : hessFun (I := I) g F (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) = 0) :
    hessFun (I := I) g F x a a = 0 := by
  subst hx
  have ha' : (curveVelocity (I := I) γ t : TangentSpace I (γ t)) = a := ha
  rw [← ha']
  exact h

omit [T2Space (TangentBundle I M)] in
theorem hessFun_apply_self_eq_zero_of_mem_sliceTangent
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    {x : M} (hx : x ∈ maxSliceLocus I C)
    (hconst : ∀ᶠ z in 𝓝 x, z ∈ maxSliceLocus I C → F z = F x)
    {a : TangentSpace I x} (ha : a ∈ sliceTangent I (maxSliceLocus I C) x) :
    hessFun (I := I) g F x a a = 0 := by
  set γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x a with hγdef
  have hγsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm x a
  have hγ0 : γ 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x a
  have hgeo : IsGeodesic (I := I) g γ :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm x a
  have hmem := eventually_intrinsicGeodesic_mem_maxSliceLocus hEnorm hC hCclosed hx ha
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    rw [← hγ0]
    exact hγsm.continuous.continuousAt
  have hpull : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ maxSliceLocus I C → F (γ s) = F x :=
    htend.eventually hconst
  have heq : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => F x := by
    filter_upwards [hmem, hpull] with s h1 h2 using h2 h1
  have hderiv2 : (deriv^[2] (F ∘ γ)) 0 = 0 := by
    have h2 : deriv (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] deriv (fun _ : ℝ => F x) := heq.deriv
    have h3 : deriv (deriv (F ∘ γ)) 0 = deriv (deriv (fun _ : ℝ => F x)) 0 :=
      Filter.EventuallyEq.deriv_eq h2
    have h4 : deriv (deriv (fun _ : ℝ => F x)) 0 = 0 := by simp
    rw [show (deriv^[2] (F ∘ γ)) 0 = deriv (deriv (F ∘ γ)) 0 from rfl, h3, h4]
  have hHess := deriv2_comp_geo_at (I := I) g hF hγsm (hgeo 0)
  rw [hderiv2] at hHess
  have hvel : (curveVelocity (I := I) γ 0 : E) = (a : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm x a
  exact hessFun_transfer hγ0 hvel hHess.symm

omit [T2Space (TangentBundle I M)] in
theorem hessFun_apply_eq_zero_of_mem_sliceTangent
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    {x : M} (hx : x ∈ maxSliceLocus I C)
    (hconst : ∀ᶠ z in 𝓝 x, z ∈ maxSliceLocus I C → F z = F x)
    {a b : TangentSpace I x} (ha : a ∈ sliceTangent I (maxSliceLocus I C) x)
    (hb : b ∈ sliceTangent I (maxSliceLocus I C) x) :
    hessFun (I := I) g F x a b = 0 := by
  have hsymm := hessFun_symm_of_boundaryless (I := I) g hF x a b
  have hzero : ∀ c : TangentSpace I x, c ∈ sliceTangent I (maxSliceLocus I C) x →
      hessFun (I := I) g F x c c = 0 := fun c hc =>
    hessFun_apply_self_eq_zero_of_mem_sliceTangent hEnorm hC hCclosed hF hx hconst hc
  have hab : a + b ∈ sliceTangent I (maxSliceLocus I C) x :=
    (sliceTangent I (maxSliceLocus I C) x).add_mem ha hb
  have hout : ∀ c : TangentSpace I x, hessFun (I := I) g F x (a + b) c
      = hessFun (I := I) g F x a c + hessFun (I := I) g F x b c := by
    intro c
    rw [LinearMap.map_add (hessFun (I := I) g F x) a b]
    rfl
  have hin : hessFun (I := I) g F x (a + b) (a + b)
      = hessFun (I := I) g F x (a + b) a + hessFun (I := I) g F x (a + b) b :=
    LinearMap.map_add _ a b
  have key : (0 : ℝ) = hessFun (I := I) g F x a a + hessFun (I := I) g F x b a
      + (hessFun (I := I) g F x a b + hessFun (I := I) g F x b b) := by
    rw [← hzero _ hab, hin, hout a, hout b]
  rw [hzero _ ha, hzero _ hb, ← hsymm] at key
  linarith



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem chartRep_sec_diff
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (X : ∀ x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ (fun s => X (γ s)) t) t := by
  let α : M := γ t
  have hbase : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hrepr : ContMDiffAt I 𝓘(ℝ, E) ∞ (chartESectionRepr (I := I) α X) α :=
    (contMDiffAt_section_iff_chartE I α X hbase).mp hX.contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ((chartESectionRepr (I := I) α X) ∘ γ) t :=
    hrepr.comp t hγ.contMDiffAt
  change DifferentiableAt ℝ ((chartESectionRepr (I := I) α X) ∘ γ) t
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem hasDerivAt_inner_gradFun
    (g : SmoothRiemannianMetric I M) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (V : ∀ t : ℝ, TangentSpace I (γ t)) {t : ℝ}
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (gradFun (I := I) g F (γ s)) (V s))
      (hessFun (I := I) g F (γ t) (curveVelocity (I := I) γ t) (V t)
        + g.inner (γ t) (gradFun (I := I) g F (γ t))
          (covDerivAlong (I := I) g γ V t)) t := by
  have hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% fun x => gradFun (I := I) g F x) :=
    gradFun_contMDiff_total_section (I := I) g hF
  have hGdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => gradFun (I := I) g F (γ s)) t) t :=
    chartRep_sec_diff (I := I) hγ (fun x => gradFun (I := I) g F x) hgrad t
  have hinner := metric_compat_hasDerivAt_inner (I := I) (n := ∞) (by simp) g γ
    (fun s => gradFun (I := I) g F (γ s)) V t hγ hGdiff hV
  have hGcov : covDerivAlong (I := I) g γ (fun s => gradFun (I := I) g F (γ s)) t =
      (LeviCivita (I := I) g) (fun x => gradFun (I := I) g F x) (γ t)
        (curveVelocity (I := I) γ t) :=
    covDerivAlong_restrict_eq_leviCivita (I := I) g γ
      (fun x => gradFun (I := I) g F x) t hγ
      (hgrad.contMDiffAt.mdifferentiableAt (by simp))
  have hfirst : g.inner (γ t)
      (covDerivAlong (I := I) g γ (fun s => gradFun (I := I) g F (γ s)) t) (V t)
      = hessFun (I := I) g F (γ t) (curveVelocity (I := I) γ t) (V t) := by
    rw [hGcov]
    exact (hessFun_eq_cov_grad (I := I) g hF (γ t) (curveVelocity (I := I) γ t) (V t)).symm
  rw [hfirst] at hinner
  exact hinner

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem hasDerivAt_inner_gradFun_of_parallel
    (g : SmoothRiemannianMetric I M) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (V : ∀ t : ℝ, TangentSpace I (γ t)) {t : ℝ}
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hpar : covDerivAlong (I := I) g γ V t = 0) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (gradFun (I := I) g F (γ s)) (V s))
      (hessFun (I := I) g F (γ t) (curveVelocity (I := I) γ t) (V t)) t := by
  have h := hasDerivAt_inner_gradFun (I := I) g hF hγ V hV
  rw [hpar] at h
  simpa using h



theorem eq_zero_of_norm_deriv_le_mul_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {y y' : ℝ → F} {a b K t₁ : ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t)
    (hbound : ∀ t ∈ Icc a b, ‖y' t‖ ≤ K * ‖y t‖)
    (ht₁ : t₁ ∈ Icc a b) (h0 : y t₁ = 0) :
    ∀ t ∈ Icc a b, y t = 0 := by
  have hcont : ContinuousOn y (Icc a b) := fun t ht => ((hy t ht).continuousAt).continuousWithinAt
  have hforward : ∀ t ∈ Icc t₁ b, y t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (f' := y')
      (hcont.mono (Icc_subset_Icc_left ht₁.1)) (fun t ht => ?_) h0 (fun t ht => ?_)
    · exact (hy t ⟨le_trans ht₁.1 ht.1, ht.2.le⟩).hasDerivWithinAt
    · exact hbound t ⟨le_trans ht₁.1 ht.1, ht.2.le⟩
  have hbackward : ∀ t ∈ Icc a t₁, y t = 0 := by
    set z : ℝ → F := fun s => y (t₁ - s) with hzdef
    set z' : ℝ → F := fun s => -y' (t₁ - s) with hz'def
    have hzderiv : ∀ s ∈ Icc (0 : ℝ) (t₁ - a), HasDerivAt z (z' s) s := by
      intro s hs
      have hmem : t₁ - s ∈ Icc a b :=
        ⟨by linarith [hs.2], by linarith [hs.1, ht₁.2]⟩
      have hline : HasDerivAt (fun r : ℝ => t₁ - r) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub t₁
      have := HasDerivAt.scomp s (hy (t₁ - s) hmem) hline
      simpa [hzdef, hz'def, Function.comp_def] using this
    have hzcont : ContinuousOn z (Icc (0 : ℝ) (t₁ - a)) := fun s hs =>
      ((hzderiv s hs).continuousAt).continuousWithinAt
    have hzbound : ∀ s ∈ Ico (0 : ℝ) (t₁ - a), ‖z' s‖ ≤ K * ‖z s‖ := by
      intro s hs
      have hmem : t₁ - s ∈ Icc a b :=
        ⟨by linarith [hs.2], by linarith [hs.1, ht₁.2]⟩
      simpa [hzdef, hz'def] using hbound (t₁ - s) hmem
    have hz0 : z 0 = 0 := by simpa [hzdef] using h0
    have hzzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (f' := z')
      hzcont (fun s hs => (hzderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hz0 hzbound
    intro t ht
    have hs : t₁ - t ∈ Icc (0 : ℝ) (t₁ - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := hzzero (t₁ - t) hs
    simpa [hzdef] using this
  intro t ht
  rcases le_or_gt t t₁ with hle | hlt
  · exact hbackward t ⟨ht.1, hle⟩
  · exact hforward t ⟨hlt.le, ht.2⟩



structure IsSliceDefiningFamilyOn (g : SmoothRiemannianMetric I M) (C : Set M)
    {m : ℕ} (F : Fin m → M → ℝ) (W : Set M) : Prop where

  isOpen : IsOpen W

  contMDiff : ∀ i : Fin m, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F i)


  locallyConstant : ∀ z ∈ W, z ∈ maxSliceLocus I C → ∀ i : Fin m,
    ∀ᶠ z' in 𝓝 z, z' ∈ maxSliceLocus I C → F i z' = F i z

  mem_iff : ∀ z ∈ W, z ∈ maxSliceLocus I C → ∀ v : TangentSpace I z,
    (v ∈ sliceTangent I (maxSliceLocus I C) z ↔
      ∀ i : Fin m, g.inner z (gradFun (I := I) g (F i) z) v = 0)

  indep : ∀ z ∈ W, z ∈ maxSliceLocus I C → ∀ c : Fin m → ℝ,
    (∑ i : Fin m, c i • gradFun (I := I) g (F i) z) = 0 → c = 0

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
def sliceGram (g : SmoothRiemannianMetric I M) {m : ℕ} (F : Fin m → M → ℝ) (z : M) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => g.inner z (gradFun (I := I) g (F i) z) (gradFun (I := I) g (F j) z)

def HasSliceDefiningFamilies (g : SmoothRiemannianMetric I M) (C : Set M) : Prop :=
  ∀ x ∈ maxSliceLocus I C, ∃ (m : ℕ) (F : Fin m → M → ℝ) (W : Set M),
    x ∈ W ∧ IsSliceDefiningFamilyOn (I := I) g C F W



omit [T2Space (TangentBundle I M)] in
private theorem forall_mem_sliceTangent_of_gram_bound
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {m : ℕ} {F : Fin m → M → ℝ} {W : Set M}
    (hfam : IsSliceDefiningFamilyOn (I := I) g C F W)
    {τ : ℝ → M} (hτsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ τ)
    {ξ : ∀ t : ℝ, TangentSpace I (τ t)} {a b : ℝ}
    (hξdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) τ ξ t) t)
    (hξpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g τ ξ t = 0)
    (hτN : ∀ t ∈ Icc a b, τ t ∈ maxSliceLocus I C)
    (hτW : ∀ t ∈ Icc a b, τ t ∈ W)
    (hvel : ∀ t ∈ Icc a b,
      curveVelocity (I := I) τ t ∈ sliceTangent I (maxSliceLocus I C) (τ t))
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hgram : ∀ t ∈ Icc a b, ∀ c : Fin m → ℝ,
      δ * ‖c‖ ≤ ‖(sliceGram (I := I) g F (τ t)).mulVec c‖)
    (hbnd : ∀ t ∈ Icc a b, ∀ i j : Fin m,
      |hessFun (I := I) g (F i) (τ t) (curveVelocity (I := I) τ t)
        (gradFun (I := I) g (F j) (τ t))| ≤ B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (h0 : ξ t₀ ∈ sliceTangent I (maxSliceLocus I C) (τ t₀)) :
    ∀ t ∈ Icc a b, ξ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) := by
  classical
  set y : ℝ → (Fin m → ℝ) := fun t i =>
    g.inner (τ t) (gradFun (I := I) g (F i) (τ t)) (ξ t) with hydef
  set y' : ℝ → (Fin m → ℝ) := fun t i =>
    hessFun (I := I) g (F i) (τ t) (curveVelocity (I := I) τ t) (ξ t) with hy'def
  have hmem : ∀ t ∈ Icc a b,
      (ξ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) ↔ y t = 0) := by
    intro t ht
    rw [hfam.mem_iff (τ t) (hτW t ht) (hτN t ht) (ξ t)]
    constructor
    · intro h; funext i; exact h i
    · intro h i; exact congrFun h i
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t := by
    intro t ht
    refine hasDerivAt_pi.2 fun i => ?_
    exact hasDerivAt_inner_gradFun_of_parallel (I := I) g (hfam.contMDiff i) hτsm ξ
      (hξdiff t ht) (hξpar t ht)
  have hbound : ∀ t ∈ Icc a b, ‖y' t‖ ≤ (m * B / δ) * ‖y t‖ := by
    intro t ht
    set Gm : Matrix (Fin m) (Fin m) ℝ := sliceGram (I := I) g F (τ t) with hGmdef
    have hGinj : Function.Injective (Matrix.toLin' Gm) := by
      rw [← LinearMap.ker_eq_bot]
      refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
      have hc0 : Gm.mulVec c = 0 := by simpa [Matrix.toLin'_apply] using hc
      have := hgram t ht c
      rw [← hGmdef, hc0, norm_zero] at this
      have hcn : ‖c‖ ≤ 0 := by nlinarith [norm_nonneg c]
      exact norm_le_zero_iff.1 hcn
    have hGsurj : Function.Surjective (Matrix.toLin' Gm) :=
      LinearMap.injective_iff_surjective.1 hGinj
    obtain ⟨c, hc⟩ := hGsurj (y t)
    have hcmul : Gm.mulVec c = y t := by simpa [Matrix.toLin'_apply] using hc
    have hcnorm : ‖c‖ ≤ ‖y t‖ / δ := by
      have h1 := hgram t ht c
      rw [← hGmdef, hcmul] at h1
      rw [le_div_iff₀ hδ]
      linarith [h1]
    set Wv : TangentSpace I (τ t) :=
      ∑ j : Fin m, c j • gradFun (I := I) g (F j) (τ t) with hWvdef
    have hinnerWv : ∀ i : Fin m,
        g.inner (τ t) (gradFun (I := I) g (F i) (τ t)) Wv = y t i := by
      intro i
      rw [hWvdef, map_sum]
      have : ∀ j : Fin m,
          g.inner (τ t) (gradFun (I := I) g (F i) (τ t))
              (c j • gradFun (I := I) g (F j) (τ t))
            = Gm i j * c j := by
        intro j
        rw [ContinuousLinearMap.map_smul, smul_eq_mul, hGmdef, sliceGram]
        ring
      rw [Finset.sum_congr rfl fun j _ => this j]
      rw [← hcmul, Matrix.mulVec, dotProduct]
    have hrest : ξ t - Wv ∈ sliceTangent I (maxSliceLocus I C) (τ t) := by
      rw [hfam.mem_iff (τ t) (hτW t ht) (hτN t ht)]
      intro i
      rw [ContinuousLinearMap.map_sub, hinnerWv i, hydef]
      simp
    have hzero : ∀ i : Fin m,
        hessFun (I := I) g (F i) (τ t) (curveVelocity (I := I) τ t) (ξ t - Wv) = 0 := by
      intro i
      exact hessFun_apply_eq_zero_of_mem_sliceTangent hEnorm hC hCclosed
        (hfam.contMDiff i) (hτN t ht) (hfam.locallyConstant (τ t) (hτW t ht) (hτN t ht) i)
        (hvel t ht) hrest
    have hcomp : ∀ i : Fin m, y' t i
        = ∑ j : Fin m, c j *
          hessFun (I := I) g (F i) (τ t) (curveVelocity (I := I) τ t)
            (gradFun (I := I) g (F j) (τ t)) := by
      intro i
      have hsplit : ξ t = Wv + (ξ t - Wv) := by abel
      rw [hy'def]
      simp only
      rw [hsplit, LinearMap.map_add]
      rw [hzero i, add_zero, hWvdef, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smul, smul_eq_mul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hstep : ∀ j : Fin m,
        |c j * hessFun (I := I) g (F i) (τ t) (curveVelocity (I := I) τ t)
            (gradFun (I := I) g (F j) (τ t))| ≤ ‖c‖ * B := by
      intro j
      have hcj : |c j| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm c j
      rw [abs_mul]
      exact mul_le_mul hcj (hbnd t ht i j) (abs_nonneg _) (norm_nonneg c)
    have hi : ‖y' t i‖ ≤ (m : ℝ) * (‖c‖ * B) := by
      rw [hcomp i, Real.norm_eq_abs]
      calc |∑ j : Fin m, c j * hessFun (I := I) g (F i) (τ t)
              (curveVelocity (I := I) τ t) (gradFun (I := I) g (F j) (τ t))|
          ≤ ∑ j : Fin m, |c j * hessFun (I := I) g (F i) (τ t)
              (curveVelocity (I := I) τ t) (gradFun (I := I) g (F j) (τ t))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, ‖c‖ * B := Finset.sum_le_sum fun j _ => hstep j
        _ = (m : ℝ) * (‖c‖ * B) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ‖y' t i‖ ≤ (m : ℝ) * (‖c‖ * B) := hi
      _ ≤ (m : ℝ) * ((‖y t‖ / δ) * B) := by
          have := mul_le_mul_of_nonneg_right hcnorm hB
          exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
      _ = (m * B / δ) * ‖y t‖ := by field_simp
  have hy0 : y t₀ = 0 := (hmem t₀ ht₀).1 h0
  have hall := eq_zero_of_norm_deriv_le_mul_norm (K := (m * B / δ)) hderiv hbound ht₀ hy0
  intro t ht
  exact (hmem t ht).2 (hall t ht)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem inner_sum_smul (g : SmoothRiemannianMetric I M) (x : M) {m : ℕ}
    (c : Fin m → ℝ) (v : Fin m → TangentSpace I x) (w : TangentSpace I x) :
    g.inner x w (∑ j : Fin m, c j • v j) = ∑ j : Fin m, c j * g.inner x w (v j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem exists_gram_lower_bound
    {g : SmoothRiemannianMetric I M} {C : Set M} {m : ℕ} {F : Fin m → M → ℝ} {W : Set M}
    (hfam : IsSliceDefiningFamilyOn (I := I) g C F W)
    {x : M} (hxW : x ∈ W) (hxN : x ∈ maxSliceLocus I C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Fin m → ℝ,
      δ * ‖c‖ ≤ ‖(sliceGram (I := I) g F x).mulVec c‖ := by
  classical
  set Gm : Matrix (Fin m) (Fin m) ℝ := sliceGram (I := I) g F x with hGmdef
  have hquad : ∀ c : Fin m → ℝ,
      g.inner x (∑ i : Fin m, c i • gradFun (I := I) g (F i) x)
          (∑ j : Fin m, c j • gradFun (I := I) g (F j) x)
        = ∑ i : Fin m, c i * Gm.mulVec c i := by
    intro c
    rw [g.symm x, inner_sum_smul (I := I) g x c _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [g.symm x, inner_sum_smul (I := I) g x c _ _]
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hGmdef, sliceGram]; ring
  have hinj : Function.Injective (Matrix.toLin' Gm) := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have hc0 : Gm.mulVec c = 0 := by simpa [Matrix.toLin'_apply] using hc
    have hzero : g.inner x (∑ i : Fin m, c i • gradFun (I := I) g (F i) x)
        (∑ j : Fin m, c j • gradFun (I := I) g (F j) x) = 0 := by
      rw [hquad c, hc0]
      simp
    have hV : (∑ i : Fin m, c i • gradFun (I := I) g (F i) x) = 0 := by
      by_contra hne
      exact absurd hzero (ne_of_gt (g.pos x _ hne))
    exact hfam.indep x hxW hxN c hV
  have hbij : Function.Bijective (Matrix.toLin' Gm) :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  set e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective _ hbij with hedef
  set ec : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := e.toContinuousLinearEquiv with hecdef
  set K : ℝ := ‖(ec.symm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))‖ with hKdef
  have hK0 : 0 ≤ K := norm_nonneg _
  have hlow : ∀ c : Fin m → ℝ, ‖c‖ ≤ K * ‖Gm.mulVec c‖ := by
    intro c
    have happ : (ec : (Fin m → ℝ) → (Fin m → ℝ)) c = Gm.mulVec c := by
      simp [hecdef, hedef, Matrix.toLin'_apply]
    have h1 : (ec.symm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ec c) = c :=
      ec.symm_apply_apply c
    calc ‖c‖ = ‖(ec.symm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ec c)‖ := by rw [h1]
      _ ≤ K * ‖(ec : (Fin m → ℝ) → (Fin m → ℝ)) c‖ :=
        (ec.symm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).le_opNorm _
      _ = K * ‖Gm.mulVec c‖ := by rw [happ]
  refine ⟨1 / (K + 1), by positivity, fun c => ?_⟩
  have h2 := hlow c
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (Gm.mulVec c), norm_nonneg c]

omit [T2Space (TangentBundle I M)] in
private theorem exists_local_sliceTangent_iff
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {m : ℕ} {F : Fin m → M → ℝ} {W : Set M}
    (hfam : IsSliceDefiningFamilyOn (I := I) g C F W)
    {τ : ℝ → M} (hτsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ τ)
    {ξ : ∀ t : ℝ, TangentSpace I (τ t)} {a b : ℝ}
    (hξdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) τ ξ t) t)
    (hξpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g τ ξ t = 0)
    (hτN : ∀ t ∈ Icc a b, τ t ∈ maxSliceLocus I C)
    (hvel : ∀ t ∈ Icc a b,
      curveVelocity (I := I) τ t ∈ sliceTangent I (maxSliceLocus I C) (τ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hτ₀ : τ t₀ ∈ W) :
    ∃ ε > 0, ∀ t ∈ Icc a b, |t - t₀| < ε →
      (ξ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) ↔
        ξ t₀ ∈ sliceTangent I (maxSliceLocus I C) (τ t₀)) := by
  classical
  set ν : Fin m → ∀ z : M, TangentSpace I z := fun i z => gradFun (I := I) g (F i) z with hνdef
  have hνsm : ∀ i : Fin m, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (ν i)) := fun i =>
    gradFun_contMDiff_total_section (I := I) g (hfam.contMDiff i)
  set S : Fin m → Fin m → ∀ z : M, TangentSpace I z := fun i j =>
    covApply (LeviCivita (I := I) g) (ν j) (ν i) with hSdef
  have hSsm : ∀ i j : Fin m, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (S i j)) := by
    intro i j
    refine contMDiffOn_univ.mp (covApply_contMDiffOn (cov := LeviCivita (I := I) g)
      (hνsm j) ?_)
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact hνsm i
  set Gf : Fin m → Fin m → ℝ → ℝ := fun i j t => g.inner (τ t) (ν i (τ t)) (ν j (τ t))
    with hGfdef
  set Hf : Fin m → Fin m → ℝ → ℝ := fun i j t =>
    g.inner (τ t) (S i j (τ t)) (curveVelocity (I := I) τ t) with hHfdef
  have hGcont : ∀ i j : Fin m, ContinuousAt (Gf i j) t₀ := by
    intro i j
    exact (metric_compat_hasDerivAt_inner (I := I) (n := ∞) (by simp) g τ
      (fun s => ν i (τ s)) (fun s => ν j (τ s)) t₀ hτsm
      (chartRep_sec_diff (I := I) hτsm (ν i) (hνsm i) t₀)
      (chartRep_sec_diff (I := I) hτsm (ν j) (hνsm j) t₀)).continuousAt
  have hHcont : ∀ i j : Fin m, ContinuousAt (Hf i j) t₀ := by
    intro i j
    exact (metric_compat_hasDerivAt_inner (I := I) (n := ∞) (by simp) g τ
      (fun s => S i j (τ s)) (fun s => curveVelocity (I := I) τ s) t₀ hτsm
      (chartRep_sec_diff (I := I) hτsm (S i j) (hSsm i j) t₀)
      (velocity_chartRepAt_differentiableAt (I := I) τ hτsm t₀)).continuousAt
  have hHess : ∀ (i j : Fin m) (t : ℝ),
      hessFun (I := I) g (F i) (τ t) (curveVelocity (I := I) τ t) (ν j (τ t))
        = Hf i j t := by
    intro i j t
    rw [hessFun_symm_of_boundaryless (I := I) g (hfam.contMDiff i) (τ t)]
    exact hessFun_eq_cov_grad (I := I) g (hfam.contMDiff i) (τ t) (ν j (τ t))
      (curveVelocity (I := I) τ t)
  obtain ⟨δ₀, hδ₀, hδ₀bd⟩ := exists_gram_lower_bound hfam hτ₀ (hτN t₀ ht₀)
  set η : ℝ := δ₀ / (2 * ((m : ℝ) + 1)) with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  set B : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, |Hf i j t₀| with hBdef
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, |Hf i j t₀| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hBle : ∀ i j : Fin m, |Hf i j t₀| + 1 ≤ B := by
    intro i j
    rw [hBdef]
    have hsub : |Hf i j t₀| ≤ ∑ i' : Fin m, ∑ j' : Fin m, |Hf i' j' t₀| := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i' : Fin m => ∑ j' : Fin m, |Hf i' j' t₀|)
        (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j' : Fin m => |Hf i j' t₀|)
        (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  have hev1 : ∀ᶠ t in 𝓝 t₀, τ t ∈ W :=
    (hτsm.continuous.continuousAt).preimage_mem_nhds (hfam.isOpen.mem_nhds hτ₀)
  have hev2 : ∀ᶠ t in 𝓝 t₀, ∀ i j : Fin m, |Gf i j t - Gf i j t₀| < η := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : ContinuousAt (fun t => |Gf i j t - Gf i j t₀|) t₀ :=
      ((hGcont i j).sub continuousAt_const).abs
    have hlt : |Gf i j t₀ - Gf i j t₀| < η := by simpa using hηpos
    exact Filter.Tendsto.eventually_lt_const hlt hc
  have hev3 : ∀ᶠ t in 𝓝 t₀, ∀ i j : Fin m, |Hf i j t - Hf i j t₀| < 1 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : ContinuousAt (fun t => |Hf i j t - Hf i j t₀|) t₀ :=
      ((hHcont i j).sub continuousAt_const).abs
    have hlt : |Hf i j t₀ - Hf i j t₀| < 1 := by simp
    exact Filter.Tendsto.eventually_lt_const hlt hc
  obtain ⟨ε, hεpos, hεsub⟩ :=
    Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3))
  refine ⟨ε, hεpos, fun t ht hdist => ?_⟩
  set a' : ℝ := min t t₀ with ha'def
  set b' : ℝ := max t t₀ with hb'def
  have hsub : Icc a' b' ⊆ Icc a b := by
    refine Icc_subset_Icc ?_ ?_
    · exact le_min ht.1 ht₀.1
    · exact max_le ht.2 ht₀.2
  have hnear : ∀ s ∈ Icc a' b', dist s t₀ < ε := by
    intro s hs
    rw [Real.dist_eq]
    rcases le_total t t₀ with hle | hle
    · have h1 : t ≤ s := by simpa [ha'def, min_eq_left hle] using hs.1
      have h2 : s ≤ t₀ := by simpa [hb'def, max_eq_right hle] using hs.2
      have : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (by linarith)]; ring
      rw [abs_of_nonpos (by linarith)]
      rw [this] at hdist
      linarith
    · have h1 : t₀ ≤ s := by simpa [ha'def, min_eq_right hle] using hs.1
      have h2 : s ≤ t := by simpa [hb'def, max_eq_left hle] using hs.2
      have : |t - t₀| = t - t₀ := by rw [abs_of_nonneg (by linarith)]
      rw [abs_of_nonneg (by linarith)]
      rw [this] at hdist
      linarith
  have hprop : ∀ s ∈ Icc a' b',
      τ s ∈ W ∧ (∀ i j : Fin m, |Gf i j s - Gf i j t₀| < η) ∧
        (∀ i j : Fin m, |Hf i j s - Hf i j t₀| < 1) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hεsub (hnear s hs)
    exact ⟨h1, h2, h3⟩
  have hgram : ∀ s ∈ Icc a' b', ∀ c : Fin m → ℝ,
      (δ₀ / 2) * ‖c‖ ≤ ‖(sliceGram (I := I) g F (τ s)).mulVec c‖ := by
    intro s hs c
    have hdiff : ‖(sliceGram (I := I) g F (τ s)).mulVec c
        - (sliceGram (I := I) g F (τ t₀)).mulVec c‖ ≤ (δ₀ / 2) * ‖c‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have hentry : ∀ j : Fin m,
          |(sliceGram (I := I) g F (τ s) i j - sliceGram (I := I) g F (τ t₀) i j) * c j|
            ≤ η * ‖c‖ := by
        intro j
        rw [abs_mul]
        have h1 : |sliceGram (I := I) g F (τ s) i j
            - sliceGram (I := I) g F (τ t₀) i j| ≤ η := le_of_lt ((hprop s hs).2.1 i j)
        have h2 : |c j| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm c j
        exact mul_le_mul h1 h2 (abs_nonneg _) hηpos.le
      have hrw : ((sliceGram (I := I) g F (τ s)).mulVec c
            - (sliceGram (I := I) g F (τ t₀)).mulVec c) i
          = ∑ j : Fin m,
            (sliceGram (I := I) g F (τ s) i j - sliceGram (I := I) g F (τ t₀) i j) * c j := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
      rw [Real.norm_eq_abs, hrw]
      calc |∑ j : Fin m,
            (sliceGram (I := I) g F (τ s) i j - sliceGram (I := I) g F (τ t₀) i j) * c j|
          ≤ ∑ j : Fin m,
            |(sliceGram (I := I) g F (τ s) i j - sliceGram (I := I) g F (τ t₀) i j) * c j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, η * ‖c‖ := Finset.sum_le_sum fun j _ => hentry j
        _ = (m : ℝ) * (η * ‖c‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (δ₀ / 2) * ‖c‖ := by
            have hkey : (m : ℝ) * η ≤ δ₀ / 2 := by
              rw [hηdef, mul_div_assoc',
                div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              nlinarith [hδ₀.le, Nat.cast_nonneg (α := ℝ) m]
            calc (m : ℝ) * (η * ‖c‖) = ((m : ℝ) * η) * ‖c‖ := by ring
              _ ≤ (δ₀ / 2) * ‖c‖ := mul_le_mul_of_nonneg_right hkey (norm_nonneg c)
    have hbase := hδ₀bd c
    have htri : ‖(sliceGram (I := I) g F (τ t₀)).mulVec c‖
        - ‖(sliceGram (I := I) g F (τ s)).mulVec c‖
        ≤ ‖(sliceGram (I := I) g F (τ s)).mulVec c
          - (sliceGram (I := I) g F (τ t₀)).mulVec c‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    linarith
  have hbnd : ∀ s ∈ Icc a' b', ∀ i j : Fin m,
      |hessFun (I := I) g (F i) (τ s) (curveVelocity (I := I) τ s)
        (gradFun (I := I) g (F j) (τ s))| ≤ B := by
    intro s hs i j
    have := (hprop s hs).2.2 i j
    have h2 : hessFun (I := I) g (F i) (τ s) (curveVelocity (I := I) τ s)
        (gradFun (I := I) g (F j) (τ s)) = Hf i j s := hHess i j s
    rw [h2]
    have h3 : |Hf i j s| ≤ |Hf i j t₀| + 1 := by
      have := abs_sub_abs_le_abs_sub (Hf i j s) (Hf i j t₀)
      linarith [(hprop s hs).2.2 i j]
    linarith [hBle i j]
  have hcore : ∀ t₂ ∈ Icc a' b', ξ t₂ ∈ sliceTangent I (maxSliceLocus I C) (τ t₂) →
      ∀ s ∈ Icc a' b', ξ s ∈ sliceTangent I (maxSliceLocus I C) (τ s) := by
    intro t₂ ht₂ hmem₂
    exact forall_mem_sliceTangent_of_gram_bound hEnorm hC hCclosed hfam hτsm
      (fun s hs => hξdiff s (hsub hs)) (fun s hs => hξpar s (hsub hs))
      (fun s hs => hτN s (hsub hs)) (fun s hs => (hprop s hs).1)
      (fun s hs => hvel s (hsub hs)) (by positivity) hB0 hgram hbnd ht₂ hmem₂
  have ht₀' : t₀ ∈ Icc a' b' := ⟨min_le_right t t₀, le_max_right t t₀⟩
  have ht' : t ∈ Icc a' b' := ⟨min_le_left t t₀, le_max_left t t₀⟩
  constructor
  · intro h; exact hcore t ht' h t₀ ht₀'
  · intro h; exact hcore t₀ ht₀' h t ht'



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem mfderiv_reflect {f : ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f s) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun σ : ℝ => f (s - σ)) 0 1 : E)
      = -(mfderiv 𝓘(ℝ, ℝ) I f s 1 : E) := by
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun σ : ℝ => s - σ) 0
      (-(ContinuousLinearMap.id ℝ ℝ)) := by
    have h : HasFDerivAt (fun σ : ℝ => s - σ) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
      simpa [sub_eq_add_neg] using (hasFDerivAt_id (0 : ℝ)).neg.const_add s
    exact h.hasMFDerivAt
  have hf0 : MDifferentiableAt 𝓘(ℝ, ℝ) I f ((fun σ : ℝ => s - σ) 0) := by
    simpa only [sub_zero] using hf
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun σ : ℝ => f (s - σ)) 0
      ((mfderiv 𝓘(ℝ, ℝ) I f ((fun σ : ℝ => s - σ) 0)).comp
        (-(ContinuousLinearMap.id ℝ ℝ))) :=
    HasMFDerivAt.comp (0 : ℝ) hf0.hasMFDerivAt hline
  have harg : ((fun σ : ℝ => s - σ) 0) = s := by norm_num
  rw [hcomp.mfderiv, harg]
  exact ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ, ℝ) I f s) (1 : ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem curveVelocity_mem_sliceTangent_Icc {S : Set M} {c : ℝ → M} {a b t : ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hab : a < b) (ht : t ∈ Icc a b)
    (hmem : ∀ s ∈ Icc a b, c s ∈ S) :
    curveVelocity (I := I) c t ∈ sliceTangent I S (c t) := by
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c t :=
    hc.contMDiffAt.mdifferentiableAt (by simp)
  rcases lt_or_ge t b with hlt | hge
  · have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), c (t + σ) ∈ S := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with σ hσ
      exact hmem (t + σ) ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2]⟩
    exact curveVelocity_mem_sliceTangent hcd hev
  · have htb : t = b := le_antisymm ht.2 hge
    have hat : a < t := by rw [htb]; exact hab
    have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), c (t - σ) ∈ S := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hat)] with σ hσ
      exact hmem (t - σ) ⟨by linarith [hσ.2], by linarith [hσ.1, ht.2]⟩
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun σ : ℝ => t - σ) 0 := by
      have h : HasFDerivAt (fun σ : ℝ => t - σ) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
        simpa [sub_eq_add_neg] using (hasFDerivAt_id (0 : ℝ)).neg.const_add t
      exact h.hasMFDerivAt.mdifferentiableAt
    have hf0 : MDifferentiableAt 𝓘(ℝ, ℝ) I c ((fun σ : ℝ => t - σ) 0) := by
      simpa only [sub_zero] using hcd
    have hshift : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun σ : ℝ => c (t - σ)) 0 :=
      MDifferentiableAt.comp (0 : ℝ) hf0 hline
    have hmm := mem_sliceTangent_of_curve (I := I) (S := S) (f := fun σ : ℝ => c (t - σ))
      (x := c t) (by simp) hev hshift
    have hrefl : (mfderiv 𝓘(ℝ, ℝ) I (fun σ : ℝ => c (t - σ)) 0 (1 : ℝ) :
        TangentSpace I (c t)) = -(curveVelocity (I := I) c t) := mfderiv_reflect hcd
    rw [hrefl] at hmm
    simpa using (sliceTangent I S (c t)).neg_mem hmm

omit [T2Space (TangentBundle I M)] in
private theorem forall_mem_sliceTangent_of_hasFamilies
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hfam : HasSliceDefiningFamilies (I := I) g C)
    {τ : ℝ → M} (hτsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ τ)
    {ξ : ∀ t : ℝ, TangentSpace I (τ t)} {a b : ℝ}
    (hξdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) τ ξ t) t)
    (hξpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g τ ξ t = 0)
    (hτN : ∀ t ∈ Icc a b, τ t ∈ maxSliceLocus I C)
    (hvel : ∀ t ∈ Icc a b,
      curveVelocity (I := I) τ t ∈ sliceTangent I (maxSliceLocus I C) (τ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (h0 : ξ t₀ ∈ sliceTangent I (maxSliceLocus I C) (τ t₀)) :
    ∀ t ∈ Icc a b, ξ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) := by
  classical
  have hlocal : ∀ s ∈ Icc a b, ∃ ε > 0, ∀ t ∈ Icc a b, |t - s| < ε →
      (ξ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) ↔
        ξ s ∈ sliceTangent I (maxSliceLocus I C) (τ s)) := by
    intro s hs
    obtain ⟨m, F, W, hxW, hfamW⟩ := hfam (τ s) (hτN s hs)
    exact exists_local_sliceTangent_iff hEnorm hC hCclosed hfamW hτsm hξdiff hξpar
      hτN hvel hs hxW
  have : PreconnectedSpace ↥(Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  set T : Set ↥(Icc a b) :=
    {p | ξ (p : ℝ) ∈ sliceTangent I (maxSliceLocus I C) (τ (p : ℝ))} with hTdef
  have hdist : ∀ p q : ↥(Icc a b), ∀ ε : ℝ, q ∈ Metric.ball p ε →
      |(q : ℝ) - (p : ℝ)| < ε := by
    intro p q ε hq
    have h := Metric.mem_ball.mp hq
    rwa [Subtype.dist_eq, Real.dist_eq] at h
  have hTopen : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro p hp
    obtain ⟨ε, hε, hiff⟩ := hlocal (p : ℝ) p.2
    exact ⟨ε, hε, fun q hq => (hiff (q : ℝ) q.2 (hdist p q ε hq)).2 hp⟩
  have hTclosed : IsClosed T := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    obtain ⟨ε, hε, hiff⟩ := hlocal (p : ℝ) p.2
    refine ⟨ε, hε, fun q hq hq' => ?_⟩
    exact hp ((hiff (q : ℝ) q.2 (hdist p q ε hq)).1 hq')
  have huniv : T = Set.univ :=
    IsClopen.eq_univ ⟨hTclosed, hTopen⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : ↥(Icc a b)) ∈ T := by rw [huniv]; exact Set.mem_univ _
  exact hmem



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem mfderiv_symm_apply_mfderiv
    {c : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {x : M} (hxc : x ∈ c.source)
    (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, E) I c.symm (c x) (mfderiv I 𝓘(ℝ, E) c x v) = v := by
  have hcdiff : MDifferentiableAt I 𝓘(ℝ, E) c x := c.mdifferentiableAt (by simp) hxc
  have hcx : c x ∈ c.target := c.toPartialEquiv.map_source hxc
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I c.symm (c x) :=
    c.symm.mdifferentiableAt (by simp) hcx
  have hcomp : mfderiv I I (fun y : M => c.symm (c y)) x =
      (mfderiv 𝓘(ℝ, E) I c.symm (c x)).comp (mfderiv I 𝓘(ℝ, E) c x) :=
    mfderiv_comp x hsymm hcdiff
  have heq : (fun y : M => c.symm (c y)) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hxc] with y hy
    exact c.toPartialEquiv.left_inv hy
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hcomp.symm

omit [T2Space (TangentBundle I M)] in
theorem hasSliceDefiningFamilies_of_totallyConvex
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) :
    HasSliceDefiningFamilies (I := I) g C := by
  classical
  intro x hx
  obtain ⟨c, A, hA, hxc, hdim, himage⟩ :=
    isEmbeddedSlice_maxSliceLocus (I := I) hEnorm hC x hx
  set K : Submodule ℝ E := A.direction with hKdef
  have hAfin : FiniteDimensional ℝ K := hA
  set m : ℕ := Module.finrank ℝ (E ⧸ K) with hmdef
  set bq : Module.Basis (Fin m) ℝ (E ⧸ K) := Module.finBasis ℝ (E ⧸ K) with hbqdef
  set μ : Fin m → (E →L[ℝ] ℝ) := fun i =>
    LinearMap.toContinuousLinearMap ((bq.coord i).comp K.mkQ) with hμdef
  have hμapply : ∀ (i : Fin m) (w : E), μ i w = bq.coord i (K.mkQ w) := fun i w => rfl
  have hker : ∀ w : E, (∀ i : Fin m, μ i w = 0) ↔ w ∈ K := by
    intro w
    constructor
    · intro h
      have hq : K.mkQ w = 0 := by
        refine bq.ext_elem fun i => ?_
        have hi : bq.coord i (K.mkQ w) = 0 := by rw [← hμapply]; exact h i
        simpa using hi
      rwa [← Submodule.ker_mkQ K, LinearMap.mem_ker]
    · intro hw i
      have hq : K.mkQ w = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hw
      rw [hμapply, hq]
      simp
  have hconstA : ∀ (i : Fin m) (y₁ y₂ : E), y₁ ∈ A → y₂ ∈ A → μ i y₁ = μ i y₂ := by
    intro i y₁ y₂ h₁ h₂
    have hsub : y₁ - y₂ ∈ K := AffineSubspace.vsub_mem_direction h₁ h₂
    have := (hker (y₁ - y₂)).2 hsub i
    have hlin : μ i (y₁ - y₂) = μ i y₁ - μ i y₂ := ContinuousLinearMap.map_sub _ _ _
    linarith [hlin ▸ this]
  set f : Fin m → M → ℝ := fun i z => μ i (c z) with hfdef
  have hfOn : ∀ i : Fin m, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) c.source := by
    intro i
    exact (μ i).contMDiff.comp_contMDiffOn c.contMDiffOn
  have hgerm : ∀ i : Fin m, ∃ Fi : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ Fi ∧ Fi =ᶠ[𝓝 x] f i :=
    fun i => DifferentialGeometry.exists_smooth_germ (I := I) c.open_source hxc (hfOn i)
  choose F hFsm hFeq using hgerm
  have hVex : ∀ i : Fin m, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ V, F i z = f i z := by
    intro i
    obtain ⟨S, hS, hSsub⟩ := Filter.eventually_iff_exists_mem.mp (hFeq i)
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hS
    exact ⟨V, hVopen, hxV, fun z hz => hSsub z (hVsub hz)⟩
  choose V hVopen hxV hVeq using hVex
  set W : Set M := c.source ∩ ⋂ i : Fin m, V i with hWdef
  have hWopen : IsOpen W := c.open_source.inter (isOpen_iInter_of_finite hVopen)
  have hxW : x ∈ W := ⟨hxc, Set.mem_iInter.2 hxV⟩
  have hWc : ∀ z ∈ W, z ∈ c.source := fun z hz => hz.1
  have hWF : ∀ z ∈ W, ∀ i : Fin m, F i z = μ i (c z) := by
    intro z hz i
    exact hVeq i z (Set.mem_iInter.1 hz.2 i)
  have hWnhds : ∀ z ∈ W, ∀ i : Fin m, F i =ᶠ[𝓝 z] f i := by
    intro z hz i
    filter_upwards [hWopen.mem_nhds hz] with z' hz'
    exact hWF z' hz' i
  have hmfderivF : ∀ z ∈ W, ∀ (i : Fin m) (v : TangentSpace I z),
      (mfderiv I 𝓘(ℝ, ℝ) (F i) z v : ℝ) = μ i (mfderiv I 𝓘(ℝ, E) c z v) := by
    intro z hz i v
    have hcz : MDifferentiableAt I 𝓘(ℝ, E) c z := c.mdifferentiableAt (by simp) (hWc z hz)
    have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y : M => μ i (c y)) z
        ((μ i).comp (mfderiv I 𝓘(ℝ, E) c z)) :=
      HasMFDerivAt.comp z (μ i).hasMFDerivAt hcz.hasMFDerivAt
    rw [(hWnhds z hz i).mfderiv_eq]
    rw [hcomp.mfderiv]
    rfl
  refine ⟨m, F, W, hxW, ?_, ?_, ?_, ?_, ?_⟩
  · exact hWopen
  · exact hFsm
  · intro z hz hzN i
    filter_upwards [hWopen.mem_nhds hz] with z' hz' hz'N
    rw [hWF z' hz' i, hWF z hz i]
    exact hconstA i (c z') (c z) ((himage.apply_mem_iff (hWc z' hz')).2 hz'N)
      ((himage.apply_mem_iff (hWc z hz)).2 hzN)
  · intro z hz hzN v
    have hst := sliceTangent_eq_comap (I := I) hzN hA (hWc z hz) himage
    constructor
    · intro hv i
      have hv' : mfderiv I 𝓘(ℝ, E) c z v ∈ K := by rw [hst] at hv; exact hv
      rw [gradFun_metricDual (I := I) g (F i) z v, hmfderivF z hz i v]
      exact (hker _).2 hv' i
    · intro h
      have hall : ∀ i : Fin m, μ i (mfderiv I 𝓘(ℝ, E) c z v) = 0 := by
        intro i
        rw [← hmfderivF z hz i v, ← gradFun_metricDual (I := I) g (F i) z v]
        exact h i
      rw [hst]
      exact (hker _).1 hall
  · intro z hz hzN cf hcf
    have hzero : ∀ v : TangentSpace I z,
        ∑ i : Fin m, cf i * μ i (mfderiv I 𝓘(ℝ, E) c z v) = 0 := by
      intro v
      have h1 : g.inner z v (∑ i : Fin m, cf i • gradFun (I := I) g (F i) z) = 0 := by
        rw [hcf]
        simp
      rw [inner_sum_smul (I := I) g z cf _ v] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [g.symm z v, gradFun_metricDual (I := I) g (F i) z v, hmfderivF z hz i v]
    have hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, E) c z) := by
      have hinj : Function.Injective
          ((mfderiv I 𝓘(ℝ, E) c z).toLinearMap : TangentSpace I z →ₗ[ℝ] E) := by
        intro v w hvw
        have h1 := mfderiv_symm_apply_mfderiv (c := c) (hWc z hz) v
        have h2 := mfderiv_symm_apply_mfderiv (c := c) (hWc z hz) w
        rw [← h1, ← h2]
        exact congrArg _ hvw
      have hfin : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E := rfl
      have : FiniteDimensional ℝ (TangentSpace I z) :=
        inferInstanceAs (FiniteDimensional ℝ E)
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
    have hall : ∀ w : E, ∑ i : Fin m, cf i * μ i w = 0 := by
      intro w
      obtain ⟨v, hv⟩ := hsurj w
      rw [← hv]
      exact hzero v
    funext j
    obtain ⟨w₀, hw₀⟩ := Submodule.mkQ_surjective K (bq j)
    have hj := hall w₀
    have hcoord : ∀ i : Fin m, cf i * μ i w₀ = if i = j then cf i else 0 := by
      intro i
      rw [hμapply, hw₀, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [hcoord] at hj
    rw [Finset.sum_ite_eq' Finset.univ j cf] at hj
    simpa using hj



omit [T2Space (TangentBundle I M)] in
theorem hasSliceParallelTransport_of_hasSliceDefiningFamilies
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hfam : HasSliceDefiningFamilies (I := I) g C) :
    HasSliceParallelTransport (I := I) g hEnorm C := by
  intro y u ξ L hξ hτN hξ0 t ht
  set τ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm y u with hτdef
  have hτsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ τ :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm y u
  rcases lt_or_ge 0 L with hL | hL
  · have hvel : ∀ s ∈ Icc (0 : ℝ) L,
        curveVelocity (I := I) τ s ∈ sliceTangent I (maxSliceLocus I C) (τ s) := fun s hs =>
      curveVelocity_mem_sliceTangent_Icc hτsm hL hs hτN
    exact forall_mem_sliceTangent_of_hasFamilies hEnorm hC hCclosed hfam hτsm
      hξ.1 hξ.2.1 hτN hvel (left_mem_Icc.2 hL.le) hξ0 t ht
  · rcases lt_or_ge L 0 with hLneg | hL0
    · exact absurd (le_trans ht.1 ht.2) (not_le.2 hLneg)
    · have hL0' : L = 0 := le_antisymm hL hL0
      have ht0 : t = 0 := le_antisymm (by rw [← hL0']; exact ht.2) ht.1
      rw [ht0]
      exact hξ0

omit [T2Space (TangentBundle I M)] in
theorem hasSliceParallelTransport_of_totallyConvex
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C) :
    HasSliceParallelTransport (I := I) g hEnorm C :=
  hasSliceParallelTransport_of_hasSliceDefiningFamilies hEnorm hC hCclosed
    (hasSliceDefiningFamilies_of_totallyConvex hEnorm hC)

omit [T2Space (TangentBundle I M)] in
theorem forall_mem_sliceTangent_of_parallel
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {τ : ℝ → M} (hτsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ τ)
    {ξ : ∀ t : ℝ, TangentSpace I (τ t)} {a b : ℝ}
    (hξdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) τ ξ t) t)
    (hξpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g τ ξ t = 0)
    (hτN : ∀ t ∈ Icc a b, τ t ∈ maxSliceLocus I C)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (h0 : ξ t₀ ∈ sliceTangent I (maxSliceLocus I C) (τ t₀)) :
    ∀ t ∈ Icc a b, ξ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) := by
  rcases lt_or_ge a b with hab | hab
  · have hvel : ∀ t ∈ Icc a b,
        curveVelocity (I := I) τ t ∈ sliceTangent I (maxSliceLocus I C) (τ t) :=
      fun t ht => curveVelocity_mem_sliceTangent_Icc hτsm hab ht hτN
    exact forall_mem_sliceTangent_of_hasFamilies hEnorm hC hCclosed
      (hasSliceDefiningFamilies_of_totallyConvex hEnorm hC) hτsm hξdiff hξpar hτN
      hvel ht₀ h0
  · intro t ht
    have htt : t = t₀ :=
      le_antisymm (le_trans (le_trans ht.2 hab) ht₀.1)
        (le_trans (le_trans ht₀.2 hab) ht.1)
    subst htt
    exact h0

theorem parallelShift_mem_maxSliceLocus_of_totallyConvex
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {y : M} {u : TangentSpace I y}
    {ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)} {L : ℝ}
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L)
    (hτ : ∀ t ∈ Icc (0 : ℝ) L,
      intrinsicGeodesic (I := I) g hEnorm y u t ∈ maxSliceLocus I C)
    (hξ0 : ξ 0 ∈ sliceTangent I (maxSliceLocus I C)
      (intrinsicGeodesic (I := I) g hEnorm y u 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L)
    {h : ℝ} (hh : |h| < Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t)
      (relBoundary I C)) :
    parallelShift (I := I) g hEnorm y u ξ h t ∈ maxSliceLocus I C :=
  parallelShift_mem_maxSliceLocus_of_sliceParallelTransport hEnorm hC hCclosed
    (hasSliceParallelTransport_of_totallyConvex hEnorm hC hCclosed) hξ hτ hξ0 ht hh

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/SliceParallelTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SoulExists.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem shavingConcavity_of_sec_nonneg'
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    ShavingConcavity (I := I) g :=
  shavingConcavity_of_sec_nonneg (I := I) g hEnorm hsec
    (fun _ hC hCclosed => hasSliceParallelTransport_of_totallyConvex (I := I) hEnorm hC hCclosed)

theorem exists_soul_set_of_sec_nonneg' [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E :=
  exists_soul_set_of_sec_nonneg (I := I) g hEnorm hsec
    (fun _ hC hCclosed => hasSliceParallelTransport_of_totallyConvex (I := I) hEnorm hC hCclosed) p

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SoulExists.lean ======
