-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/ConformalScalar.lean, DifferentialGeometry/Geometry/Curvature/ConformalScalarImprovement.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ScalarRounding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Conformal
import Submission.DG.Geometry.Curvature.ScalarSectional
import Submission.DG.Geometry.Operator.OrthonormalTrace
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Geometry.Metric.Conformal.OfContDiff
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Operator.ParallelPotential
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.ConformalEstimates
import Submission.DG.Geometry.Curvature.ScalarRoundCylinder
import Submission.DG.Geometry.Operator.Restriction
import Submission.DG.Geometry.Operator.Cylinder
import Submission.DG.Geometry.Metric.DerivativeENorm
import Submission.DG.Geometry.Metric.RoundCylinder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/ConformalScalar.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
private theorem metricRm04StandardAt_smul_four
    (g : SmoothRiemannianMetric I M) (x : M) (t : ℝ) (u v : TangentSpace I x) :
    metricRm04StandardAt g x (t • u) (t • v) (t • v) (t • u) =
      t ^ 4 * metricRm04StandardAt g x u v v u := by
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedSpace
  rw [rm04_eq_inner_riem, rm04_eq_inner_riem]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem scalar_conformal_frame_trace
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (x : M) (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    metricScalarAt (conformalMetricOfContDiff g F hF) x = Real.exp (-(4 * F x)) *
      ∑ i, ∑ j, metricRm04StandardAt (conformalMetricOfContDiff g F hF) x (B j) (B i) (B i) (B j) := by
  let S := fun i => Real.exp (-F x) • B i
  have hc : Real.exp (2 * F x) * Real.exp (-F x) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hS : ∀ i j, (conformalMetricOfContDiff g F hF).inner x (S i) (S j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    dsimp only [S]
    rw [conformalMetricOfContDiff_inner]
    simp only [map_smul, smul_apply, smul_eq_mul, hB]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, mul_one]
      nlinarith [hc]
    · simp only [hij, ↓reduceIte, mul_zero]
  rw [metricScalarAt_eq_sum_metricRm04StandardAt _ x S hS]
  simp only [S, metricRm04StandardAt_smul_four, ← Finset.mul_sum]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem sum_conformal_correction (n : ℕ) (H : Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) (Q : ℝ) (hQ : ∑ i, d i ^ 2 = Q) :
    (∑ i, ∑ j, (-H j j - H i i + 2 * H j i * (if j = i then 1 else 0) +
      d j ^ 2 + d i ^ 2 - 2 * d j * d i * (if j = i then 1 else 0) -
      Q * (1 - (if j = i then (1 : ℝ) else 0) ^ 2))) =
      -2 * (n - 1 : ℝ) * (∑ i, H i i) - (n - 1 : ℝ) * (n - 2 : ℝ) * Q := by
  classical
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, (1 - if j = i then (1 : ℝ) else 0)) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hd : (∑ i : Fin n, 2 * d i * d i) = 2 * Q := by
    calc
      _ = ∑ i : Fin n, 2 * d i ^ 2 := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [← Finset.mul_sum, hQ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    mul_ite, mul_one, mul_zero, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum, hQ]
  rw [hdiag, hd]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem metricScalarAt_conformalMetric
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g F hF) x = Real.exp (-(2 * F x)) *
      (metricScalarAt g x - 2 * ((Module.finrank ℝ E : ℝ) - 1) *
        laplacian (LeviCivita g) g F x -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
          g.inner x (gradFun g F x) (gradFun g F x)) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  let H := fun i j => hessFun g F x (B i) (B j)
  let d := fun i => mvfderiv I F x (B i)
  let Q := g.inner x (gradFun g F x) (gradFun g F x)
  let C := fun i j => -H j j - H i i + 2 * H j i * (if j = i then 1 else 0) +
    d j ^ 2 + d i ^ 2 - 2 * d j * d i * (if j = i then 1 else 0) -
    Q * (1 - (if j = i then (1 : ℝ) else 0) ^ 2)
  have hQ : ∑ i, d i ^ 2 = Q := (inner_gradFun_self_eq_sum_sq g F x B hB).symm
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      metricRm04StandardAt (conformalMetricOfContDiff g F hF) x (B j) (B i) (B i) (B j) =
        Real.exp (2 * F x) * (metricRm04StandardAt g x (B j) (B i) (B i) (B j) + C i j) := by
    rw [metricRm04StdAt_conformalMetric_plane]
    simp only [hB, ↓reduceIte, mul_one]
    dsimp only [C, H, d, Q]
    ring
  have hsum : (∑ i, ∑ j, C i j) =
      -2 * ((Module.finrank ℝ E : ℝ) - 1) * laplacian (LeviCivita g) g F x -
      ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * Q := by
    have hh := sum_conformal_correction (Module.finrank ℝ E) H d Q hQ
    change (∑ i, ∑ j, C i j) = _ at hh
    rw [show (∑ i, H i i) = laplacian (LeviCivita g) g F x from
      (laplacian_eq_sum_hessFun g F hF x B hB).symm] at hh
    exact hh
  rw [scalar_conformal_frame_trace g F hF x B hB]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← metricScalarAt_eq_sum_metricRm04StandardAt g x B hB, hsum, ← mul_assoc, ← Real.exp_add]
  have he : -(4 * F x) + 2 * F x = -(2 * F x) := by ring
  rw [he]
  dsimp only [Q]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem metricScalarAt_conformalMetric_three
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g F hF) x = Real.exp (-(2 * F x)) *
      (metricScalarAt g x - 4 * ΔG g ⟨F, hF⟩ x -
        2 * g.inner x (gradFun g F x) (gradFun g F x)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  rw [← laplacian_levi_eq g hF x]
  simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 from by norm_num,
    show (3 : ℝ) - 2 = 1 from by norm_num, mul_one, show (2 : ℝ) * 2 = 4 from by norm_num] using
      metricScalarAt_conformalMetric g F hF x

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ConformalScalar.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/ConformalScalarImprovement.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_smul_self)

set_option autoImplicit false
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [BoundarylessManifold I M]

theorem scalar_conformal_improvement_of_parallel_unit_gradient
    (g h : SmoothRiemannianMetric I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hdim : Module.finrank ℝ E = 3)
    (x : M) (ε : ℝ) (hε : ε ≤ 1 / 1000)
    (hsmall : ∀ k : ℕ, k ≤ 1 → metricDerivNorm k h g g x ≤ ε)
    (hunit : g.inner x (gradFun g u x) (gradFun g u x) = 1)
    (hparallel : ∀ v w : TangentSpace I x, hessFun g u x v w = 0)
    (hR : 0 ≤ metricScalarAt h x) (hf0 : f (u x) ≤ 0)
    (hf1 : |deriv f (u x)| ≤ -deriv (deriv f) (u x))
    (hf2 : (deriv f (u x)) ^ 2 ≤ -deriv (deriv f) (u x) / 100) :
    metricScalarAt h x + 2 * (-deriv (deriv f) (u x)) ≤
      metricScalarAt (conformalMetricOfContDiff h (fun y => f (u y)) (hf.contMDiff.comp hu)) x := by
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have hhalf : ε ≤ 1 / 2 := hε.trans (by norm_num)
  let D := -deriv (deriv f) (u x)
  have hD : 0 ≤ D := (abs_nonneg _).trans hf1
  have hdabs : |deriv (deriv f) (u x)| = D :=
    abs_of_nonpos (neg_nonneg.mp hD)
  have hL := abs_laplacian_comp_sub_le_of_parallel_unit_gradient
    g h u hu f hf x ε hhalf hsmall hunit hparallel
  rw [hdim, hdabs] at hL
  norm_num only [Nat.cast_ofNat] at hL
  have hLp := (abs_le.mp hL).2
  have hpε := mul_le_mul_of_nonneg_left hf1 hε0
  have hΔ : laplacian (LeviCivita h) h (fun y => f (u y)) x ≤ -D + 74 * ε * D := by
    dsimp only [D] at hLp hpε ⊢
    nlinarith only [hLp, hpε]
  have henergy := inner_gradFun_le_two_of_metricDerivNorm_le_half
    g h u x ((hsmall 0 (by norm_num)).trans hhalf)
  rw [hunit, mul_one] at henergy
  have hgrad := gradientFun_comp h ((hf.differentiable (by simp)) (u x))
    ((hu.mdifferentiable (by simp)) x)
  simp only [gradient_eq_gradFun] at hgrad
  have hG : h.inner x (gradFun h (fun y => f (u y)) x)
      (gradFun h (fun y => f (u y)) x) ≤ 2 * (deriv f (u x)) ^ 2 := by
    rw [hgrad, metric_inner_smul_self]
    exact (mul_le_mul_of_nonneg_left henergy (sq_nonneg _)).trans_eq (mul_comm _ _)
  have heD := mul_le_mul_of_nonneg_right hε hD
  have hgain : metricScalarAt h x + 2 * D ≤
      metricScalarAt h x - 4 * laplacian (LeviCivita h) h (fun y => f (u y)) x -
        2 * h.inner x (gradFun h (fun y => f (u y)) x)
          (gradFun h (fun y => f (u y)) x) := by
    change (deriv f (u x)) ^ 2 ≤ D / 100 at hf2
    nlinarith only [hΔ, hG, heD, hf2, hD]
  have hs := metricScalarAt_conformalMetric_three h (fun y => f (u y))
    (hf.contMDiff.comp hu) hdim x
  have hfu : ContMDiff I 𝓘(ℝ) ∞ (fun y => f (u y)) := hf.contMDiff.comp hu
  rw [← laplacian_levi_eq h hfu x] at hs
  rw [hs]
  have ht : 1 ≤ Real.exp (-(2 * f (u x))) := Real.one_le_exp_iff.mpr (by linarith)
  have hnonneg : 0 ≤ metricScalarAt h x -
      4 * laplacian (LeviCivita h) h (fun y => f (u y)) x -
        2 * h.inner x (gradFun h (fun y => f (u y)) x)
          (gradFun h (fun y => f (u y)) x) := by linarith
  exact hgain.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hnonneg)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ConformalScalarImprovement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ScalarRounding.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev cylinder := roundCylinderMetric (E := E3) (n := 2)
private abbrev sphereMetric := scaleMetric 2 (by norm_num) (roundMetric (E := E3) (n := 2))

def roundingCollar (A : ℝ) : TopologicalSpace.Opens (S2 × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-A) 0}, isOpen_Ioo.preimage continuous_snd⟩

abbrev roundingReference (A : ℝ) : SmoothRiemannianMetric IC (roundingCollar A) :=
  cylinder.restrictOpen (roundingCollar A)

private theorem height_smooth (A : ℝ) :
    ContMDiff IC 𝓘(ℝ) ∞ (fun y : roundingCollar A => (y : S2 × ℝ).2) :=
  contMDiff_snd.comp (contMDiff_subtype_val (I := IC) (U := roundingCollar A))

def roundingMetric (A : ℝ) (h : SmoothRiemannianMetric IC (roundingCollar A)) :
    SmoothRiemannianMetric IC (roundingCollar A) :=
  conformalMetricOfContDiff h (fun y : roundingCollar A => conformalFactor (y : S2 × ℝ).2)
    (contDiff_conformalFactor.contMDiff.comp (height_smooth A))

private theorem height_gradient_unit (A : ℝ) (x : roundingCollar A) :
    (roundingReference A).inner x
      (gradFun (roundingReference A) (fun y : roundingCollar A => (y : S2 × ℝ).2) x)
      (gradFun (roundingReference A) (fun y : roundingCollar A => (y : S2 × ℝ).2) x) = 1 := by
  have ht := gradFun_restrictOpen cylinder (roundingCollar A) Prod.snd x mdifferentiableAt_snd
  rw [mfderiv_subtype_val_apply] at ht
  have ha := gradFun_height_eq_cylinderAxis sphereMetric (x : S2 × ℝ)
  have hg : gradFun (roundingReference A) (fun y : roundingCollar A => (y : S2 × ℝ).2) x =
      cylinderAxis (I := 𝓡 2) (x : S2 × ℝ) := ht.trans ha
  change cylinder.inner (x : S2 × ℝ) _ _ = 1
  erw [hg]
  exact cylinderMetric_axis_unit sphereMetric (x : S2 × ℝ)

private theorem height_hessian_zero (A : ℝ) (x : roundingCollar A)
    (v w : TangentSpace IC x) :
    hessFun (roundingReference A) (fun y : roundingCollar A => (y : S2 × ℝ).2) x v w = 0 := by
  apply (hessFun_restrictOpen_of_contMDiff cylinder (roundingCollar A) Prod.snd contMDiff_snd x v w).trans
  exact DifferentialGeometry.Geometry.Connection.hessFun_height_cylinderMetric sphereMetric
    (x : S2 × ℝ) _ _

theorem exists_scalar_rounding_collar {η : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 10) :
    ∃ A : ℝ, 0 < A ∧ 2 * A < 1 / 2 ∧
      (∀ z ∈ Ioo (-A) 0,
        conformalFactor z < 0 ∧ 0 < deriv conformalFactor z ∧
          deriv (deriv conformalFactor) z < 0 ∧
          max |conformalFactor z| |deriv conformalFactor z| ≤
            η * (-deriv (deriv conformalFactor) z)) ∧
      intervalDerivativeNorm contDiff_conformalFactor 2 (-A) 0 < η ∧
      ∀ h : SmoothRiemannianMetric IC (roundingCollar A),
        metricDerivENormSupOn univ 2 h (roundingReference A) (roundingReference A) <
          ENNReal.ofReal (1 / 10000 : ℝ) →
        ∀ x : roundingCollar A,
          metricScalarAt h x + 2 * (-deriv (deriv conformalFactor) (x : S2 × ℝ).2) ≤
            metricScalarAt (roundingMetric A h) x := by
  obtain ⟨A, hA, hAsmall, _, hprofile, hnorm⟩ := exists_conformal_collar hη
  refine ⟨A, hA, hAsmall, hprofile, hnorm, ?_⟩
  intro h hclose x
  have hj (k : ℕ) (hk : k ≤ 2) :
      metricDerivNorm k h (roundingReference A) (roundingReference A) x ≤ 1 / 10000 :=
    (metricDerivNorm_lt_of_sup_lt univ 2 h (roundingReference A) (roundingReference A)
      hclose hk (mem_univ x)).le
  have hs := abs_scalar_curvature_restricted_roundCylinder_sub_one_le
    (roundingCollar A) h x (1 / 10000) (by norm_num) hj
  have hR : 0 ≤ metricScalarAt h x := by
    have hh := (abs_le.mp hs).1
    linarith
  obtain ⟨hF, hp, hD, hrel⟩ := hprofile (x : S2 × ℝ).2 x.property
  have hpD : |deriv conformalFactor (x : S2 × ℝ).2| ≤
      (1 / 10 : ℝ) * (-deriv (deriv conformalFactor) (x : S2 × ℝ).2) :=
    ((le_max_right _ _).trans hrel).trans
      (mul_le_mul_of_nonneg_right hηsmall (neg_nonneg.mpr hD.le))
  have hpabs : |deriv conformalFactor (x : S2 × ℝ).2| ≤ 1 / 10 := by
    have hh := norm_iteratedDeriv_le_intervalDerivativeNorm contDiff_conformalFactor
      (m := 2) (j := 1) (by norm_num)
      (show (x : S2 × ℝ).2 ∈ Icc (-A) 0 from ⟨x.property.1.le, x.property.2.le⟩)
    rw [iteratedDeriv_one, Real.norm_eq_abs] at hh
    exact (hh.trans hnorm.le).trans hηsmall
  have hp1 : |deriv conformalFactor (x : S2 × ℝ).2| ≤
      -deriv (deriv conformalFactor) (x : S2 × ℝ).2 := by linarith
  have hp2 : (deriv conformalFactor (x : S2 × ℝ).2) ^ 2 ≤
      -deriv (deriv conformalFactor) (x : S2 × ℝ).2 / 100 := by
    have hh := mul_le_mul hpabs hpD (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [sq_abs (deriv conformalFactor (x : S2 × ℝ).2)]
  exact scalar_conformal_improvement_of_parallel_unit_gradient
    (roundingReference A) h (fun y : roundingCollar A => (y : S2 × ℝ).2) (height_smooth A)
    conformalFactor contDiff_conformalFactor (by simp) x (1 / 10000) (by norm_num)
    (fun k hk => hj k (hk.trans (by norm_num))) (height_gradient_unit A x)
    (height_hessian_zero A x) hR hF.le hp1 hp2

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ScalarRounding.lean ======
