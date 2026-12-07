-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Regularity/DominatedConvergence.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/CrossScaleParabolicTraceContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Group.Tannery
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Defs
import Submission.DG.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceEnergy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Regularity/DominatedConvergence.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open Manifold Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

theorem tendsto_of_coeff_of_summable_bound {α : Type*} {l : Filter α}
    {f : α → TensorHs (I := I) (M := M) g r s σ}
    {v : TensorHs (I := I) (M := M) g r s σ}
    (hcoeff : ∀ i, Tendsto (fun x => (f x).coeff i) l (𝓝 (v.coeff i)))
    {B : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hB : Summable B)
    (hbound : ∀ᶠ x in l, ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * ((f x).coeff i) ^ 2 ≤ B i) :
    Tendsto f l (𝓝 v) := by
  have hsum := (hB.mul_left 2).add (v.weighted_summable.mul_left 2)
  have hlim : Tendsto
      (fun x => ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        ((f x).coeff i - v.coeff i) ^ 2) l (𝓝 (0 : ℝ)) := by
    have hlim := tendsto_tsum_of_dominated_convergence hsum
      (fun i => ((hcoeff i).sub_const (v.coeff i)).pow 2 |>.const_mul
        (tensorSobolevWeight (I := I) (M := M) i σ))
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, tsum_zero] at hlim
    apply hlim
    filter_upwards [hbound] with x hx i
    have hw := tensorSobolevWeight_nonneg (I := I) (M := M) i σ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
    have hsq : ((f x).coeff i - v.coeff i) ^ 2 ≤
        2 * ((f x).coeff i) ^ 2 + 2 * (v.coeff i) ^ 2 := by
      nlinarith [sq_nonneg ((f x).coeff i + v.coeff i)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hw, hx i]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hlim
  have hsub : ∀ x i, (f x - v).coeff i = (f x).coeff i - v.coeff i := by
    intro x i
    simp only [sub_eq_add_neg, add_coeff, neg_coeff]
  simpa only [Real.sqrt_zero, Function.comp_def, norm_eq_sqrt_tsum, hsub] using hroot

theorem continuousOn_of_coeff_of_summable_bound {α : Type*} [TopologicalSpace α]
    {K : Set α} {f : α → TensorHs (I := I) (M := M) g r s σ}
    (hcoeff : ∀ i, ContinuousOn (fun x => (f x).coeff i) K)
    {B : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hB : Summable B)
    (hbound : ∀ x ∈ K, ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * ((f x).coeff i) ^ 2 ≤ B i) :
    ContinuousOn f K := by
  intro x hx
  exact tendsto_of_coeff_of_summable_bound (fun i => hcoeff i x hx) hB
    (mem_of_superset self_mem_nhdsWithin fun y hy => hbound y hy)

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Regularity/DominatedConvergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/CrossScaleParabolicTraceContinuity.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open Manifold MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}
variable (u : CrossScaleField (I := I) (M := M) g r s a T)

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private theorem coeffFun_sq_le_initial_add_integral_norm (hT : 0 < T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2 ≤
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i 0) ^ 2 +
        ∫ τ in Ioc 0 T, ‖u.energyIntegrand i τ‖ := by
  rw [u.perMode_energyIdentity i ht]
  gcongr
  calc
    ∫ s in (0 : ℝ)..t, u.energyIntegrand i s ≤ ‖∫ s in (0 : ℝ)..t, u.energyIntegrand i s‖ := Real.le_norm_self _
    _ ≤ ∫ s in Ioc (0 : ℝ) T, ‖u.energyIntegrand i s‖ :=
      u.norm_intervalIntegral_energyIntegrand_le hT i ht

theorem continuousOn_repr : ContinuousOn u.repr (Icc 0 T) := by
  rcases lt_or_ge 0 T with hT | hT
  swap
  · exact (subsingleton_Icc_of_ge hT).continuousOn _
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine TensorHs.continuousOn_of_coeff_of_summable_bound
    (f := u.repr) (σ := a + 1) (K := Icc (0 : ℝ) T)
    (B := fun i => tensorSobolevWeight (I := I) (M := M) i (a + 1) *
      (u.coeffFun i 0) ^ 2 + ∫ τ in Ioc 0 T, ‖u.energyIntegrand i τ‖) ?_ ?_ ?_
  · intro i
    refine (u.continuousOn_coeffFun i).congr ?_
    intro t ht
    exact u.repr_coeff hT ht i
  · exact (u.summable_coeffFun_sq hT hzero).add
      (u.summable_integral_norm_energyIntegrand ⟨hT.le, le_rfl⟩)
  · intro t ht i
    rw [u.repr_coeff hT ht i]
    exact u.coeffFun_sq_le_initial_add_integral_norm hT i ht

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleField
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/CrossScaleParabolicTraceContinuity.lean ======
