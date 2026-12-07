-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Manifold/LinearEquiv.lean, DifferentialGeometry/Analysis/Integration/PlaneRotation.lean, DifferentialGeometry/Analysis/Complex/BoundaryLens/Rotation.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Rotation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Analysis.Integration.Integral.IsometricDerivative
import Submission.DG.Analysis.Complex.CircleRotation
import Submission.DG.Analysis.Complex.BoundaryLens.Geometry
import Submission.DG.Topology.LoopSpace.WeaklyMonotone
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Manifold/LinearEquiv.lean ======
section


noncomputable section
open Manifold
open scoped Manifold

namespace ContinuousLinearEquiv

theorem comp_right_mfderiv
    {V W E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (L : V ≃L[ℝ] W) (u : W → M) (x : V) :
    mfderiv 𝓘(ℝ, V) I (u ∘ L) x =
      (mfderiv 𝓘(ℝ, W) I u (L x)).comp L.toContinuousLinearMap := by
  have hL : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) L x := L.differentiableAt.mdifferentiableAt
  by_cases hu : MDifferentiableAt 𝓘(ℝ, W) I u (L x)
  · rw [mfderiv_comp x hu hL, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    rfl
  · have hc : ¬ MDifferentiableAt 𝓘(ℝ, V) I (u ∘ L) x := by
      intro h
      have hi : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, V) L.symm (L x) :=
        L.symm.differentiableAt.mdifferentiableAt
      have h' : MDifferentiableAt 𝓘(ℝ, V) I (u ∘ L) (L.symm (L x)) :=
        (L.symm_apply_apply x).symm ▸ h
      have heq : ((u ∘ L) ∘ L.symm) = u := by
        funext y
        simp only [Function.comp_apply, L.apply_symm_apply]
      exact hu (heq ▸ h'.comp (L x) hi)
    rw [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hu]
    rfl

end ContinuousLinearEquiv

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Manifold/LinearEquiv.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/PlaneRotation.lean ======
section


noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem quadratic_sum_comp_rotation
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : ℂ →L[ℝ] F) (ζ : Circle) :
    B (L (rotation ζ 1)) (L (rotation ζ 1)) +
      B (L (rotation ζ Complex.I)) (L (rotation ζ Complex.I)) =
        B (L 1) (L 1) + B (L Complex.I) (L Complex.I) := by
  have hζ : (ζ : ℂ) = (ζ : ℂ).re • (1 : ℂ) + (ζ : ℂ).im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im (ζ : ℂ)).symm
  have hζI : (ζ : ℂ) * Complex.I = -(ζ : ℂ).im • (1 : ℂ) + (ζ : ℂ).re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hs : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (ζ : ℂ)
    simp only [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
    nlinarith
  have hL1 := congrArg L hζ
  have hLI := congrArg L hζI
  simp only [map_add, map_smul] at hL1 hLI
  rw [rotation_apply, rotation_apply, mul_one, hL1, hLI]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  calc
    _ = ((ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2) *
      (B (L 1) (L 1) + B (L Complex.I) (L Complex.I)) := by ring
    _ = _ := by rw [hs, one_mul]

theorem integral_quadratic_fderiv_comp_rotation_preimage
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (s : Set ℂ) :
    (∫ z in rotation ζ ⁻¹' s,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in s,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  let e := rotation ζ
  have hd (z : ℂ) : fderiv ℝ (f ∘ rotation ζ) z =
      (fderiv ℝ f (rotation ζ z)).comp (rotation ζ).toContinuousLinearMap :=
    e.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := z)
  have hp (z : ℂ) :
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2 =
      (A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) 1) (fderiv ℝ f (rotation ζ z) 1) +
        A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) Complex.I)
          (fderiv ℝ f (rotation ζ z) Complex.I)) / 2 := by
    rw [hd]
    change (A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) (rotation ζ 1))
      (fderiv ℝ f (rotation ζ z) (rotation ζ 1)) +
      A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) (rotation ζ Complex.I))
        (fderiv ℝ f (rotation ζ z) (rotation ζ Complex.I))) / 2 = _
    rw [quadratic_sum_comp_rotation (A (f (rotation ζ z)))
      (fderiv ℝ f (rotation ζ z)) ζ]
  simp_rw [hp]
  exact e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun z : ℂ => (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2) s

theorem integral_quadratic_fderiv_comp_rotation_closedBall
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in Metric.closedBall (0 : ℂ) R,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  have hs : rotation ζ ⁻¹' Metric.closedBall (0 : ℂ) R = Metric.closedBall (0 : ℂ) R := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map]
  simpa only [hs] using integral_quadratic_fderiv_comp_rotation_preimage A f ζ
    (Metric.closedBall (0 : ℂ) R)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/PlaneRotation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/BoundaryLens/Rotation.lean ======
section


noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Topology
open scoped NNReal

namespace CircleDeg1Lift

theorem continuous_mul_translate (ψ : CircleDeg1Lift) (hψ : Continuous ψ) (d : ℝ) :
    Continuous (ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)) := by
  change Continuous (fun t : ℝ => ψ (d + t))
  exact hψ.comp (continuous_const.add continuous_id)

theorem sub_le_two_thirds_mul_translate (ψ : CircleDeg1Lift)
    (h₁ : ψ (1 / 3 : ℝ) = ψ 0 + 1 / 3)
    (h₂ : ψ (2 / 3 : ℝ) = ψ 0 + 2 / 3) (d : ℝ)
    {a b : ℝ} (hab : b - a ≤ 1 / 3) :
    (ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)) b -
      (ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)) a ≤ 2 / 3 := by
  change ψ (d + b) - ψ (d + a) ≤ 2 / 3
  exact ψ.sub_le_two_thirds_of_map_thirds h₁ h₂ (by linarith)

end CircleDeg1Lift

namespace DifferentialGeometry.Analysis

theorem preimage_rotated_boundaryLens (ζ : Circle) (r : ℝ) :
    rotation ζ ⁻¹' (Metric.closedBall (rotation ζ (-1)) r ∩ Metric.closedBall (0 : ℂ) 1) =
      boundaryLens r := by
  ext z
  simp only [boundaryLens, mem_preimage, mem_inter_iff, Metric.mem_closedBall,
    dist_zero_right, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.dist_map]

theorem preimage_rotated_annular_cap (ζ : Circle) (r R : ℝ) :
    rotation ζ ⁻¹' ({z : ℂ | dist z (rotation ζ (-1)) ∈ Icc r R} ∩
      Metric.closedBall (0 : ℂ) 1) =
      {z : ℂ | dist z (-1) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.dist_map]

theorem lipschitzWith_comp_rotation {M : Type*} [PseudoEMetricSpace M]
    {f : ℂ → M} {K : ℝ≥0} (hf : LipschitzWith K f) (ζ : Circle) :
    LipschitzWith K (f ∘ rotation ζ) := by
  simpa only [mul_one] using hf.comp (rotation ζ).isometry.lipschitzWith

theorem mapsTo_comp_rotation_closedDisk {M : Type*} {f : ℂ → M} {S : Set M}
    (hf : MapsTo f (Metric.closedBall (0 : ℂ) 1) S) (ζ : Circle) :
    MapsTo (f ∘ rotation ζ) (Metric.closedBall (0 : ℂ) 1) S := by
  intro z hz
  apply hf
  simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hz

theorem circle_trace_comp_rotation {M : Type*} (f : ℂ → M) (Γ : loopCircle → M)
    (ψ : ℝ → ℝ)
    (htrace : ∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t : loopCircle))
    (d t : ℝ) :
    (f ∘ rotation (Circle.exp (2 * Real.pi * d))) (circleMap 0 1 (2 * Real.pi * t)) =
      Γ (ψ (d + t) : loopCircle) := by
  rw [Function.comp_apply, rotation_exp_circleMap,
    show 2 * Real.pi * d + 2 * Real.pi * t = 2 * Real.pi * (d + t) by ring, htrace]

theorem circle_lift_trace_comp_rotation {M : Type*} (f : ℂ → M) (Γ : loopCircle → M)
    (ψ : CircleDeg1Lift)
    (htrace : ∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t : loopCircle))
    (d t : ℝ) :
    (f ∘ rotation (Circle.exp (2 * Real.pi * d))) (circleMap 0 1 (2 * Real.pi * t)) =
      Γ ((ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) :
        CircleDeg1Lift)) t : loopCircle) :=
  circle_trace_comp_rotation f Γ ψ htrace d t

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_quadratic_fderiv_comp_rotation_boundaryLens
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (r : ℝ) :
    (∫ z in boundaryLens r,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in Metric.closedBall (rotation ζ (-1)) r ∩ Metric.closedBall (0 : ℂ) 1,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  simpa only [preimage_rotated_boundaryLens] using
    integral_quadratic_fderiv_comp_rotation_preimage A f ζ
      (Metric.closedBall (rotation ζ (-1)) r ∩ Metric.closedBall (0 : ℂ) 1)

theorem integral_quadratic_fderiv_comp_rotation_annular_cap
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (r R : ℝ) :
    (∫ z in {z : ℂ | dist z (-1) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in {z : ℂ | dist z (rotation ζ (-1)) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  simpa only [preimage_rotated_annular_cap] using
    integral_quadratic_fderiv_comp_rotation_preimage A f ζ
      ({z : ℂ | dist z (rotation ζ (-1)) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/BoundaryLens/Rotation.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Rotation.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal Topology



namespace DifferentialGeometry.Topology

open DifferentialGeometry.Geometry (diskExtension diskExtension_coe)

def rotatedDiskMap {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (ζ : Circle) : C(closedDisk, M) :=
  u.comp ⟨fun z => ⟨rotation ζ z, by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
      using z.property⟩,
    ((rotation ζ).continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem rotatedDiskMap_apply {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (ζ : Circle) (z : closedDisk) :
    rotatedDiskMap u ζ z = u ⟨rotation ζ z, by
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        using z.property⟩ := rfl

theorem diskExtension_rotatedDiskMap_eq {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (ζ : Circle) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    diskExtension (rotatedDiskMap u ζ) z = diskExtension u (rotation ζ z) := by
  rw [diskExtension_coe _ ⟨z, hz⟩, rotatedDiskMap_apply,
    diskExtension_coe u ⟨rotation ζ z, by
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        using hz⟩]

theorem rotatedDiskMap_diskBoundary {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (d t : ℝ) :
    rotatedDiskMap u (Circle.exp (2 * Real.pi * d)) (diskBoundary (t : loopCircle)) =
      u (diskBoundary ((d + t : ℝ) : loopCircle)) := by
  apply congrArg u
  apply Subtype.ext
  change rotation (Circle.exp (2 * Real.pi * d)) (diskBoundary (t : loopCircle) : ℂ) =
    (diskBoundary ((d + t : ℝ) : loopCircle) : ℂ)
  simp only [diskBoundary_coe, rotation_apply, Circle.coe_exp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rotatedDiskMap_trace_lift {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (γ : freeLoop M) (ψ : ℝ → ℝ)
    (htrace : ∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ (ψ t : loopCircle))
    (d t : ℝ) :
    rotatedDiskMap u (Circle.exp (2 * Real.pi * d)) (diskBoundary (t : loopCircle)) =
      γ (ψ (d + t) : loopCircle) := by
  rw [rotatedDiskMap_diskBoundary, htrace]

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannian_lipschitz_rotatedDiskMap
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {K : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y)
    (ζ : Circle) (x y : closedDisk) :
    riemannianEDistOf g (rotatedDiskMap u ζ x) (rotatedDiskMap u ζ y) ≤
      (K : ℝ≥0∞) * edist x y := by
  have h := hu ⟨rotation ζ x, by
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        using x.property⟩ ⟨rotation ζ y, by
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        using y.property⟩
  change riemannianEDistOf g (rotatedDiskMap u ζ x) (rotatedDiskMap u ζ y) ≤
    (K : ℝ≥0∞) * edist (rotation ζ (x : ℂ)) (rotation ζ (y : ℂ)) at h
  change riemannianEDistOf g (rotatedDiskMap u ζ x) (rotatedDiskMap u ζ y) ≤
    (K : ℝ≥0∞) * edist (x : ℂ) (y : ℂ)
  simpa only [(rotation ζ).isometry.edist_eq] using h

theorem diskMapEnergyDensity_comp_rotation
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℂ → M) (ζ : Circle) (z : ℂ) :
    diskMapEnergyDensity g (u ∘ rotation ζ) z = diskMapEnergyDensity g u (rotation ζ z) := by
  have hd := (rotation ζ).toContinuousLinearEquiv.comp_right_mfderiv (I := 𝓘(ℝ, E)) u z
  have hd' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ rotation ζ) z : ℂ →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (rotation ζ z) : ℂ →L[ℝ] E).comp
        (rotation ζ).toContinuousLinearMap := hd
  unfold diskMapEnergyDensity diskMapPartial
  change ((g.inner (u (rotation ζ z)) : E →L[ℝ] E →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ rotation ζ) z : ℂ →L[ℝ] E) (1 : ℂ))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ rotation ζ) z : ℂ →L[ℝ] E) (1 : ℂ)) +
    (g.inner (u (rotation ζ z)) : E →L[ℝ] E →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ rotation ζ) z : ℂ →L[ℝ] E) Complex.I)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ rotation ζ) z : ℂ →L[ℝ] E) Complex.I)) / 2 = _
  rw [hd']
  change ((g.inner (u (rotation ζ z)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (rotation ζ z) (rotation ζ 1))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (rotation ζ z) (rotation ζ 1)) +
    (g.inner (u (rotation ζ z)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (rotation ζ z) (rotation ζ Complex.I))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (rotation ζ z) (rotation ζ Complex.I))) / 2 = _
  exact congrArg (fun t : ℝ => t / 2)
    (Analysis.quadratic_sum_comp_rotation
      (g.inner (u (rotation ζ z)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (rotation ζ z) : ℂ →L[ℝ] E) ζ)

theorem integral_diskMapEnergyDensity_comp_rotation_preimage
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℂ → M) (ζ : Circle) (s : Set ℂ) :
    (∫ z in rotation ζ ⁻¹' s, diskMapEnergyDensity g (u ∘ rotation ζ) z) =
      ∫ z in s, diskMapEnergyDensity g u z := by
  simp_rw [diskMapEnergyDensity_comp_rotation]
  exact (rotation ζ).measurePreserving.setIntegral_preimage_emb
    (rotation ζ).toMeasurableEquiv.measurableEmbedding (diskMapEnergyDensity g u) s

theorem integral_diskMapEnergyDensity_rotatedDiskMap_preimage
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) (ζ : Circle)
    {s : Set ℂ} (hs : s ⊆ Metric.closedBall (0 : ℂ) 1) :
    (∫ z in rotation ζ ⁻¹' s, diskMapEnergyDensity g (diskExtension (rotatedDiskMap u ζ)) z) =
      ∫ z in s, diskMapEnergyDensity g (diskExtension u) z := by
  have hsub : rotation ζ ⁻¹' s ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    have h := hs hz
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using h
  rw [← integral_diskMapEnergyDensity_comp_rotation_preimage g (diskExtension u) ζ s]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ae_disk_interior] with z hz
  have heq : diskExtension (rotatedDiskMap u ζ) =ᶠ[𝓝 z] diskExtension u ∘ rotation ζ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact diskExtension_rotatedDiskMap_eq u ζ (Metric.ball_subset_closedBall hw)
  unfold diskMapEnergyDensity diskMapPartial
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

theorem integral_diskMapEnergyDensity_rotatedDiskMap
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) (ζ : Circle) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (rotatedDiskMap u ζ)) z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z := by
  have hs : rotation ζ ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  simpa only [hs] using
    integral_diskMapEnergyDensity_rotatedDiskMap_preimage g u ζ (s := Metric.closedBall 0 1)
      (subset_refl _)

theorem integral_diskMapEnergyDensity_rotatedDiskMap_boundaryLens
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) (ζ : Circle) (a : ℝ) :
    (∫ z in Analysis.boundaryLens a,
      diskMapEnergyDensity g (diskExtension (rotatedDiskMap u ζ)) z) =
      ∫ z in Metric.closedBall (rotation ζ (-1)) a ∩ Metric.closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension u) z := by
  simpa only [Analysis.preimage_rotated_boundaryLens] using
    integral_diskMapEnergyDensity_rotatedDiskMap_preimage g u ζ
      (s := Metric.closedBall (rotation ζ (-1)) a ∩ Metric.closedBall (0 : ℂ) 1)
      inter_subset_right

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Rotation.lean ======
