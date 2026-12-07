-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ConvexProjection.lean, DifferentialGeometry/Geometry/Measure/Area/Euclidean.lean, DifferentialGeometry/Geometry/Measure/Area/EuclideanDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Submission.DG.Analysis.Calculus.Derivative.DifferentialComparison
import Submission.DG.Geometry.Measure.Area.TwoJacobian
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.Analysis.Integration.BallBoundary
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ConvexProjection.lean ======
section











noncomputable section

open scoped InnerProductSpace NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Set E} (hne : s.Nonempty) (hs : IsComplete s) (hc : Convex ℝ s)


def convexProjection (x : E) : s :=
  ⟨(exists_norm_eq_iInf_of_complete_convex hne hs hc x).choose,
    (exists_norm_eq_iInf_of_complete_convex hne hs hc x).choose_spec.1⟩

theorem convexProjection_variational (x : E) (y : s) :
    ⟪x - convexProjection hne hs hc x, (y : E) - convexProjection hne hs hc x⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hc (convexProjection hne hs hc x).property).mp
    (exists_norm_eq_iInf_of_complete_convex hne hs hc x).choose_spec.2 y y.property

@[simp] theorem convexProjection_of_mem (x : s) : convexProjection hne hs hc x = x := by
  apply Subtype.ext
  exact (sub_eq_zero.mp (real_inner_self_nonpos.mp (convexProjection_variational hne hs hc x x))).symm


theorem convexProjection_lipschitz : LipschitzWith 1 (convexProjection hne hs hc) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p : E := convexProjection hne hs hc x
  let q : E := convexProjection hne hs hc y
  let d : E := p - q
  have hx : 0 ≤ ⟪x - p, d⟫_ℝ := by
    have h := convexProjection_variational hne hs hc x (convexProjection hne hs hc y)
    change ⟪x - p, q - p⟫_ℝ ≤ 0 at h
    rw [show q - p = -d by dsimp [d]; abel, inner_neg_right] at h
    linarith
  have hy : ⟪y - q, d⟫_ℝ ≤ 0 :=
    convexProjection_variational hne hs hc y (convexProjection hne hs hc x)
  have hi : ⟪x - y, d⟫_ℝ = ‖d‖ ^ 2 + ⟪x - p, d⟫_ℝ - ⟪y - q, d⟫_ℝ := by
    rw [show x - y = d + (x - p) - (y - q) by dsimp [d]; abel,
      inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  have hC := real_inner_le_norm (x - y) d
  have hmul : ‖d‖ * ‖d‖ ≤ ‖x - y‖ * ‖d‖ := by nlinarith
  change dist p q ≤ (1 : ℝ≥0) * dist x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  change ‖d‖ ≤ ‖x - y‖
  rcases (norm_nonneg d).eq_or_lt with hd | hd
  · rw [← hd]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_of_pos_right hd).mp hmul

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConvexProjection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/Euclidean.lean ======
section















noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]


def euclideanAreaDensity (u : ℂ → E) (z : ℂ) : ℝ :=
  twoJacobian (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)


def euclideanArea (u : ℂ → E) (s : Set ℂ) : ℝ := ∫ z in s, euclideanAreaDensity u z

theorem euclideanAreaDensity_nonneg (u : ℂ → E) (z : ℂ) :
    0 ≤ euclideanAreaDensity u z := twoJacobian_nonneg _ _

theorem euclideanArea_nonneg (u : ℂ → E) (s : Set ℂ) : 0 ≤ euclideanArea u s :=
  integral_nonneg (fun z => euclideanAreaDensity_nonneg u z)

theorem euclideanAreaDensity_eq_zero_of_not_differentiableAt {u : ℂ → E} {z : ℂ}
    (h : ¬ DifferentiableAt ℝ u z) : euclideanAreaDensity u z = 0 := by
  simp [euclideanAreaDensity, fderiv_zero_of_not_differentiableAt h]

@[simp] theorem euclideanAreaDensity_const (q : E) (z : ℂ) :
    euclideanAreaDensity (fun _ => q) z = 0 := by simp [euclideanAreaDensity]

@[simp] theorem euclideanArea_const (q : E) (s : Set ℂ) :
    euclideanArea (fun _ => q) s = 0 := by simp [euclideanArea]


theorem euclideanAreaDensity_smul (u : ℂ → E) (c : ℝ) (z : ℂ) :
    euclideanAreaDensity (c • u) z = c ^ 2 * euclideanAreaDensity u z := by
  simp only [euclideanAreaDensity, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, twoJacobian_smul]
  rw [← pow_two, abs_of_nonneg (sq_nonneg c)]

theorem euclideanArea_smul (u : ℂ → E) (c : ℝ) (s : Set ℂ) :
    euclideanArea (c • u) s = c ^ 2 * euclideanArea u s := by
  simp only [euclideanArea, euclideanAreaDensity_smul, integral_const_mul]


theorem euclideanAreaDensity_comp_le {u : ℂ → E} {f : E → F} {z : ℂ} {L : ℝ≥0}
    (hu : DifferentiableAt ℝ u z) (hcomp : DifferentiableAt ℝ (f ∘ u) z)
    (hf : LipschitzWith L f) :
    euclideanAreaDensity (f ∘ u) z ≤ (L : ℝ) ^ 2 * euclideanAreaDensity u z :=
  twoJacobian_linearMap_le (fderiv ℝ u z).toLinearMap
    (fderiv ℝ (f ∘ u) z).toLinearMap L.coe_nonneg
    (DifferentialGeometry.Analysis.norm_differential_comp_le hu.hasFDerivAt hcomp.hasFDerivAt hf) 1 Complex.I


theorem euclideanAreaDensity_le {u : ℂ → E} {C : ℝ≥0} (hu : LipschitzWith C u) (z : ℂ) :
    euclideanAreaDensity u z ≤ (C : ℝ) ^ 2 := by
  have hD := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := z)
  have h₁ : ‖fderiv ℝ u z 1‖ ≤ C := by
    simpa using (fderiv ℝ u z).le_opNorm (1 : ℂ) |>.trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg (1 : ℂ)))
  have hI : ‖fderiv ℝ u z Complex.I‖ ≤ C := by
    simpa using (fderiv ℝ u z).le_opNorm Complex.I |>.trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg Complex.I))
  calc
    euclideanAreaDensity u z ≤ ‖fderiv ℝ u z 1‖ * ‖fderiv ℝ u z Complex.I‖ :=
      twoJacobian_le_norm_mul _ _
    _ ≤ (C : ℝ) * C := mul_le_mul h₁ hI (norm_nonneg _) C.coe_nonneg
    _ = (C : ℝ) ^ 2 := (pow_two _).symm

section FiniteDimensional

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem measurable_euclideanAreaDensity (u : ℂ → E) : Measurable (euclideanAreaDensity u) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact continuous_twoJacobian.measurable.comp
    ((measurable_fderiv_apply_const ℝ u (1 : ℂ)).prodMk
      (measurable_fderiv_apply_const ℝ u Complex.I))


theorem integrableOn_euclideanAreaDensity {u : ℂ → E} {C : ℝ≥0} (hu : LipschitzWith C u)
    (s : Set ℂ) [IsFiniteMeasure (volume.restrict s)] : IntegrableOn (euclideanAreaDensity u) s := by
  apply Integrable.of_bound (measurable_euclideanAreaDensity u).aestronglyMeasurable ((C : ℝ) ^ 2)
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanAreaDensity_nonneg u z)]
    exact euclideanAreaDensity_le hu z


theorem ae_euclideanAreaDensity_comp_le {u : ℂ → E} {f : E → F} {C L : ℝ≥0}
    (hu : LipschitzWith C u) (hf : LipschitzWith L f) :
    ∀ᵐ z ∂volume, euclideanAreaDensity (f ∘ u) z ≤ (L : ℝ) ^ 2 * euclideanAreaDensity u z := by
  filter_upwards [hu.ae_differentiableAt, (hf.comp hu).ae_differentiableAt] with z hz hz'
  exact euclideanAreaDensity_comp_le hz hz' hf



theorem euclideanArea_comp_le {u : ℂ → E} {f : E → F} {C L : ℝ≥0}
    (hu : LipschitzWith C u) (hf : LipschitzWith L f) (s : Set ℂ)
    [IsFiniteMeasure (volume.restrict s)] :
    euclideanArea (f ∘ u) s ≤ (L : ℝ) ^ 2 * euclideanArea u s := by
  rw [euclideanArea, euclideanArea, ← integral_const_mul]
  exact integral_mono_ae (integrableOn_euclideanAreaDensity (hf.comp hu) s)
    ((integrableOn_euclideanAreaDensity hu s).const_mul _)
    (ae_restrict_of_ae (ae_euclideanAreaDensity_comp_le hu hf))


theorem euclideanArea_union {u : ℂ → E} {C : ℝ≥0} (hu : LipschitzWith C u)
    {s t : Set ℂ} [IsFiniteMeasure (volume.restrict s)] [IsFiniteMeasure (volume.restrict t)]
    (hst : AEDisjoint volume s t) (ht : MeasurableSet t) :
    euclideanArea u (s ∪ t) = euclideanArea u s + euclideanArea u t :=
  setIntegral_union₀ hst ht.nullMeasurableSet
    (integrableOn_euclideanAreaDensity hu s) (integrableOn_euclideanAreaDensity hu t)

end FiniteDimensional

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/Euclidean.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/EuclideanDisk.lean ======
section














noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter ContinuousMap Metric
open DifferentialGeometry.Topology
open scoped NNReal Topology

namespace DifferentialGeometry.Geometry


def diskRetraction : ℂ → closedDisk :=
  convexProjection ⟨0, by simp⟩ isClosed_closedBall.isComplete (convex_closedBall (0 : ℂ) 1)

theorem diskRetraction_lipschitz : LipschitzWith 1 diskRetraction :=
  convexProjection_lipschitz _ _ _

@[simp] theorem diskRetraction_coe (z : closedDisk) : diskRetraction z = z :=
  convexProjection_of_mem _ _ _ z


def diskExtension {Q : Type*} (u : closedDisk → Q) : ℂ → Q := u ∘ diskRetraction

@[simp] theorem diskExtension_coe {Q : Type*} (u : closedDisk → Q) (z : closedDisk) :
    diskExtension u z = u z := by simp [diskExtension]

theorem diskExtension_lipschitz {Q : Type*} [PseudoMetricSpace Q]
    {u : closedDisk → Q} {C : ℝ≥0} (hu : LipschitzWith C u) : LipschitzWith C (diskExtension u) := by
  simpa [diskExtension] using hu.comp diskRetraction_lipschitz


theorem ae_disk_interior : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) 1),
    z ∈ Metric.ball (0 : ℂ) 1 :=
  ae_mem_ball_of_measure_sphere_eq_zero (addHaar_sphere volume (0 : ℂ) 1)


variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]


def euclideanDiskArea (u : closedDisk → E) : ℝ :=
  euclideanArea (diskExtension u) (Metric.closedBall 0 1)



theorem euclideanDiskArea_eq_of_extension (u : closedDisk → E) (U : ℂ → E)
    (hU : ∀ z : closedDisk, U z = u z) :
    euclideanDiskArea u = euclideanArea U (Metric.closedBall 0 1) := by
  apply integral_congr_ae
  filter_upwards [ae_disk_interior] with z hz
  have heq : diskExtension u =ᶠ[𝓝 z] U := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hw' := Metric.ball_subset_closedBall hw
    exact (diskExtension_coe u ⟨w, hw'⟩).trans (hU ⟨w, hw'⟩).symm
  simp only [euclideanAreaDensity, heq.fderiv_eq]

theorem euclideanDiskArea_nonneg (u : closedDisk → E) : 0 ≤ euclideanDiskArea u :=
  euclideanArea_nonneg _ _

@[simp] theorem euclideanDiskArea_const (q : E) : euclideanDiskArea (fun _ => q) = 0 :=
  euclideanArea_const q _

theorem euclideanDiskArea_smul (u : closedDisk → E) (c : ℝ) :
    euclideanDiskArea (c • u) = c ^ 2 * euclideanDiskArea u :=
  euclideanArea_smul (diskExtension u) c _

section FiniteDimensional

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

local instance : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne

theorem integrable_euclideanDiskAreaDensity {u : closedDisk → E} {C : ℝ≥0}
    (hu : LipschitzWith C u) :
    IntegrableOn (euclideanAreaDensity (diskExtension u)) (Metric.closedBall 0 1) :=
  integrableOn_euclideanAreaDensity (diskExtension_lipschitz hu) _


theorem euclideanDiskArea_comp_le {u : closedDisk → E} {f : E → F} {C L : ℝ≥0}
    (hu : LipschitzWith C u) (hf : LipschitzWith L f) :
    euclideanDiskArea (f ∘ u) ≤ (L : ℝ) ^ 2 * euclideanDiskArea u :=
  euclideanArea_comp_le (diskExtension_lipschitz hu) hf _

end FiniteDimensional

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/EuclideanDisk.lean ======
