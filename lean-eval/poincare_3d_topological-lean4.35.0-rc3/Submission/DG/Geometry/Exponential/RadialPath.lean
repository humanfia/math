-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Path/Reparametrization.lean, DifferentialGeometry/Geometry/Metric/Path/Reparametrization.lean, DifferentialGeometry/Geometry/Exponential/RadialPath.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.DG.Geometry.Metric.Path.Length
import Mathlib.Analysis.Convex.PathConnected
import Submission.DG.Geometry.Exponential.Smoothness.Domain
import Submission.DG.Geometry.Exponential.MinimizingDomain.Length

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Path/Reparametrization.lean ======
section


noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace Path

section
variable {X : Type*} [TopologicalSpace X] {x y : X}

def withSittingInstants (p : Path x y) : Path x y :=
  p.reparam
    (fun t => ⟨Real.smoothTransition (3 * t - 1),
      Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (by fun_prop)
    (Subtype.ext (Real.smoothTransition.zero_of_nonpos (by norm_num)))
    (Subtype.ext (Real.smoothTransition.one_of_one_le (by norm_num)))

@[simp] theorem withSittingInstants_apply (p : Path x y) (t : unitInterval) :
    p.withSittingInstants t = p
      ⟨Real.smoothTransition (3 * t - 1),
        Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ := rfl

@[simp] theorem range_withSittingInstants (p : Path x y) :
    range p.withSittingInstants = range p := Path.range_reparam _ _ _ _

@[simp] theorem withSittingInstants_refl (x : X) :
    (Path.refl x).withSittingInstants = Path.refl x := Path.refl_reparam _ _ _

theorem extend_withSittingInstants (p : Path x y) :
    p.withSittingInstants.extend =
      p.extend ∘ fun t : ℝ => Real.smoothTransition (3 * t - 1) := by
  funext t
  by_cases ht0 : t ≤ 0
  · rw [Path.extend_of_le_zero _ ht0]
    simp only [Function.comp_apply,
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith),
      Path.extend_zero]
  by_cases ht1 : 1 ≤ t
  · rw [Path.extend_of_one_le _ ht1]
    simp only [Function.comp_apply,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith),
      Path.extend_one]
  rw [Path.extend_apply _ ⟨(not_le.mp ht0).le, (not_le.mp ht1).le⟩]
  exact (p.extend_apply ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).symm

theorem withSittingInstants_eventuallyEq_zero (p : Path x y) :
    p.withSittingInstants.extend =ᶠ[𝓝 0] fun _ : ℝ => x := by
  rw [extend_withSittingInstants]
  filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
  simp only [Function.comp_apply,
    Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith),
    Path.extend_zero]

theorem withSittingInstants_eventuallyEq_one (p : Path x y) :
    p.withSittingInstants.extend =ᶠ[𝓝 1] fun _ : ℝ => y := by
  rw [extend_withSittingInstants]
  filter_upwards [eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
  simp only [Function.comp_apply,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith),
    Path.extend_one]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x y : M}

theorem isContMDiffWithSittingInstants_withSittingInstants {n : ℕ∞} (p : Path x y)
    (hp : ContMDiffOn 𝓘(ℝ, ℝ) I n p.extend (Icc 0 1)) :
    IsContMDiffWithSittingInstants (I := I) n p.withSittingInstants where
  contMDiff := by
    rw [extend_withSittingInstants, ← contMDiffOn_univ]
    apply hp.comp
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      apply ContDiff.of_le _ (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by exact_mod_cast (le_top : n ≤ ⊤))
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
    · intro t _
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  eventuallyEq_zero := p.withSittingInstants_eventuallyEq_zero
  eventuallyEq_one := p.withSittingInstants_eventuallyEq_one

end Path
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Path/Reparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Path/Reparametrization.lean ======
section


noncomputable section

open Set
open scoped ContDiff Manifold

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x y : M}

variable [(x : M) → ENorm (TangentSpace I x)]
  [(x : M) → ENormSMulClass ℝ (TangentSpace I x)]

theorem riemannianELength_withSittingInstants (p : Path x y)
    (hp : MDifferentiableOn 𝓘(ℝ, ℝ) I p.extend (Icc 0 1)) :
    p.withSittingInstants.riemannianELength (I := I) = p.riemannianELength (I := I) := by
  rw [riemannianELength, extend_withSittingInstants]
  have h0 : Real.smoothTransition (3 * (0 : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : Real.smoothTransition (3 * (1 : ℝ) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hmono : Monotone (fun t : ℝ => Real.smoothTransition (3 * t - 1)) :=
    Real.smoothTransition.monotone.comp (by
      intro t s hts
      dsimp
      linarith)
  have hcd : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3 * t - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  rw [Manifold.pathELength_comp_of_monotoneOn zero_le_one
    (hmono.monotoneOn _)
    (hcd.differentiable (by norm_num)).differentiableOn
    (by simpa only [h0, h1] using hp), h0, h1]
  rfl

end Path
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Path/Reparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/RadialPath.lean ======
section


noncomputable section

open Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

def radialPath (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (hv : v ∈ expDomain g p) : Path p (expMap g p v) :=
  ((Path.segment (0 : E) (show E from v)).map'
    ((contMDiffOn_expMap g p).continuousOn.mono (by
      rw [Path.range_segment]
      exact (starConvex_expDomain g p).segment_subset hv))).cast
    (expMap_zero g p).symm rfl

@[simp] theorem radialPath_apply (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ∈ expDomain g p) (t : unitInterval) :
    radialPath g p v hv t = expMap g p ((t : ℝ) • v) := by
  have h (w : E) : (Path.segment (0 : E) w) t = (t : ℝ) • w := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add]
  exact congrArg (fun w : E => expMap g p (show TangentSpace I p from w)) (h v)

theorem eqOn_extend_radialPath (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ∈ expDomain g p) :
    EqOn (radialPath g p v hv).extend (fun t : ℝ => expMap g p (t • v)) (Icc 0 1) := by
  intro t ht
  rw [Path.extend_apply _ ht, radialPath_apply]

theorem range_radialPath (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ∈ expDomain g p) :
    range (radialPath g p v hv) = expMap g p '' segment ℝ 0 v := by
  have h := range_comp
    (f := (Path.segment (0 : E) (show E from v)))
    (g := fun w : E => expMap g p (show TangentSpace I p from w))
  rw [Path.range_segment] at h
  exact h

theorem contMDiffOn_extend_radialPath (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ∈ expDomain g p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (radialPath g p v hv).extend (Icc 0 1) := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => t • (show E from v)) := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.smul contDiff_const
  have h := (contMDiffOn_expMap g p).comp hline.contMDiffOn
    (fun _ ht => smul_mem_expDomain hv ht)
  exact h.congr (eqOn_extend_radialPath g p v hv)

theorem extend_radialPath_withSittingInstants (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ∈ expDomain g p) :
    (radialPath g p v hv).withSittingInstants.extend =
      fun t : ℝ => expMap g p (Real.smoothTransition (3 * t - 1) • v) := by
  rw [Path.extend_withSittingInstants]
  funext t
  exact eqOn_extend_radialPath g p v hv
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem riemannianELength_radialPath [(x : M) → ENorm (TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (v : TangentSpace I p) (hv : v ∈ expDomain g p) :
    (radialPath g p v hv).riemannianELength (I := I) =
      ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => expMap g p (t • v)) (Icc 0 1) :=
    ((contMDiffOn_extend_radialPath g p v hv).of_le (by norm_num)).congr
      (eqOn_extend_radialPath g p v hv).symm
  rw [Path.riemannianELength,
    Manifold.pathELength_congr (eqOn_extend_radialPath g p v hv),
    Geodesic.pathELength_eq_arcLength_of_enorm_eq g zero_le_one
      ((Geodesic.speedSqrt_integrableOn_Icc_of_C1 g zero_le_one hγ).mono_set Ioo_subset_Icc_self)
      (fun t _ => hEnorm _ _)]
  have hdom : (show TangentSpace I p from (1 : ℝ) • (show E from v)) ∈ expDomain g p := by
    change (1 : ℝ) • (show E from v) ∈ expDomain g p
    rw [one_smul]
    exact hv
  simpa only [one_mul] using!
    congrArg ENNReal.ofReal (arcLength_expMap_smul g p (show E from v) hdom)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/RadialPath.lean ======
