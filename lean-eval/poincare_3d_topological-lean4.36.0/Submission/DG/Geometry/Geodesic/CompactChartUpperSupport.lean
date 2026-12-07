-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/QuadraticDeviation.lean, DifferentialGeometry/Analysis/Calculus/UpperSupport/QuadraticPerturbation.lean, DifferentialGeometry/Analysis/Calculus/UpperSupport/AffineComparison.lean, DifferentialGeometry/Analysis/Calculus/UpperSupport/UnitDirections.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Christoffel/CompactBounds.lean, DifferentialGeometry/Geometry/Geodesic/ChartAcceleration.lean, DifferentialGeometry/Geometry/Geodesic/AffineUpperSupport.lean, DifferentialGeometry/Geometry/Geodesic/ChartInitialVelocity.lean, DifferentialGeometry/Geometry/Metric/Coordinates/ChartVelocityBound.lean, DifferentialGeometry/Geometry/Geodesic/CompactChartUpperSupport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.Bounds
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Geodesic.Local
import Submission.DG.Geometry.Geodesic.Local.Existence
import Submission.DG.Geometry.Geodesic.Flow.CrossVectorFieldReduction
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import Submission.DG.Geometry.Metric.Coordinates.ChartFrameBounds
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/QuadraticDeviation.lean ======
section



noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_le_mul_sq_of_second_deriv_sub_le
    {f g : ℝ → E} {r K : ℝ}
    (hf : ∀ t ∈ uIcc 0 r, DifferentiableAt ℝ f t)
    (hg : ∀ t ∈ uIcc 0 r, DifferentiableAt ℝ g t)
    (hf' : ∀ t ∈ uIcc 0 r, DifferentiableAt ℝ (deriv f) t)
    (hg' : ∀ t ∈ uIcc 0 r, DifferentiableAt ℝ (deriv g) t)
    (hvalue : f 0 = g 0) (hvelocity : deriv f 0 = deriv g 0)
    (hsecond : ∀ t ∈ uIcc 0 r, ‖deriv (deriv f) t - deriv (deriv g) t‖ ≤ K) :
    ‖f r - g r‖ ≤ K * r ^ 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hsecond 0 left_mem_uIcc)
  have hfirst : ∀ t ∈ uIcc 0 r, ‖deriv f t - deriv g t‖ ≤ K * ‖r‖ := by
    intro t ht
    have h := (convex_uIcc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => ((hf' s hs).hasDerivAt.sub (hg' s hs).hasDerivAt).hasDerivWithinAt)
      hsecond left_mem_uIcc ht
    have htNorm : ‖t‖ ≤ ‖r‖ := by
      simp only [Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨(le_min (neg_nonpos.mpr (abs_nonneg r)) (neg_abs_le r)).trans ht.1,
          ht.2.trans (max_le (abs_nonneg r) (le_abs_self r))⟩
    have h' : ‖deriv f t - deriv g t‖ ≤ K * ‖t‖ := by
      simpa only [Pi.sub_apply, hvelocity, sub_self, sub_zero] using h
    exact h'.trans (mul_le_mul_of_nonneg_left htNorm hK)
  have h := (convex_uIcc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((hf t ht).hasDerivAt.sub (hg t ht).hasDerivAt).hasDerivWithinAt)
    hfirst left_mem_uIcc right_mem_uIcc
  simpa only [Pi.sub_apply, hvalue, sub_self, sub_zero, Real.norm_eq_abs, mul_assoc,
    ← pow_two, sq_abs] using h

theorem norm_sub_le_mul_sq_of_contDiffAt
    {f g : ℝ → E} {r K : ℝ}
    (hf : ∀ t ∈ uIcc 0 r, ContDiffAt ℝ 2 f t)
    (hg : ∀ t ∈ uIcc 0 r, ContDiffAt ℝ 2 g t)
    (hvalue : f 0 = g 0) (hvelocity : deriv f 0 = deriv g 0)
    (hsecond : ∀ t ∈ uIcc 0 r, ‖deriv (deriv f) t - deriv (deriv g) t‖ ≤ K) :
    ‖f r - g r‖ ≤ K * r ^ 2 :=
  norm_sub_le_mul_sq_of_second_deriv_sub_le
    (fun t ht => (hf t ht).differentiableAt (by norm_num))
    (fun t ht => (hg t ht).differentiableAt (by norm_num))
    (fun t ht => ((hf t ht).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num))
    (fun t ht => ((hg t ht).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num))
    hvalue hvelocity hsecond

theorem eventually_norm_sub_le_mul_sq_of_second_deriv_sub_le
    {f g : ℝ → E} {K : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hvalue : f 0 = g 0) (hvelocity : deriv f 0 = deriv g 0)
    (hsecond : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖deriv (deriv f) t - deriv (deriv g) t‖ ≤ K) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ‖f r - g r‖ ≤ K * r ^ 2 := by
  have hall := (hf.eventually (by norm_num)).and
    ((hg.eventually (by norm_num)).and hsecond)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr
  have hseg : uIcc 0 r ⊆ Metric.ball (0 : ℝ) ε := by
    simpa only [segment_eq_uIcc] using
      (convex_ball (0 : ℝ) ε).segment_subset (Metric.mem_ball_self hε) hr
  exact norm_sub_le_mul_sq_of_contDiffAt
    (fun t ht => (hball (hseg ht)).1)
    (fun t ht => (hball (hseg ht)).2.1) hvalue hvelocity
    (fun t ht => (hball (hseg ht)).2.2)


theorem norm_sub_affine_le_mul_sq_of_second_deriv_le
    {γ : ℝ → E} {v w : E} {r K : ℝ}
    (hγ : ∀ t ∈ uIcc 0 r, ContDiffAt ℝ 2 γ t)
    (hvalue : γ 0 = v) (hvelocity : deriv γ 0 = w)
    (hsecond : ∀ t ∈ uIcc 0 r, ‖deriv (deriv γ) t‖ ≤ K) :
    ‖γ r - (v + r • w)‖ ≤ K * r ^ 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa only [id_eq, one_smul, zero_add] using
      ((hasDerivAt_id t).smul_const w).const_add v
  have hlineDeriv : deriv (fun s : ℝ => v + s • w) = fun _ => w :=
    funext fun t => (hline t).deriv
  apply norm_sub_le_mul_sq_of_contDiffAt (g := fun r : ℝ => v + r • w) hγ
    (fun _ _ => by simpa only [id_eq] using
      contDiffAt_const.add (contDiffAt_id.smul_const w))
  · simpa only [zero_smul, add_zero] using hvalue
  · simpa only [hlineDeriv] using hvelocity
  · intro t ht
    simpa only [hlineDeriv, deriv_const, sub_zero] using hsecond t ht


theorem eventually_norm_sub_affine_le_of_second_deriv_bound_at_zero
    {γ : ℝ → E} {v w : E} {C : ℝ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hw : w ≠ 0)
    (hvalue : γ 0 = v) (hvelocity : deriv γ 0 = w)
    (hsecond : ‖deriv (deriv γ) 0‖ ≤ C * ‖w‖ ^ 2) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      ‖γ r - (v + r • w)‖ ≤ (C + 1) * ‖w‖ ^ 2 * r ^ 2 := by
  have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hγ' : ContDiffAt ℝ 1 (deriv γ) 0 := hγ.derivWithin (by norm_num)
  have hγ'' : ContinuousAt (deriv (deriv γ)) 0 :=
    (hγ'.derivWithin (m := 0) (by norm_num)).continuousAt
  have hstrict : ‖deriv (deriv γ) 0‖ < (C + 1) * ‖w‖ ^ 2 := by
    nlinarith only [hsecond, hwpos]
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖deriv (deriv γ) t‖ ≤ (C + 1) * ‖w‖ ^ 2 :=
    (hγ''.norm.eventually_lt_const hstrict).mono fun _ h => h.le
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa only [id_eq, one_smul, zero_add] using
      ((hasDerivAt_id t).smul_const w).const_add v
  have hlineDeriv : deriv (fun s : ℝ => v + s • w) = fun _ => w :=
    funext fun t => (hline t).deriv
  apply eventually_norm_sub_le_mul_sq_of_second_deriv_sub_le
    (g := fun r : ℝ => v + r • w) hγ
    (by simpa only [id_eq] using contDiffAt_const.add (contDiffAt_id.smul_const w))
  · simpa only [zero_smul, add_zero] using hvalue
  · simpa only [hlineDeriv] using hvelocity
  · simpa only [hlineDeriv, deriv_const, sub_zero] using hbound

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/QuadraticDeviation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/UpperSupport/QuadraticPerturbation.lean ======
section



noncomputable section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

theorem deriv_deriv_add_mul_sq {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) (Q : ℝ) :
    deriv (deriv (fun r => φ r + Q * r ^ 2)) 0 = deriv (deriv φ) 0 + 2 * Q := by
  have hquadratic (r : ℝ) : HasDerivAt (fun s : ℝ => Q * s ^ 2) (Q * (2 * r)) r := by
    simpa using
      ((hasDerivAt_id r).pow 2).const_mul Q
  have hfirst : deriv (fun r => φ r + Q * r ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => deriv φ r + Q * (2 * r)) := by
    filter_upwards [hφ.eventually (by norm_num)] with r hr
    exact ((hr.differentiableAt (by norm_num)).hasDerivAt.add (hquadratic r)).deriv
  rw [hfirst.deriv_eq]
  have hφ' : DifferentiableAt ℝ (deriv φ) 0 :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlinear : HasDerivAt (fun r : ℝ => Q * (2 * r)) (2 * Q) 0 := by
    simpa only [id_eq, mul_one, mul_comm Q 2] using
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul Q
  exact (hφ'.hasDerivAt.add hlinear).deriv

theorem upper_support_add_mul_sq_of_dist_le
    {M : Type*} [PseudoMetricSpace M] {f : M → ℝ} {s : Set M} {L : ℝ≥0}
    (hf : LipschitzOnWith L f s) {β γ : ℝ → M} {φ : ℝ → ℝ} {C D : ℝ}
    (hcenter : β 0 = γ 0)
    (hmem : ∀ᶠ r in 𝓝 (0 : ℝ), β r ∈ s ∧ γ r ∈ s)
    (hdeviation : ∀ᶠ r in 𝓝 (0 : ℝ), dist (β r) (γ r) ≤ C * r ^ 2)
    (hφ : ContDiffAt ℝ 2 φ 0) (htouch : φ 0 = f (γ 0))
    (hupper : (fun r => f (γ r)) ≤ᶠ[𝓝 (0 : ℝ)] φ)
    (hsecond : deriv (deriv φ) 0 ≤ D) :
    ContDiffAt ℝ 2 (fun r => φ r + ((L : ℝ) * C) * r ^ 2) 0 ∧
      (φ 0 + ((L : ℝ) * C) * (0 : ℝ) ^ 2 = f (β 0)) ∧
      ((fun r => f (β r)) ≤ᶠ[𝓝 (0 : ℝ)]
        (fun r => φ r + ((L : ℝ) * C) * r ^ 2)) ∧
      deriv (deriv (fun r => φ r + ((L : ℝ) * C) * r ^ 2)) 0 ≤
        D + 2 * (L : ℝ) * C := by
  refine ⟨hφ.add (by fun_prop), ?_, ?_, ?_⟩
  · simpa only [zero_pow two_ne_zero, mul_zero, add_zero, hcenter] using htouch
  · filter_upwards [hmem, hdeviation, hupper] with r hr hdev hup
    have hdiff : f (β r) - f (γ r) ≤ (L : ℝ) * dist (β r) (γ r) :=
      (le_abs_self _).trans (by
        simpa only [Real.dist_eq] using hf.dist_le_mul (β r) hr.1 (γ r) hr.2)
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hdev L.coe_nonneg)
    calc
      f (β r) ≤ f (γ r) + (L : ℝ) * (C * r ^ 2) := by linarith
      _ ≤ φ r + (L : ℝ) * (C * r ^ 2) := by linarith only [hup]
      _ = φ r + ((L : ℝ) * C) * r ^ 2 := by ring
  · rw [deriv_deriv_add_mul_sq hφ]
    nlinarith only [hsecond]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/UpperSupport/QuadraticPerturbation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/UpperSupport/AffineComparison.lean ======
section



noncomputable section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_affine_upper_support_of_curve_upper_support
    {f : E → ℝ} {s : Set E} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
    {v w : E} (hs : s ∈ 𝓝 v) {γ : ℝ → E} {φ : ℝ → ℝ} {C D : ℝ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hvalue : γ 0 = v) (hvelocity : deriv γ 0 = w)
    (hacceleration : ‖deriv (deriv γ) 0‖ ≤ C * ‖w‖ ^ 2)
    (hφ : ContDiffAt ℝ 2 φ 0) (htouch : φ 0 = f (γ 0))
    (hupper : (fun r => f (γ r)) ≤ᶠ[𝓝 (0 : ℝ)] φ)
    (hsecond : deriv (deriv φ) 0 ≤ D * ‖w‖ ^ 2) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = f v ∧
      (fun r => f (v + r • w)) ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧
      deriv (deriv ψ) 0 ≤ (D + 2 * (L : ℝ) * (C + 1)) * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · refine ⟨fun _ => f v, contDiffAt_const, rfl, ?_, ?_⟩
    · exact Eventually.of_forall fun r => by simp only [hw, smul_zero, add_zero, le_refl]
    · simp [hw]
  · have hdeviation : ∀ᶠ r in 𝓝 (0 : ℝ),
        dist (v + r • w) (γ r) ≤ ((C + 1) * ‖w‖ ^ 2) * r ^ 2 := by
      simpa only [dist_eq_norm, norm_sub_rev] using
        eventually_norm_sub_affine_le_of_second_deriv_bound_at_zero
          hγ hw hvalue hvelocity hacceleration
    have hline : ContinuousAt (fun r : ℝ => v + r • w) 0 := by fun_prop
    have hlineMem : ∀ᶠ r in 𝓝 (0 : ℝ), v + r • w ∈ s :=
      hline.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using hs)
    have hγMem : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ s :=
      hγ.continuousAt.preimage_mem_nhds (by simpa only [hvalue] using hs)
    obtain ⟨hψ, hψtouch, hψupper, hψsecond⟩ :=
      upper_support_add_mul_sq_of_dist_le hf
        (by simpa only [zero_smul, add_zero] using hvalue.symm)
        (hlineMem.and hγMem) hdeviation hφ htouch hupper hsecond
    refine ⟨_, hψ, ?_, hψupper, ?_⟩
    · simpa only [zero_smul, add_zero] using hψtouch
    · convert hψsecond using 1; ring

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/UpperSupport/AffineComparison.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/UpperSupport/UnitDirections.lean ======
section



noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem deriv_deriv_comp_mul_left (φ : ℝ → ℝ) (c r : ℝ) :
    deriv (deriv (fun s => φ (c * s))) r = c ^ 2 * deriv (deriv φ) (c * r) := by
  have hfirst : deriv (fun s => φ (c * s)) = fun s => c * deriv φ (c * s) := by
    funext s
    simpa only [smul_eq_mul] using deriv_comp_mul_left c φ s
  rw [hfirst, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  ring

theorem exists_affine_upper_support_of_unit_directions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {v : E} {D : ℝ}
    (hunit : ∀ u : E, ‖u‖ = 1 → ∃ φ : ℝ → ℝ,
      ContDiffAt ℝ 2 φ 0 ∧ φ 0 = f v ∧
      (fun r => f (v + r • u)) ≤ᶠ[𝓝 (0 : ℝ)] φ ∧
      deriv (deriv φ) 0 ≤ D) (w : E) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = f v ∧
      (fun r => f (v + r • w)) ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧
      deriv (deriv ψ) 0 ≤ D * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · refine ⟨fun _ => f v, contDiffAt_const, rfl, ?_, ?_⟩
    · exact Eventually.of_forall fun r => by simp only [hw, smul_zero, add_zero, le_refl]
    · simp [hw]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : E := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hwpos.ne']
  obtain ⟨φ, hφ, hzero, hupper, hsecond⟩ := hunit u hu
  have hc : ContDiffAt ℝ 2 (fun r : ℝ => ‖w‖ * r) 0 :=
    by simpa only [id_eq] using contDiffAt_const.mul contDiffAt_id
  have htendsto : Tendsto (fun r : ℝ => ‖w‖ * r) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hc.continuousAt.tendsto
  refine ⟨fun r => φ (‖w‖ * r), ?_, ?_, ?_, ?_⟩
  · have hφc : ContDiffAt ℝ 2 φ (‖w‖ * 0) := by simpa only [mul_zero] using hφ
    exact hφc.comp 0 hc
  · simpa only [mul_zero] using hzero
  · filter_upwards [htendsto.eventually hupper] with r hr
    have hline : (‖w‖ * r) • u = r • w := by
      dsimp only [u]
      rw [smul_smul]
      congr 1
      field_simp [hwpos.ne']
    simpa only [hline] using hr
  · rw [deriv_deriv_comp_mul_left, mul_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hsecond (sq_nonneg ‖w‖)]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/UpperSupport/UnitDirections.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Christoffel/CompactBounds.lean ======
section



noncomputable section

open Manifold Set
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_norm_chartChristoffel_le_of_isCompact
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i j k,
      ‖chartChristoffel g p i j k x‖ ≤ C := by
  classical
  let F : E → ℝ := fun x => ∑ i, ∑ j, ∑ k, ‖chartChristoffel g p i j k x‖
  have hF : ContinuousOn F K := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_finsetSum
    intro k _
    exact ((chartChristoffel_contDiffOn_interior g p i j k).continuousOn.mono hKt).norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hF
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx i j k
  have hk : ‖chartChristoffel g p i j k x‖ ≤
      ∑ c, ‖chartChristoffel g p i j c x‖ :=
    Finset.single_le_sum (f := fun c => ‖chartChristoffel g p i j c x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hj : (∑ c, ‖chartChristoffel g p i j c x‖) ≤
      ∑ b, ∑ c, ‖chartChristoffel g p i b c x‖ :=
    Finset.single_le_sum (f := fun b => ∑ c, ‖chartChristoffel g p i b c x‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
  have hi : (∑ b, ∑ c, ‖chartChristoffel g p i b c x‖) ≤ F x :=
    Finset.single_le_sum (f := fun a => ∑ b, ∑ c, ‖chartChristoffel g p a b c x‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  exact (hk.trans (hj.trans hi)).trans ((hB (mem_image_of_mem F hx)).trans (le_max_left _ _))

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Christoffel/CompactBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/ChartAcceleration.lean ======
section



noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor.Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem deriv_deriv_extChartAt_comp_eq_of_isGeodesicAt
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hγ : IsGeodesicAt (I := I) g γ t) (p : M)
    (hp : γ t ∈ (chartAt H p).source) :
    deriv (deriv ((extChartAt I p) ∘ γ)) t =
      -chartChristoffelContraction g p
        (deriv ((extChartAt I p) ∘ γ) t) (deriv ((extChartAt I p) ∘ γ) t)
        (extChartAt I p (γ t)) := by
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
    (DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hγ).of_le (by norm_cast)
  let V : ∀ s, TangentSpace I (γ s) := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s 1
  let u : ℝ → E := (extChartAt I p) ∘ γ
  let Y : ℝ → E := chartRepAtBase (I := I) p γ V
  have hsource : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H p).source :=
    hγ2.continuousAt.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds hp)
  have hrep : Y =ᶠ[𝓝 t] deriv u := by
    filter_upwards [DifferentialGeometry.Geometry.eventually_isGeodesicAt hγ, hsource]
      with s hs hsp
    have hsMD :=
      (DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hs).mdifferentiableAt (by simp)
    change (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s 1) = deriv u s
    simpa only [u, fderiv_apply_one_eq_deriv] using!
      MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        hsMD p hsp
  have hacc : covDerivAlong g γ V t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ t hγ2
      hγ.hasGeodesicEquationAt
  have hfixed := covDeriv_chartAt g γ V t p (hγ2.mdifferentiableAt (by norm_num)) hp
    (differentiableAt_chartRepAt_curveVelocity hγ2)
  rw [hacc] at hfixed
  have hbase : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hp
  have hzero : chartCovDerivAlong g p γ Y t = 0 := by
    have h := congrArg
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t)) hfixed
    simpa only [(trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL
      (R := ℝ) hbase, map_zero] using h
  rw [chartCovDerivAlong_def, hrep.deriv_eq, hrep.eq_of_nhds] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem norm_deriv_deriv_extChartAt_comp_le_of_isGeodesicAt
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hγ : IsGeodesicAt (I := I) g γ t) (p : M)
    (hp : γ t ∈ (chartAt H p).source) {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ i j k, ‖chartChristoffel g p i j k (extChartAt I p (γ t))‖ ≤ C) :
    ‖deriv (deriv ((extChartAt I p) ∘ γ)) t‖ ≤
      (C * (∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖) ^ 2 *
        (∑ k, ‖chartModelBasis E k‖)) *
          ‖deriv ((extChartAt I p) ∘ γ) t‖ ^ 2 := by
  rw [deriv_deriv_extChartAt_comp_eq_of_isGeodesicAt g hγ p hp, norm_neg]
  simpa only [pow_two, mul_assoc] using
    norm_chartChristoffelContraction_le g p (extChartAt I p (γ t))
      (deriv ((extChartAt I p) ∘ γ) t) (deriv ((extChartAt I p) ∘ γ) t) hC hΓ

theorem exists_norm_deriv_deriv_extChartAt_comp_le_of_isCompact
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ → M) (t : ℝ),
      IsGeodesicAt (I := I) g γ t → γ t ∈ (chartAt H p).source →
      extChartAt I p (γ t) ∈ K →
      ‖deriv (deriv ((extChartAt I p) ∘ γ)) t‖ ≤
        C * ‖deriv ((extChartAt I p) ∘ γ) t‖ ^ 2 := by
  obtain ⟨B, hB, hΓ⟩ := exists_norm_chartChristoffel_le_of_isCompact g p hK hKt
  refine ⟨B * (∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖) ^ 2 *
    (∑ k, ‖chartModelBasis E k‖), ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg hB (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · intro γ t hγ hp hx
    exact norm_deriv_deriv_extChartAt_comp_le_of_isGeodesicAt g hγ p hp hB
      (hΓ _ hx)

end DifferentialGeometry.Geometry.Riemannian.Geodesic
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/ChartAcceleration.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/AffineUpperSupport.lean ======
section



noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology NNReal

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_affine_chart_upper_support_of_geodesic_upper_support
    (g : SmoothRiemannianMetric I M) (p : M)
    {f : M → ℝ} {s : Set E} {L : ℝ≥0}
    (hf : LipschitzOnWith L (f ∘ (extChartAt I p).symm) s)
    {γ : ℝ → M} (hγ : IsGeodesicAt (I := I) g γ 0)
    (hp : γ 0 ∈ (chartAt H p).source) (hs : s ∈ 𝓝 (extChartAt I p (γ 0)))
    {C D : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ i j k, ‖chartChristoffel g p i j k (extChartAt I p (γ 0))‖ ≤ C)
    {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) (htouch : φ 0 = f (γ 0))
    (hupper : (fun r => f (γ r)) ≤ᶠ[𝓝 (0 : ℝ)] φ)
    (hsecond : deriv (deriv φ) 0 ≤ D * ‖deriv ((extChartAt I p) ∘ γ) 0‖ ^ 2) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = f (γ 0) ∧
      (fun r => f ((extChartAt I p).symm
        (extChartAt I p (γ 0) + r • deriv ((extChartAt I p) ∘ γ) 0))) ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧
      deriv (deriv ψ) 0 ≤
        (D + 2 * (L : ℝ) *
          (C * (∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖) ^ 2 *
            (∑ k, ‖chartModelBasis E k‖) + 1)) *
          ‖deriv ((extChartAt I p) ∘ γ) 0‖ ^ 2 := by
  have hγsmooth := DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hγ
  have hcoord : ContDiffAt ℝ 2 ((extChartAt I p) ∘ γ) 0 :=
    ((contMDiffAt_extChartAt' hp).comp 0 hγsmooth).contDiffAt.of_le (by norm_cast)
  have hsource : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ (chartAt H p).source :=
    hγsmooth.continuousAt.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds hp)
  have hback : ∀ᶠ r in 𝓝 (0 : ℝ),
      (extChartAt I p).symm (extChartAt I p (γ r)) = γ r := by
    filter_upwards [hsource] with r hr
    exact (extChartAt I p).left_inv (by simpa only [extChartAt_source] using hr)
  have hzero : (extChartAt I p).symm (extChartAt I p (γ 0)) = γ 0 :=
    Filter.EventuallyEq.eq_of_nhds hback
  have hupper' :
      (fun r => (f ∘ (extChartAt I p).symm) (((extChartAt I p) ∘ γ) r))
        ≤ᶠ[𝓝 (0 : ℝ)] φ := by
    filter_upwards [hback, hupper] with r hr hu
    simpa only [Function.comp_apply, hr] using hu
  obtain ⟨ψ, hψ, hψzero, hψupper, hψsecond⟩ :=
    DifferentialGeometry.Analysis.exists_affine_upper_support_of_curve_upper_support
      hf hs hcoord rfl rfl
      (norm_deriv_deriv_extChartAt_comp_le_of_isGeodesicAt g hγ p hp hC hΓ)
      hφ (by simpa only [Function.comp_apply, hzero] using htouch) hupper' hsecond
  refine ⟨ψ, hψ, ?_, hψupper, hψsecond⟩
  simpa only [Function.comp_apply, hzero] using hψzero

end DifferentialGeometry.Geometry.Riemannian.Geodesic
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/AffineUpperSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/ChartInitialVelocity.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_geodesic_with_initial_chart_velocity_at
    (g : SmoothRiemannianMetric I M) (p q : M)
    (hq : q ∈ (chartAt H p).source) (w : E) :
    ∃ γ : ℝ → M, γ 0 = q ∧ IsGeodesicAt (I := I) g γ 0 ∧
      deriv ((extChartAt I p) ∘ γ) 0 = w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v : TangentSpace I q := (trivializationAt E (TangentSpace I) p).symmL ℝ q w
  obtain ⟨γ, f, hfzero, hγf, hγzero, hf, hγ⟩ :=
    exists_geodesic_with_initial_velocity_at g q v
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = v := by
    have hh := IsMIntegralCurveAt.mfderiv_proj_one hf (by rw [hfzero]; exact mem_chart_source H q)
    rw [hγf]
    exact hh.trans (congrArg (fun z : TangentBundle I M => (z.snd : E)) hfzero)
  refine ⟨γ, hγzero, hγ, ?_⟩
  have hrep := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
    ((DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hγ).mdifferentiableAt
      (by simp)) p (by rwa [hγzero])
  change (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ 0)
    (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) = deriv ((extChartAt I p) ∘ γ) 0 at hrep
  rw [hvel, hγzero] at hrep
  have hbase : q ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hq
  exact hrep.symm.trans
    ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL
      (R := ℝ) hbase w)

end DifferentialGeometry.Geometry.Riemannian.Geodesic
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/ChartInitialVelocity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Coordinates/ChartVelocityBound.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Tensor.Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem sqrt_inner_sum_le
    (g : SmoothRiemannianMetric I M) (q : M)
    {ι : Type*} (s : Finset ι) (v : ι → TangentSpace I q) :
    Real.sqrt (g.inner q (∑ i ∈ s, v i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, Real.sqrt (g.inner q (v i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (DifferentialGeometry.SmoothRiemannianMetric.gNorm_add_le g q _ _).trans
        (add_le_add le_rfl ih)

omit [FiniteDimensional ℝ E] in
private theorem sqrt_inner_smul
    (g : SmoothRiemannianMetric I M) (q : M) (r : ℝ) (v : TangentSpace I q) :
    Real.sqrt (g.inner q (r • v) (r • v)) =
      |r| * Real.sqrt (g.inner q v v) := by
  rw [DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem exists_pos_sqrt_inner_symmL_le_mul_norm_on_compact
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set M}
    (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) p).baseSet) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ K, ∀ w : E,
      Real.sqrt (g.inner q
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q w)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q w)) ≤ B * ‖w‖ := by
  classical
  obtain ⟨R, hR, hframe⟩ := exists_pos_bound_chartBasisVec_on_compact g p hK hchart
  let A : ℝ := ∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨R * A + 1, by positivity, ?_⟩
  intro q hq w
  have hdecomp : (trivializationAt E (TangentSpace I) p).symmL ℝ q w =
      ∑ i, (chartModelBasis E).repr w i • chartBasisVecFiber (I := I) p i q := by
    conv_lhs => rw [← (chartModelBasis E).sum_repr w]
    rw [map_sum]
    simp only [map_smul, chartBasisVecFiber]
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      |(chartModelBasis E).repr w i| ≤
        ‖((chartModelBasis E).coord i).toContinuousLinearMap‖ * ‖w‖ :=
    (((chartModelBasis E).coord i).toContinuousLinearMap).le_opNorm w
  rw [hdecomp]
  calc
    _ ≤ ∑ i, Real.sqrt (g.inner q
        ((chartModelBasis E).repr w i • chartBasisVecFiber (I := I) p i q)
        ((chartModelBasis E).repr w i • chartBasisVecFiber (I := I) p i q)) :=
      sqrt_inner_sum_le g q Finset.univ _
    _ = ∑ i, |(chartModelBasis E).repr w i| *
        Real.sqrt (g.inner q (chartBasisVecFiber (I := I) p i q)
          (chartBasisVecFiber (I := I) p i q)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sqrt_inner_smul g q _ _
    _ ≤ ∑ i, (‖((chartModelBasis E).coord i).toContinuousLinearMap‖ * ‖w‖) * R := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (hcoord i) (hframe q hq i) (Real.sqrt_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = R * A * ‖w‖ := by
      simp only [A, ← Finset.sum_mul]
      ring
    _ ≤ (R * A + 1) * ‖w‖ := by nlinarith only [norm_nonneg w]

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Coordinates/ChartVelocityBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/CompactChartUpperSupport.lean ======
section



noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology NNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_affine_chart_upper_support_bounds_of_geodesic_support_bounds
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set M}
    (hK : IsCompact K) (hchart : K ⊆ (chartAt H p).source) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧
      ∀ (f : M → ℝ) (L : ℝ≥0) (D : ℝ),
        (∀ γ : ℝ → M, IsGeodesicAt (I := I) g γ 0 → γ 0 ∈ K →
          Real.sqrt (g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) ≤ B →
          ∃ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ 0 ∧ φ 0 = f (γ 0) ∧
            (fun r => f (γ r)) ≤ᶠ[𝓝 (0 : ℝ)] φ ∧ deriv (deriv φ) 0 ≤ D) →
        ∀ q ∈ K, ∀ s : Set E,
          s ∈ 𝓝 (extChartAt I p q) →
          LipschitzOnWith L (f ∘ (extChartAt I p).symm) s →
          ∀ w : E, ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = f q ∧
            (fun r => f ((extChartAt I p).symm (extChartAt I p q + r • w)))
              ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧
            deriv (deriv ψ) 0 ≤ (D + 2 * (L : ℝ) * (C + 1)) * ‖w‖ ^ 2 := by
  have hbase : K ⊆ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hchart
  obtain ⟨B, hB, hspeed⟩ := exists_pos_sqrt_inner_symmL_le_mul_norm_on_compact g p hK hbase
  have hcoords : IsCompact ((extChartAt I p) '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) p).mono
      (by simpa only [extChartAt_source] using hchart))
  have htarget : (extChartAt I p) '' K ⊆ interior (extChartAt I p).target := by
    rintro _ ⟨q, hq, rfl⟩
    rw [(isOpen_extChartAt_target (I := I) p).interior_eq]
    exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hchart hq)
  obtain ⟨A, hA, hΓ⟩ := exists_norm_chartChristoffel_le_of_isCompact g p hcoords htarget
  let C : ℝ := A * (∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖) ^ 2 *
    (∑ k, ‖chartModelBasis E k‖)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hA (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨B, C, hB, hC, ?_⟩
  intro f L D hsupport q hq s hs hf w
  have hqinv : (extChartAt I p).symm (extChartAt I p q) = q :=
    (extChartAt I p).left_inv (by simpa only [extChartAt_source] using hchart hq)
  have hunits : ∀ u : E, ‖u‖ = 1 → ∃ φ : ℝ → ℝ,
      ContDiffAt ℝ 2 φ 0 ∧ φ 0 = (f ∘ (extChartAt I p).symm) (extChartAt I p q) ∧
      (fun r => (f ∘ (extChartAt I p).symm) (extChartAt I p q + r • u))
        ≤ᶠ[𝓝 (0 : ℝ)] φ ∧
      deriv (deriv φ) 0 ≤ D + 2 * (L : ℝ) * (C + 1) := by
    intro u hu
    obtain ⟨γ, hγzero, hγ, hvelocity⟩ :=
      exists_geodesic_with_initial_chart_velocity_at g p q (hchart hq) u
    have hrep := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      ((DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hγ).mdifferentiableAt
        (by simp)) p (by rw [hγzero]; exact hchart hq)
    change (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) = deriv ((extChartAt I p) ∘ γ) 0 at hrep
    rw [hvelocity] at hrep
    have hactual : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) =
        (trivializationAt E (TangentSpace I) p).symmL ℝ (γ 0) u := by
      rw [← hrep]
      exact ((trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt
        (R := ℝ) (by rw [hγzero]; exact hbase hq) _).symm
    have hspeedγ : Real.sqrt (g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) ≤ B := by
      rw [hactual, hγzero]
      simpa only [hu, mul_one] using hspeed q hq u
    obtain ⟨φ, hφ, htouch, hupper, hsecond⟩ :=
      hsupport γ hγ (by rwa [hγzero]) hspeedγ
    obtain ⟨ψ, hψ, hψzero, hψupper, hψsecond⟩ :=
      exists_affine_chart_upper_support_of_geodesic_upper_support g p hf hγ
        (by rw [hγzero]; exact hchart hq) (by rwa [hγzero]) hA
        (hΓ _ (mem_image_of_mem _ (by rwa [hγzero]))) hφ htouch hupper
        (by simpa only [hvelocity, hu, one_pow, mul_one] using hsecond)
    refine ⟨ψ, hψ, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, hqinv, hγzero] using hψzero
    · simpa only [Function.comp_apply, hγzero, hvelocity] using hψupper
    · simpa only [hvelocity, hu, one_pow, mul_one] using hψsecond
  obtain ⟨ψ, hψ, hψzero, hψupper, hψsecond⟩ :=
    DifferentialGeometry.Analysis.exists_affine_upper_support_of_unit_directions hunits w
  refine ⟨ψ, hψ, ?_, hψupper, hψsecond⟩
  simpa only [Function.comp_apply, hqinv] using hψzero

end DifferentialGeometry.Geometry.Riemannian.Geodesic
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/CompactChartUpperSupport.lean ======
