-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/PathComposition.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FixedPoint

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

universe u v

open Set Function Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathOperator.
def Degree.SmoothODE.pathOperator {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩
      map_add' := by intro u v; ext t; exact map_add (A t) (u t) (v t)
      map_smul' := by intro r u; ext t; exact map_smul (A t) r (u t) } ‖A‖
    (by
      intro u
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
      intro t
      exact
        ((A t).le_opNorm (u t)).trans
          (mul_le_mul (A.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _)
            (norm_nonneg _)))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.norm_pathOperator_le.
theorem Degree.SmoothODE.norm_pathOperator_le {K E F : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : C(K, E →L[ℝ] F)) : ‖pathOperator A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
  intro t
  exact
    ((A t).le_opNorm (u t)).trans
      (mul_le_mul (A.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathOperatorCLM.
set_option backward.isDefEq.respectTransparency false in
def Degree.SmoothODE.pathOperatorCLM {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) :=
  LinearMap.mkContinuous
    { toFun := pathOperator (K := K) (E := E) (F := F)
      map_add' := by intro A B; ext u t; rfl
      map_smul' := by intro r A; ext u t; rfl } 1
    (by
      intro A
      change ‖pathOperator A‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact norm_pathOperator_le A)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.exists_quadratic_remainder_bound.
set_option backward.isDefEq.respectTransparency false in
theorem Degree.SmoothODE.exists_quadratic_remainder_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hdcont : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv (by simp)
  obtain ⟨C₀, hC₀⟩ :=
    (ProperSpace.isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) hdcont.continuousOn
  let C := Max.max C₀ 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (z : E) (hz : z ∈ Metric.closedBall (0 : E) R) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
    exact (hC₀ z hz).trans (by dsimp [C]; linarith [le_max_left C₀ 0])
  have hlip {x z : E} (hx : x ∈ Metric.closedBall (0 : E) R)
    (hz : z ∈ Metric.closedBall (0 : E) R) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ :=
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdf.differentiable (by simp) z) hbound hx hz
  refine ⟨C, hC, ?_⟩
  intro x y hx hy
  have hxR : x ∈ Metric.closedBall (0 : E) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hyR : y ∈ Metric.closedBall (0 : E) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hseg : segment ℝ x y ⊆ Metric.closedBall (0 : E) R :=
    (convex_closedBall _ _).segment_subset hxR hyR
  have hdist : segment ℝ x y ⊆ Metric.closedBall x ‖y - x‖ := by
    apply (convex_closedBall x ‖y - x‖).segment_subset
    · exact Metric.mem_closedBall_self (norm_nonneg _)
    · simp only [Metric.mem_closedBall, dist_eq_norm, le_refl]
  have hh :=
    (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hf.differentiable (by simp) z)
      (fun z hz =>
        (hlip hxR (hseg hz)).trans
          (mul_le_mul_of_nonneg_left
            (show ‖z - x‖ ≤ ‖y - x‖ from by
              simpa only [Metric.mem_closedBall, dist_eq_norm] using hdist hz)
            hC.le))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [pow_two, mul_assoc] using hh

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathDerivative.
def
    Degree.SmoothODE.pathDerivative {K E F : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(E, F)) (hf : ContDiff ℝ ∞ f)
    (u : C(K, E)) : C(K, E →L[ℝ] F) :=
  ⟨fun t => fderiv ℝ f (u t), (hf.continuous_fderiv (by simp)).comp u.continuous⟩

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.hasFDerivAt_pathPostcomposition.
theorem Degree.SmoothODE.hasFDerivAt_pathPostcomposition {K E F : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(E, F)) (hf : ContDiff ℝ ∞ f) (u : C(K, E)) :
    HasFDerivAt (fun v : C(K, E) => f.comp v) (pathOperator (pathDerivative f hf u)) u := by
  obtain ⟨C, hC, hrem⟩ := exists_quadratic_remainder_bound hf (‖u‖ + 1)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := Min.min 1 (ε / C)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hC)
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) hδ] with h hh
  have hhnorm : ‖h‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hhnorm (min_le_left _ _)
  have hhε : C * ‖h‖ ≤ ε := by
    have hhdiv : ‖h‖ < ε / C := lt_of_lt_of_le hhnorm (min_le_right _ _)
    have hh' := (lt_div_iff₀ hC).mp hhdiv
    nlinarith
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro t
  change ‖f (u t + h t) - f (u t) - fderiv ℝ f (u t) (h t)‖ ≤ ε * ‖h‖
  have hxu : ‖u t‖ ≤ ‖u‖ + 1 := (u.norm_coe_le_norm t).trans (by linarith)
  have hyu : ‖u t + h t‖ ≤ ‖u‖ + 1 :=
    (norm_add_le _ _).trans (by linarith [u.norm_coe_le_norm t, h.norm_coe_le_norm t])
  have hr := hrem (u t) (u t + h t) hxu hyu
  simp only [add_sub_cancel_left] at hr
  calc
    _ ≤ C * ‖h t‖ ^ 2 := hr
    _ ≤ C * ‖h‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h.norm_coe_le_norm t)) hC.le)
    _ ≤ ε * ‖h‖ := by
      have hh' := mul_le_mul_of_nonneg_right hhε (norm_nonneg h)
      simpa only [pow_two, mul_assoc] using hh'

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.fderiv_pathPostcomposition.
theorem Degree.SmoothODE.fderiv_pathPostcomposition {K E F : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(E, F)) (hf : ContDiff ℝ ∞ f) (u : C(K, E)) :
    fderiv ℝ (fun v : C(K, E) => f.comp v) u = pathOperator (pathDerivative f hf u) :=
  (hasFDerivAt_pathPostcomposition f hf u).fderiv

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.contDiff_pathPostcomposition_nat.
set_option backward.isDefEq.respectTransparency false in
theorem Degree.SmoothODE.contDiff_pathPostcomposition_nat {K : Type v} [TopologicalSpace K]
    [CompactSpace K] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ (f : C(E, F)), ContDiff ℝ ∞ f → ContDiff ℝ n (fun w : C(K, E) => f.comp w) := by
  induction n with
  | zero =>
    intro F _ _ f _
    exact contDiff_zero.mpr f.continuous_postcomp
  | succ n ih =>
    intro F _ _ f hf
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun w => (hasFDerivAt_pathPostcomposition f hf w).differentiableAt, by simp, ?_⟩
    let df : C(E, E →L[ℝ] F) := ⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩
    have hdf : ContDiff ℝ ∞ df := hf.fderiv_right (by simp)
    have hi := ih df hdf
    have heq : fderiv ℝ (fun w : C(K, E) => f.comp w) = fun w => pathOperator (df.comp w) := by
      funext w
      rw [fderiv_pathPostcomposition f hf w]
      rfl
    rw [heq]
    exact (pathOperatorCLM (K := K) (E := E) (F := F)).contDiff.comp hi

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.contDiff_pathPostcomposition.
theorem Degree.SmoothODE.contDiff_pathPostcomposition {K : Type v} [TopologicalSpace K]
    [CompactSpace K] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(E, F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : C(K, E) => f.comp w) :=
  contDiff_infty.mpr (fun n => contDiff_pathPostcomposition_nat n f hf)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
