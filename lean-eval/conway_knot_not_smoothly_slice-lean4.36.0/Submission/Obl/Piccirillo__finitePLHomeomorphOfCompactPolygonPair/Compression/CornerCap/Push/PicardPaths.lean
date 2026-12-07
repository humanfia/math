-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/PicardPaths.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.PathComposition

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Function Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.PathTime.
abbrev Degree.SmoothODE.PathTime :=
  Set.Icc (-2 : ℝ) 2

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathClamp.
def Degree.SmoothODE.pathClamp : ℝ → PathTime :=
  Set.projIcc (-2) 2 (by norm_num)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.continuous_pathClamp.
theorem Degree.SmoothODE.continuous_pathClamp : Continuous pathClamp :=
  continuous_projIcc

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathExtend.
def
    Degree.SmoothODE.pathExtend {E : Type*} [NormedAddCommGroup E] (u : C(PathTime, E)) : ℝ → E :=
  u ∘ pathClamp

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.continuous_pathExtend.
theorem Degree.SmoothODE.continuous_pathExtend {E : Type*} [NormedAddCommGroup E]
    (u : C(PathTime, E)) : Continuous (pathExtend u) :=
  u.continuous.comp continuous_pathClamp

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathPrimitive.
def Degree.SmoothODE.pathPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : C(PathTime, E)) : C(PathTime, E) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), pathExtend u s,
    (intervalIntegral.differentiable_integral_of_continuous
          (continuous_pathExtend u)).continuous.comp
      continuous_subtype_val⟩

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.norm_pathPrimitive_le.
theorem Degree.SmoothODE.norm_pathPrimitive_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (u : C(PathTime, E)) : ‖pathPrimitive u‖ ≤ 2 * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg u))).mpr
  intro t
  have hh :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ)) (f :=
      pathExtend u) (fun s _ => u.norm_coe_le_norm (pathClamp s))
  have ht : |(t : ℝ)| ≤ 2 := abs_le.mpr t.property
  simp only [sub_zero] at hh
  change ‖∫ s in (0 : ℝ)..(t : ℝ), pathExtend u s‖ ≤ 2 * ‖u‖
  simpa only [sub_zero, mul_comm] using hh.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg u))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.pathPrimitiveCLM.
def Degree.SmoothODE.pathPrimitiveCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : C(PathTime, E) →L[ℝ] C(PathTime, E) :=
  LinearMap.mkContinuous
    { toFun := pathPrimitive
      map_add' := by
        intro u v
        ext t
        change
          (∫ s in (0 : ℝ)..(t : ℝ), pathExtend u s + pathExtend v s) =
            (∫ s in (0 : ℝ)..(t : ℝ), pathExtend u s) + (∫ s in (0 : ℝ)..(t : ℝ), pathExtend v s)
        exact
          intervalIntegral.integral_add ((continuous_pathExtend u).intervalIntegrable _ _)
            ((continuous_pathExtend v).intervalIntegrable _ _)
      map_smul' := by
        intro r u
        ext t
        change
          (∫ s in (0 : ℝ)..(t : ℝ), r • pathExtend u s) =
            r • (∫ s in (0 : ℝ)..(t : ℝ), pathExtend u s)
        exact intervalIntegral.integral_smul r (pathExtend u) }
    2 (fun u => norm_pathPrimitive_le u)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.hasDerivAt_pathPrimitive.
theorem Degree.SmoothODE.hasDerivAt_pathPrimitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (u : C(PathTime, E)) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, pathExtend u s) (pathExtend u t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_pathExtend u).intervalIntegrable _ _)
    (continuous_pathExtend u).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathExtend u).continuousAt

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picardPathMap.
def Degree.SmoothODE.picardPathMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : C(E, E)) (q : (E × ℝ) × C(PathTime, E)) : C(PathTime, E) :=
  ContinuousMap.const PathTime q.1.1 + q.1.2 • pathPrimitiveCLM (v.comp q.2)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.contDiff_picardPathMap.
theorem Degree.SmoothODE.contDiff_picardPathMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (picardPathMap v) := by
  exact
    ((ContinuousLinearMap.const ℝ PathTime : E →L[ℝ] C(PathTime, E)).contDiff.comp
          contDiff_fst.fst).add
      (contDiff_fst.snd.smul
        ((pathPrimitiveCLM (E := E)).contDiff.comp
          ((contDiff_pathPostcomposition v hv).comp contDiff_snd)))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picardPathMap_zero.
theorem Degree.SmoothODE.picardPathMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : C(E, E)) (x : E) (u : C(PathTime, E)) :
    picardPathMap v ((x, 0), u) = ContinuousMap.const PathTime x := by
  simp only [picardPathMap, zero_smul, add_zero]

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picardPathMap_partial_zero.
theorem Degree.SmoothODE.picardPathMap_partial_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) (hv : ContDiff ℝ ∞ v) (x : E)
    (u : C(PathTime, E)) :
    (fderiv ℝ (picardPathMap v) ((x, 0), u)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(PathTime, E)) =
      0 := by
  have hQ := contDiff_picardPathMap v hv
  have hd :=
    (hQ.differentiable (by simp) ((x, 0), u)).hasFDerivAt.comp u
      ((hasFDerivAt_const (x, (0 : ℝ)) u).prodMk (hasFDerivAt_id u))
  change
    HasFDerivAt (fun w => picardPathMap v ((x, 0), w))
      ((fderiv ℝ (picardPathMap v) ((x, 0), u)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(PathTime, E)))
      u at hd
  have he : (fun w => picardPathMap v ((x, 0), w)) = fun _ => ContinuousMap.const PathTime x :=
    funext (picardPathMap_zero v x)
  rw [he] at hd
  exact hd.unique (hasFDerivAt_const (ContinuousMap.const PathTime x) u)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.exists_smooth_picard_paths.
set_option backward.isDefEq.respectTransparency false in
theorem Degree.SmoothODE.exists_smooth_picard_paths {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) (hv : ContDiff ℝ ∞ v) (x : E) :
    ∃ (U : Set (E × ℝ)) (u : E × ℝ → C(PathTime, E)),
      IsOpen U ∧
        (x, 0) ∈ U ∧
          u (x, 0) = ContinuousMap.const PathTime x ∧
            ContDiffOn ℝ ∞ u U ∧
              ∀ q ∈ U,
                ∀ t : PathTime,
                  u q t = q.1 + q.2 • (∫ s in (0 : ℝ)..(t : ℝ), v (u q (pathClamp s))) := by
  have hsmall :
    ‖(fderiv ℝ (picardPathMap v) ((x, 0), ContinuousMap.const PathTime x)).comp
          (ContinuousLinearMap.inr ℝ (E × ℝ) C(PathTime, E))‖ <
      1 := by
    rw [picardPathMap_partial_zero v hv x]
    have hnorm : ‖(0 : C(PathTime,E) →L[ℝ] C(PathTime,E))‖ = 0 := ContinuousLinearMap.opNorm_zero
    exact hnorm.trans_lt zero_lt_one
  obtain ⟨U, u, hU, hx, hu, hcont, hfix⟩ :=
    exists_smooth_fixedPoint_neighborhood (contDiff_picardPathMap v hv)
      (picardPathMap_zero v x (ContinuousMap.const PathTime x)) hsmall
  refine ⟨U, u, hU, hx, hu, hcont, ?_⟩
  intro q hq t
  have hh := congrArg (fun w : C(PathTime, E) => w t) (hfix q hq)
  exact hh.symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
