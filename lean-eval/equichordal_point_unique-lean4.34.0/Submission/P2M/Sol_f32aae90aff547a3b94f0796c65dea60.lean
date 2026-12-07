import Submission.P2M.Context_7741bd4a4b914d128ded028c579c0fea
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_left_boundary_eq_local_basin
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_boundary_reversal
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection
                                                                                
                                                                      
                                                              

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private theorem reflectVertical_axisPoint (a : ℝ) :
    reflectVertical (axisPoint a) = axisPoint (-a) := by
  ext i
  fin_cases i <;>
    simp [reflectVertical, verticalReflection, axisPoint,
      LinearIsometryEquiv.piLpCongrRight_apply]

theorem _root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (hcenter : E.center = 0)
    (T : frontier cfg.K ≃ₜ frontier cfg.K)
    (hT : ∀ q : frontier cfg.K, (T q).1 = tdynFormula cfg.b q.1)
    (hbackward : ∀ q : frontier cfg.K, q.1 ≠ E.left →
      Tendsto (fun n : ℕ => ((T.symm^[n]) q).1) atTop (𝓝 E.right)) :
    ∀ᶠ q in 𝓝[frontier cfg.K] E.right, reflectVertical q ∈ frontier cfg.K := by
  have hreflect : reflectVertical E.right = E.left := by
    rw [E.right_eq, E.left_eq, hcenter, reflectVertical_axisPoint]
    congr 1
    ring
  have hne : E.right ≠ E.left := by
    intro heq
    have hx := congrArg (fun p : Plane => p 0) heq
    simp [E.left_eq, E.right_eq, hcenter, axisPoint] at hx
    norm_num at hx
  have hc : Continuous reflectVertical := verticalReflection.continuous
  have hct : Tendsto reflectVertical (𝓝[frontier cfg.K] E.right) (𝓝 E.left) := by
    have h := (hc.continuousAt (x := E.right)).tendsto.mono_left
      (show 𝓝[frontier cfg.K] E.right ≤ 𝓝 E.right from nhdsWithin_le_nhds)
    simpa only [hreflect] using h
  have hcomplex : Continuous complexifyPoint := by
    unfold complexifyPoint
    fun_prop
  filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin hne,
    hct.eventually (normalized_left_boundary_eq_local_basin cfg E)] with q hq hneq hbasin
  apply hbasin.mpr
  let qC : frontier cfg.K := ⟨q, hq⟩
  have horbit : ∀ n : ℕ,
      ((complexTdyn cfg.b)^[n]) (complexifyPoint (reflectVertical q)) =
        complexifyPoint (reflectVertical (((T.symm^[n]) qC).1)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact complexTdyn_boundary_reversal cfg T hT ((T.symm^[n]) qC)
  have hlimit := ((hcomplex.comp hc).continuousAt (x := E.right)).tendsto.comp
    (hbackward qC hneq)
  have hlimit' : Tendsto
      (fun n : ℕ => complexifyPoint (reflectVertical (((T.symm^[n]) qC).1)))
      atTop (𝓝 (complexifyPoint E.left)) := by
    simpa only [Function.comp_def, hreflect] using hlimit
  exact hlimit'.congr' (Eventually.of_forall fun n => (horbit n).symm)

