import Submission.P2M.Context_3f0c37dc990c485f9ccd5411f0762bb2
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_real_scaling_curve_lift
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_koenigs_global_stable_parametrization
import Submission.Theorems.Thm_Geometry_Equichordal_centeredBoundaryOrbitData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpoint_flip_signed_parameters
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_real_complex_coordinates_analytic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
                                                                                      
                                                                                       
                                                                         
                                                              
                                                                        
                                                                 
                                                                          
                                                                          
                                            
                                            

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set Topology Filter

theorem _root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ S : ℝ → frontier cfg.K,
      ∃ L : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
        IsOpenEmbedding S ∧ AnalyticOnNhd ℝ (fun t => (S t : Plane)) univ ∧
        range S = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} ∧
        (S 0 : Plane) = axisPoint (-1 / 2) ∧
        (∀ t, (S (D.B.μ * t) : Plane) = centeredEndpointMap (axisPoint cfg.b) (S t)) ∧
        IsClosedEmbedding L ∧
        (∀ t, T.parameter (L t) = (t : ℂ)) ∧
        (∀ t, T.phase (L t) = affineToCP2 (complexifyPoint (S t))) ∧
        (∀ t, T.shift (L t) = L (D.B.μ * t)) ∧
        (∀ t : ℝ, ∀ ht : ‖(t : ℂ)‖ < D.r,
          L t = ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
            ⟨(t : ℂ), by simpa using ht⟩⟩⟧) ∧
        (∀ G : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          (∀ t, T.phase (G t) = affineToCP2 (complexifyPoint (S t))) →
          (∀ t, T.shift (G t) = G (D.B.μ * t)) → G = L) ∧
        ∀ t : ℝ, t ≠ 0 →
          Tendsto (fun n : ℕ => L ((D.B.μ⁻¹)^n * t)) atTop
            (cocompact (DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
          Tendsto (fun n : ℕ => T.phase (L ((D.B.μ⁻¹)^n * t))) atTop
            (𝓝 (affineToCP2 (complexifyPoint (axisPoint (1 / 2))))) := by
  obtain ⟨O⟩ := centeredBoundaryOrbitData_exists cfg
  obtain ⟨S, hS, hSa, hSr, hSzero, hSloc, hSdyn⟩ :=
    boundary_koenigs_global_stable_parametrization cfg O D.B
  have hstep (t : ℝ) : (S (D.B.μ * t) : Plane) =
      centeredEndpointMap (axisPoint cfg.b) (S t) := by
    rw [hSdyn, O.forward_formula]
  let H : ℝ → CP2 := fun t => affineToCP2 (complexifyPoint (S t))
  have hc : Continuous complexifyPoint :=
    continuousOn_univ.mp real_complex_coordinates_analytic.2.2.1.continuousOn
  have hH : Continuous H := (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
    (hc.comp (continuous_subtype_val.comp hS.continuous))
  have hrel (t : ℝ) : CartesianProjectiveRelation (cfg.b : ℂ) (H t) (H (D.B.μ * t)) := by
    apply (cartesian_projective_affine_chart (cfg.b : ℂ)).2.2 _ _ |>.mpr
    have hd := (endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right
      (S t).property).1
    obtain ⟨w, hw, _⟩ := endpoint_flip_signed_parameters (axisPoint cfg.b) (S t)
      (by simp [axisPoint]) hd
    have hp : affineRelationParam (cfg.b : ℂ) w =
        (complexifyPoint (S t), complexifyPoint (S (D.B.μ * t))) := by
      simpa [axisPoint, hstep, centeredEndpointMap] using hw.2
    have hmem := ((affine_parameter_inverse (cfg.b : ℂ)).1
      (w.1, (w.2 : ℂ)) w.2.ne_zero).1
    change CartesianAffineRelation (cfg.b : ℂ)
      (affineRelationParam (cfg.b : ℂ) w).1 (affineRelationParam (cfg.b : ℂ) w).2 at hmem
    rw [hp] at hmem
    exact hmem
  have hlocal (t : ℝ) (ht : ‖(t : ℂ)‖ < D.r) :
      H t = affineToCP2 (D.B.Φs (t : ℂ)) := by
    apply congrArg affineToCP2
    exact hSloc t (by simpa using ht.trans D.r_lt_pair)
  obtain ⟨L, hL, hLp, hLph, hLs, hLloc, hLuniq⟩ :=
    rawBoundaryTrajectory_real_scaling_curve_lift cfg D T H hH hrel hlocal
  refine ⟨S, L, hS, hSa, hSr, hSzero, hstep, hL, hLp, hLph, hLs, hLloc, hLuniq, ?_⟩
  intro t ht
  have hinv (u : ℝ) : S (D.B.μ⁻¹ * u) = O.U.symm (S u) := by
    apply O.U.injective
    rw [O.U.apply_symm_apply, ← hSdyn, mul_inv_cancel_left₀ D.B.μ_mem.1.ne']
  have hback (n : ℕ) : S ((D.B.μ⁻¹)^n * t) = (O.U.symm^[n]) (S t) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hinv, ih, Function.iterate_succ_apply']
  have hpow : Tendsto (fun n : ℕ => (D.B.μ⁻¹)^n * |t|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt
      ((one_lt_inv₀ D.B.μ_mem.1).mpr D.B.μ_mem.2)).atTop_mul_const (abs_pos.mpr ht)
  have hreal : Tendsto (fun n : ℕ => (D.B.μ⁻¹)^n * t) atTop (cocompact ℝ) := by
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos D.B.μ_mem.1] using hpow
  refine ⟨hL.tendsto_cocompact.comp hreal, ?_⟩
  have hne : (S t : Plane) ≠ axisPoint (-1 / 2) := by
    intro heq
    exact ht (hS.injective (Subtype.ext (heq.trans hSzero.symm)))
  have hp := ((cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp hc).continuousAt
    |>.tendsto.comp (O.backward_limit (S t) hne)
  simpa only [hLph, H, hback, Function.comp_def] using hp

