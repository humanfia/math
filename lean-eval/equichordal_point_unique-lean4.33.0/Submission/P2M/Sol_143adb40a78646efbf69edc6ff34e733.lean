import Submission.P2M.Context_f0b0e2c606ac414e9bf28ed280624cde
import Submission.Definitions.Def_Geometry_Equichordal_RealBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_boundary_iff_centeredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_real_boundary_lift
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_phase_itinerary
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_uniform_attraction
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_real_complex_coordinates_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
                                                                    
                                                                                              
                                                                                 
                                                                              
                                                                                 
                                                                          
                                                                          
                                                                   
                              
                             

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set Topology Filter Metric

theorem _root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    IsClosed T.realLocus ∧
      ∃ e : ℝ ≃ₜ T.realLocus, ∃ S : ℝ → frontier cfg.K,
        IsOpenEmbedding S ∧
        AnalyticOnNhd ℝ (fun t => (S t : Plane)) univ ∧
        range S = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} ∧
        (S 0 : Plane) = axisPoint (-1 / 2) ∧
        (∀ t : ℝ, T.parameter (e t).val = (t : ℂ)) ∧
        (∀ x : T.realLocus, e.symm x = (T.parameter x.val).re) ∧
        (∀ t : ℝ, T.phase (e t).val = affineToCP2 (complexifyPoint (S t))) ∧
        (∀ t : ℝ, T.shift (e t).val = (e (D.B.μ * t)).val) ∧
        InjOn T.phase T.realLocus := by
  classical
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  obtain ⟨S, L, hS, hSa, hSr, hS0, hSstep, hL, hLp, hLph, hLs, -, -, -⟩ :=
    rawBoundaryTrajectory_real_boundary_lift cfg D T
  have hcomplex : Function.Injective (fun p : Plane => affineToCP2 (complexifyPoint p)) :=
    (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective.comp
      real_complex_coordinates_analytic.2.1
  have hitinj := (rawBoundaryTrajectory_phase_itinerary cfg D T).2
  have hLiterate (t : ℝ) (k : ℕ) : T.shift^[k] (L t) = L (D.B.μ^k * t) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hLs, pow_succ', mul_assoc]
  have hLreal (t : ℝ) : L t ∈ T.realLocus := by
    intro k
    refine ⟨S (D.B.μ^k*t), (S _).property, ?_⟩
    rw [hLiterate, hLph]
  have hright : centeredEndpointMap (axisPoint cfg.b) (axisPoint (1/2)) =
      axisPoint (1/2) := by
    rw [centeredEndpointMap, (endpointFlip_axis_formulas (1/2) cfg.b).2.2 cfg.b_lt_half]
    ext i
    fin_cases i <;> norm_num [axisPoint]
  have hcover : T.realLocus ⊆ range L := by
    intro x hx
    choose p hp hphase using hx
    have hstep (k : ℕ) : p (k+1) = centeredEndpointMap (axisPoint cfg.b) (p k) := by
      apply (cartesian_projective_boundary_iff_centeredEndpointMap cfg (p k) (p (k+1))
        (hp k) (hp (k+1))).mp
      rw [← hphase k, ← hphase (k+1), Function.iterate_succ_apply']
      exact T.phase_relation (T.shift^[k] x)
    have hne : p 0 ≠ axisPoint (1/2) := by
      intro heq
      have hconst (k : ℕ) : p k = axisPoint (1/2) := by
        induction k with
        | zero => exact heq
        | succ k ih => rw [hstep, ih, hright]
      have hfixed : T.shift x = x := by
        apply hitinj
        funext k
        dsimp only
        rw [← Function.iterate_succ_apply, hphase, hphase, hconst, hconst]
      let a : X := ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
        ⟨0, by simpa using D.r_pos⟩⟩⟧
      have hxa : x = a := (rawBoundaryTrajectory_uniform_attraction cfg D T).2.2.2
        1 (by omega) x |>.mp (by simpa using hfixed)
      have haph : T.phase a = affineToCP2 (complexifyPoint (axisPoint (-1/2))) := by
        change T.phase ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
          ⟨0, by simpa using D.r_pos⟩⟩⟧ = _
        erw [T.phase_formula]
        change affineToCP2 (D.B.Φs 0) = _
        rw [D.B.Φs_center]
      have hh : axisPoint (1/2) = axisPoint (-1/2) := by
        apply hcomplex
        dsimp only
        rw [← hconst 0, ← hphase 0]
        simpa [hxa] using haph
      have := congrArg (fun v : Plane => v 0) hh
      norm_num [axisPoint] at this
    have hpRange : (⟨p 0, hp 0⟩ : frontier cfg.K) ∈ range S := by
      rw [hSr]
      exact hne
    obtain ⟨t, ht⟩ := hpRange
    have hpt (k : ℕ) : p k = (S (D.B.μ^k*t) : Plane) := by
      induction k with
      | zero => simpa using (congrArg Subtype.val ht).symm
      | succ k ih => rw [hstep, ih, pow_succ', mul_assoc, hSstep]
    refine ⟨t, ?_⟩
    apply hitinj
    funext k
    dsimp only
    rw [hLiterate, hLph, hphase, hpt]
  have hR : range L = T.realLocus :=
    Subset.antisymm (range_subset_iff.mpr hLreal) hcover
  let e : ℝ ≃ₜ T.realLocus := hL.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hR)
  have he (t : ℝ) : (e t).val = L t := by
    change (hL.isEmbedding.toHomeomorph t).val = L t
    exact hL.isEmbedding.toHomeomorph_apply_coe t
  refine ⟨hR ▸ hL.isClosed_range, e, S, hS, hSa, hSr, hS0, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [he, hLp]
  · intro x
    obtain ⟨t, rfl⟩ := e.surjective x
    simp [he, hLp]
  · intro t
    rw [he, hLph]
  · intro t
    rw [he, he, hLs]
  · intro x hx y hy hxy
    obtain ⟨s, rfl⟩ := hcover hx
    obtain ⟨t, rfl⟩ := hcover hy
    rw [hLph, hLph] at hxy
    have hst : s = t := hS.injective (Subtype.ext (hcomplex hxy))
    rw [hst]

