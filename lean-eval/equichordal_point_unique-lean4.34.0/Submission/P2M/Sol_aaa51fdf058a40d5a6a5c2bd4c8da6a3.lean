import Submission.P2M.Context_8e43f1733971458ba76849a3af533c5c
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_image_germ_of_accumulating_equalizer
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_complex_manifold
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_open
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_real_locus_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_vertical_and_central_symmetry
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic
                                                                                         
                                                                                                  
                                                                                      
                                                                                    
                                                                                          
                                                                          
                     

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ L : ℝ → T.regularAffineLocus,
      IsClosedEmbedding L ∧
      (∀ t : ℝ, T.parameter (L t).val = (t : ℂ)) ∧
      range L = {x : T.regularAffineLocus | x.val ∈ T.realLocus} ∧
      ∀ t : ℝ, t ≠ 0 → ∃! s : ℝ,
        s ≠ 0 ∧ T.regularAffinePhase (L t) = -T.regularAffinePhase (L s) ∧
        Filter.map T.regularAffinePhase (𝓝 (L t)) =
          Filter.map (fun x : T.regularAffineLocus => -T.regularAffinePhase x) (𝓝 (L s)) := by
  classical
  obtain ⟨_, hreal, _⟩ := rawBoundaryTrajectory_regularAffineLocus_open cfg D T
  obtain ⟨hclosed, e, S, hSe, _, hSr, hS0, hpar, _, hphase, _, hphaseinj⟩ :=
    rawBoundaryTrajectory_real_locus_homeomorph cfg D T
  obtain ⟨_, _, _, c, _, hman, _, hP, _, hPn, hPproj, _⟩ :=
    rawBoundaryTrajectory_regularAffineLocus_complex_manifold cfg D T
  letI : ChartedSpace ℂ T.regularAffineLocus := c
  letI : IsManifold 𝓘(ℂ, ℂ) ω T.regularAffineLocus := hman
  let L : ℝ → T.regularAffineLocus := fun t => ⟨(e t).val, hreal (e t).property⟩
  have hLe : IsClosedEmbedding L := by
    have hraw : IsClosedEmbedding (fun t : ℝ => (L t).val) :=
      hclosed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
    exact IsClosedEmbedding.of_comp .subtypeVal hraw
  have hLp : ∀ t : ℝ, T.parameter (L t).val = (t : ℂ) := hpar
  have hLi : Injective L := hLe.injective
  have hPL (t : ℝ) : T.regularAffinePhase (L t) = complexifyPoint (S t) := by
    apply (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective
    exact (hPproj (L t)).trans (hphase t)
  refine ⟨L, hLe, hLp, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (e t).property
    · intro hx
      obtain ⟨t, ht⟩ := e.surjective ⟨x.val, hx⟩
      refine ⟨t, Subtype.ext ?_⟩
      exact congrArg (fun u : T.realLocus => u.val) ht
  · intro t ht
    have hneg (p : frontier cfg.K) : -(p : Plane) ∈ frontier cfg.K := by
      have hh : -(p : Plane) ∈ (fun q : Plane => -q) '' frontier cfg.K :=
        ⟨p, p.property, rfl⟩
      simpa only [(normalized_frontier_vertical_and_central_symmetry cfg).2] using hh
    let R : frontier cfg.K → frontier cfg.K := fun p => ⟨-(p : Plane), hneg p⟩
    have hRc : Continuous R := (continuous_subtype_val.neg).subtype_mk _
    have haxis : -(axisPoint (1 / 2)) = axisPoint (-1 / 2) := by
      ext i
      fin_cases i <;> norm_num [axisPoint]
    have hSt : (S t : Plane) ≠ axisPoint (-1 / 2) := by
      intro h
      exact ht (hSe.injective (Subtype.ext (h.trans hS0.symm)))
    have hRS : R (S t) ∈ range S := by
      rw [hSr]
      intro h
      apply hSt
      have hh := congrArg Neg.neg h
      simpa only [R, neg_neg, haxis] using hh
    obtain ⟨s, hs⟩ := hRS
    have hs0 : s ≠ 0 := by
      intro h
      have hR0 : (R (S t) : Plane) = axisPoint (-1 / 2) := by
        rw [← hs, h, hS0]
      have hSt' : (S t : Plane) = axisPoint (1 / 2) := by
        have hh := congrArg Neg.neg hR0
        simpa only [R, neg_neg, ← haxis] using hh
      have hnot : (S t : Plane) ≠ axisPoint (1 / 2) := by
        have hh : S t ∈ range S := mem_range_self t
        rwa [hSr] at hh
      exact hnot hSt'
    let d : OpenPartialHomeomorph ℝ (frontier cfg.K) := hSe.toOpenPartialHomeomorph S
    have hdtarget : d.target = range S := by simp [d]
    let v : ℝ → ℝ := fun r => d.symm (R (S r))
    have hvts : v t = s := by
      change d.symm (R (S t)) = s
      rw [← hs]
      exact hSe.toOpenPartialHomeomorph_left_inv
    have hvc : ContinuousAt v t :=
      (d.continuousAt_symm (hdtarget.symm ▸ (show R (S t) ∈ range S from ⟨s, hs⟩))).comp
        (hRc.continuousAt.comp hSe.continuous.continuousAt)
    have hnear : ∀ᶠ r : ℝ in 𝓝 t, R (S r) ∈ range S :=
      (hRc.comp hSe.continuous).continuousAt
        (hSe.isOpen_range.mem_nhds ⟨s, hs⟩)
    have hmatch : ∀ᶠ r : ℝ in 𝓝 t,
        T.regularAffinePhase (L r) = -T.regularAffinePhase (L (v r)) := by
      filter_upwards [hnear] with r hr
      have hSv : S (v r) = R (S r) :=
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv S hSe hr
      rw [hPL r, hPL (v r), hSv]
      simp [R, complexifyPoint]
    have hnegP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω
        (fun x : T.regularAffineLocus => -T.regularAffinePhase x) := hP.neg
    have hnegPn : ∀ x : T.regularAffineLocus,
        ¬ ∀ᶠ y in 𝓝 x, -T.regularAffinePhase y = -T.regularAffinePhase x := by
      intro x h
      apply hPn x
      filter_upwards [h] with y hy
      exact neg_injective hy
    have hu : Tendsto L (𝓝[≠] t) (𝓝 (L t)) :=
      hLe.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hv : Tendsto (fun r => L (v r)) (𝓝[≠] t) (𝓝 (L s)) := by
      have hh : Tendsto (fun r : ℝ => L (v r)) (𝓝 t) (𝓝 (L (v t))) :=
        hLe.continuous.continuousAt.tendsto.comp hvc.tendsto
      rw [hvts] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    have hne : ∃ᶠ r : ℝ in 𝓝[≠] t, L r ≠ L t := by
      apply Filter.Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact fun h => hr (hLi h)
    obtain ⟨hcenter, hgerm⟩ := holomorphic_image_germ_of_accumulating_equalizer
      T.regularAffinePhase (fun x : T.regularAffineLocus => -T.regularAffinePhase x)
      (L t) (L s) (hP (L t)) (hnegP (L s)) (hPn (L t)) (hnegPn (L s))
      (𝓝[≠] t) L (fun r => L (v r)) hu hv
      (hmatch.filter_mono nhdsWithin_le_nhds) hne
    refine ⟨s, ⟨hs0, hcenter, hgerm⟩, ?_⟩
    intro s' hs'
    apply hLi
    apply Subtype.ext
    apply hphaseinj (e s').property (e s).property
    change T.phase (L s').val = T.phase (L s).val
    rw [← hPproj, ← hPproj]
    exact congrArg affineToCP2 (neg_injective (hs'.2.1.symm.trans hcenter))

