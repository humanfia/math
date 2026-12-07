import Submission.P2M.Context_1f4364bc912c473da15af0a047214c0a
import Submission.Theorems.Thm_Geometry_Equichordal_koenigs_parametrization_global_extension
import Submission.Theorems.Thm_Geometry_Equichordal_real_parameter_map_nhds_eq_of_chart
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnalyticChart_regular
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_global_analytic_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_axisEndpointData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_centeredEndpointMap_square_and_complexification
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_of_contracting_functional_equation
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_analyticOnNhd
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_vertical_and_central_symmetry
import Submission.Definitions.Def_Geometry_Equichordal_CenteredBoundaryOrbits
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
                                                                                 
                                                                            
                                                                      
                                                                                     
                                                                
                                                                                        
                                                              
                                                                                    
                                                                   
                                                                                          
                                                                  
                                                               

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set Function

theorem _root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution (cfg : GeneralizedConfig)
    (D : CenteredBoundaryOrbitData cfg)
    (K : BoundaryKoenigsPair (frontier cfg.K) cfg.b) :
    ∃ Φ : ℝ → frontier cfg.K,
      IsOpenEmbedding Φ ∧ AnalyticOnNhd ℝ (fun t => (Φ t : Plane)) univ ∧
      range Φ = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} ∧
      (Φ 0 : Plane) = axisPoint (-1 / 2) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) K.ε →
        complexifyPoint (Φ t) = K.Φs (t : ℂ)) ∧
      (∀ t : ℝ, Φ (K.μ * t) = D.U (Φ t)) := by
  classical
  have hrealify : Continuous realifyPoint := by unfold realifyPoint; fun_prop
  have hreal_inv (p : Plane) : realifyPoint (complexifyPoint p) = p := by
    ext i
    fin_cases i <;> simp [realifyPoint, complexifyPoint]
  have hcomplex_inj : Injective complexifyPoint := by
    intro p q hpq
    simpa only [hreal_inv] using congrArg realifyPoint hpq
  have hball (t : ℝ) : t ∈ ball (0 : ℝ) K.ε ↔
      (t : ℂ) ∈ ball (0 : ℂ) K.ε := by
    simp [mem_ball, dist_zero_right, Complex.norm_real]
  have hlocal_mem (t : ℝ) (ht : t ∈ ball (0 : ℝ) K.ε) :
      realifyPoint (K.Φs (t : ℂ)) ∈ frontier cfg.K := by
    obtain ⟨p, hp, heq⟩ := K.Φs_real_boundary t ((hball t).mp ht)
    rwa [heq, hreal_inv]
  let φ : ℝ → frontier cfg.K := fun t =>
    if ht : t ∈ ball (0 : ℝ) K.ε then
      ⟨realifyPoint (K.Φs (t : ℂ)), hlocal_mem t ht⟩
    else ⟨axisPoint (-1 / 2), D.left_mem⟩
  have hφval (t : ℝ) (ht : t ∈ ball (0 : ℝ) K.ε) :
      (φ t : Plane) = realifyPoint (K.Φs (t : ℂ)) := by simp only [φ, dif_pos ht]
  have hφcomplex (t : ℝ) (ht : t ∈ ball (0 : ℝ) K.ε) :
      complexifyPoint (φ t) = K.Φs (t : ℂ) := by
    obtain ⟨p, hp, heq⟩ := K.Φs_real_boundary t ((hball t).mp ht)
    rw [hφval t ht, heq, hreal_inv]
  have hφcont : ContinuousOn φ (ball (0 : ℝ) K.ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    have hc : Continuous (fun t : ball (0 : ℝ) K.ε =>
        realifyPoint (K.Φs (t : ℂ))) :=
      hrealify.comp ((K.Φs_analytic.continuousOn.comp
        Complex.continuous_ofReal.continuousOn (fun t ht => (hball t).mp ht)).domRestrict)
    exact hc.congr fun t => (hφval t t.property).symm
  have hφinj : InjOn φ (ball (0 : ℝ) K.ε) := by
    intro s hs t ht hst
    have heq := congrArg (fun p : frontier cfg.K => complexifyPoint p) hst
    rw [hφcomplex s hs, hφcomplex t ht] at heq
    exact Complex.ofReal_injective (K.Φs_injective ((hball s).mp hs) ((hball t).mp ht) heq)
  have hmul (t : ℝ) (ht : t ∈ ball (0 : ℝ) K.ε) :
      K.μ * t ∈ ball (0 : ℝ) K.ε := by
    simp only [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos K.μ_mem.1]
    exact (mul_le_of_le_one_left (norm_nonneg t) K.μ_mem.2.le).trans_lt ht
  have hφscale (t : ℝ) (ht : t ∈ ball (0 : ℝ) K.ε) :
      φ (K.μ * t) = D.U (φ t) := by
    apply Subtype.ext
    apply hcomplex_inj
    rw [hφcomplex _ (hmul t ht), D.forward_formula,
      ← (centeredEndpointMap_square_and_complexification (axisPoint cfg.b)).2.2 _
        (endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right (φ t).property).1,
      hφcomplex t ht, K.stable_equation _ ((hball t).mp ht), Complex.ofReal_mul]
  obtain ⟨Φ, hΦcont, hΦinj, hΦlocal, hΦscale, hΦformula, hΦrange, _⟩ :=
    koenigs_parametrization_global_extension D.U φ K.ε K.ε_pos hφcont hφinj K.μ
      (ne_of_gt K.μ_mem.1) (by simpa [Real.norm_eq_abs, abs_of_pos K.μ_mem.1] using K.μ_mem.2)
      hφscale
  have hΦzero : (Φ 0 : Plane) = axisPoint (-1 / 2) := by
    rw [hΦlocal (mem_ball_self K.ε_pos), hφval _ (mem_ball_self K.ε_pos),
      Complex.ofReal_zero, K.Φs_center, hreal_inv]
  obtain ⟨E⟩ := axisEndpointData_exists cfg
  obtain ⟨_T, _hTf, _hfix, _hforward, _hbackward, hcharts⟩ :=
    normalized_boundary_global_analytic_dynamics cfg E
  have hΦmap (t : ℝ) : Filter.map Φ (𝓝 t) = 𝓝 (Φ t) := by
    obtain ⟨A, hA⟩ := hcharts (Φ t)
    obtain ⟨e, _hes, het, _⟩ := boundaryAnalyticChart_regular A
    apply real_parameter_map_nhds_eq_of_chart e Φ hΦcont hΦinj t
    rw [het, ← hA]
    exact A.center_mem_target
  have hopen : IsOpenEmbedding Φ :=
    .of_continuous_injective_isOpenMap hΦcont hΦinj
      (isOpenMap_iff_nhds_le.mpr fun t => (hΦmap t).ge)
  have hrange : range Φ = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩ hright
      have hfixed : D.U (Φ t) = Φ t := (D.fixed_iff _).mpr (Or.inr hright)
      have hparam : K.μ * t = t := hΦinj ((hΦscale t).trans hfixed)
      have htzero : t = 0 := by nlinarith [K.μ_mem.2]
      rw [htzero, hΦzero] at hright
      have heq := congrArg (fun q : Plane => q 0) hright
      norm_num [axisPoint] at heq
    · intro hp
      have hmem : range Φ ∈ 𝓝 (Φ 0) := hopen.isOpen_range.mem_nhds (mem_range_self 0)
      have htend : Tendsto (fun n : ℕ => (D.U^[n]) p) atTop (𝓝 (Φ 0)) := by
        rw [tendsto_subtype_rng]
        simpa only [hΦzero] using D.forward_limit p hp
      obtain ⟨n, t, ht⟩ := (htend.eventually hmem).exists
      have hiterate (s : ℝ) (n : ℕ) : Φ (K.μ ^ n * s) = (D.U^[n]) (Φ s) := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', mul_assoc, hΦscale, ih, iterate_succ_apply']
      refine ⟨(K.μ ^ n)⁻¹ * t, ?_⟩
      apply D.U.injective.iterate n
      rw [← hiterate]
      simpa [pow_ne_zero _ (ne_of_gt K.μ_mem.1)] using ht
  have hlocal_complex (t : ℝ) (ht : (t : ℂ) ∈ ball (0 : ℂ) K.ε) :
      complexifyPoint (Φ t) = K.Φs (t : ℂ) := by
    rw [hΦlocal ((hball t).mpr ht)]
    exact hφcomplex t ((hball t).mpr ht)
  have hΦanalytic0 : AnalyticAt ℝ (fun t => (Φ t : Plane)) 0 := by
    have hΓc : AnalyticAt ℝ K.Φs (0 : ℂ) :=
      (K.Φs_analytic 0 (mem_ball_self K.ε_pos)).restrictScalars
    have hΓ : AnalyticAt ℝ (fun t : ℝ => K.Φs (t : ℂ)) 0 :=
      hΓc.comp_of_eq (Complex.ofRealCLM.analyticAt 0) rfl
    have hrealanalytic : AnalyticAt ℝ realifyPoint (K.Φs 0) := by
      unfold realifyPoint
      have hv : AnalyticAt ℝ (fun z : AffinePoint => ![z.1.re, z.2.re]) (K.Φs 0) := by
        apply analyticAt_pi_iff.mpr
        intro i
        fin_cases i
        · change AnalyticAt ℝ (fun z : AffinePoint => z.1.re) (K.Φs 0)
          exact (Complex.reCLM.analyticAt _).comp analyticAt_fst
        · change AnalyticAt ℝ (fun z : AffinePoint => z.2.re) (K.Φs 0)
          exact (Complex.reCLM.analyticAt _).comp analyticAt_snd
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.analyticAt _).comp hv
    have hc : AnalyticAt ℝ (fun t : ℝ => realifyPoint (K.Φs (t : ℂ))) 0 :=
      hrealanalytic.comp_of_eq hΓ rfl
    apply hc.congr
    filter_upwards [ball_mem_nhds (0 : ℝ) K.ε_pos] with t ht
    rw [← hlocal_complex t ((hball t).mp ht), hreal_inv]
  let F : Plane → Plane := fun p => endpointFlip (axisPoint cfg.b) (-p)
  have hF (t : ℝ) : AnalyticAt ℝ F (Φ t) := by
    have hneg : -(Φ t : Plane) ∈ frontier cfg.K := by
      exact (image_subset_iff.mp
        (normalized_frontier_vertical_and_central_symmetry cfg).2.subset) (Φ t).property
    exact ((endpointFlip_analyticOnNhd (axisPoint cfg.b)) _
      (endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hneg).1).comp
      analyticAt_id.neg
  have hback (t : ℝ) : (Φ t : Plane) = F (Φ (K.μ * t)) := by
    rw [hΦscale]
    change (Φ t : Plane) = endpointFlip (axisPoint cfg.b) (-(D.U (Φ t) : Plane))
    rw [← D.inverse_formula, D.U.symm_apply_apply]
  have hΦanalytic : AnalyticOnNhd ℝ (fun t => (Φ t : Plane)) univ :=
    analytic_of_contracting_functional_equation _ F K.μ
      (by simpa [Real.norm_eq_abs, abs_of_pos K.μ_mem.1] using K.μ_mem.2)
      hΦanalytic0 hF hback
  exact ⟨Φ, hopen, hΦanalytic, hrange, hΦzero, hlocal_complex, hΦscale⟩

