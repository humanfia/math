import Submission.P2M.Context_90ce7b2e42254952a6b9ebe58efead9c
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_scaling_phase_descent
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_scalar_family_finite_fan_cover
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_punctured_plane_finite_components
import Submission.Theorems.Thm_Geometry_Equichordal_finite_branch_power_ends_projective_obstruction
import Submission.Theorems.Thm_Geometry_Equichordal_projectiveCoordinateRatio_affine_reconstruction
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic
                                                                                           
                                                                                                    
                                                                                             
                                                                                        
                                                                                        
                                                     
                                               
                                                      
                                                               
                                       
                     

open Geometry.Equichordal Set Topology Filter Function TopologicalSpace Metric
open scoped Manifold ContDiff

private theorem puncturedUnitBallConnected :
    IsConnected {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ < 1} := by
  let e := Homeomorph.unitBall (E := ℂ)
  have hconn : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num) 0
  have hzero : (e 0 : ℂ) = 0 := by
    exact Homeomorph.coe_unitBall_apply_zero
  let f : {z : ℂ // z ≠ 0} → {z : ℂ // z ≠ 0} := fun z =>
    ⟨e z, by
      intro h
      have : e z.val = e 0 := Subtype.ext (h.trans hzero.symm)
      exact z.property (e.injective this)⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  have hr : range f = {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ < 1} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simpa only [mem_setOf_eq, mem_ball, dist_zero_right] using (e w.val).property
    · intro hz
      let w : ball (0 : ℂ) 1 := ⟨z, by simpa using hz⟩
      have hw : e.symm w ≠ 0 := by
        intro hh
        have hh' := congrArg (fun a => (e a : ℂ)) hh
        rw [e.apply_symm_apply, hzero] at hh'
        exact z.property hh'
      refine ⟨⟨e.symm w, hw⟩, ?_⟩
      apply Subtype.ext
      change (e (e.symm w) : ℂ) = z.val
      exact congrArg Subtype.val (e.apply_symm_apply w)
  letI : ConnectedSpace {z : ℂ // z ≠ 0} :=
    isConnected_iff_connectedSpace.mp (show IsConnected ({z : ℂ | z ≠ 0}) from hconn)
  rw [← hr]
  exact isConnected_range hf

private theorem phaseAnchorLift (g : ℂ → ℂ × ℂ) (hg : AnalyticAt ℂ g 0) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, ∃ hz : V z ≠ 0,
        affineToCP2 (g z) = projectivizeVector 2 (V z) hz := by
  let V : ℂ → Fin 3 → ℂ := fun z => ![(g z).1, (g z).2, 1]
  have hV (z : ℂ) : V z ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    simp [V] at h2
  refine ⟨V, ?_, hV 0, Eventually.of_forall (fun z => ⟨hV z, rfl⟩)⟩
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_fst.comp hg
  · exact analyticAt_snd.comp hg
  · exact analyticAt_const

theorem _root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (p r : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hp : Continuous p) (hr : Continuous r)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p))
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ p))
    (hs0 : ∀ x, T.parameter (p x) ≠ 0)
    (hsn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (p y) = T.parameter (p x))
    (hsproper : IsProperMap (fun x =>
      (⟨T.parameter (p x), hs0 x⟩ : {z : ℂ // z ≠ 0})))
    (S : M ≃ₜ M) (hshift : ∀ x, p (S x) = T.shift (p x))
    (J : CP2 → CP2) (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (p x) = J (T.phase (r x)))
    (A : ℂ) (hA : A ≠ 0)
    (hproduct : ∀ x, T.parameter (p x) * T.parameter (r x) = A) : False := by
  classical
  let s := T.parameter ∘ p
  let q : M → {z : ℂ // z ≠ 0} := fun x => ⟨s x, hs0 x⟩
  obtain ⟨hsrange, hsopen, hsfinite, _⟩ :=
    proper_holomorphic_punctured_plane_finite_components s
      (hsa.mdifferentiable (by simp)) hs0 hsn hsproper
  have hqopen : IsOpenMap q := hsopen.codRestrict (s := {z : ℂ | z ≠ 0}) _
  have hqfinite (z : {z : ℂ // z ≠ 0}) : (q ⁻¹' {z}).Finite := by
    apply (hsfinite z).subset
    intro x hx
    exact congrArg Subtype.val hx
  let e : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} :=
    { toFun := fun z => ⟨A / z.val, div_ne_zero hA z.property⟩
      invFun := fun z => ⟨A / z.val, div_ne_zero hA z.property⟩
      left_inv := fun z => Subtype.ext (by dsimp; field_simp)
      right_inv := fun z => Subtype.ext (by dsimp; field_simp)
      continuous_toFun := (continuous_const.div continuous_subtype_val (fun z => z.property)).subtype_mk _
      continuous_invFun := (continuous_const.div continuous_subtype_val (fun z => z.property)).subtype_mk _ }
  let u : M → {z : ℂ // z ≠ 0} := e ∘ q
  have huval (x : M) : (u x).val = A / s x := rfl
  have hru (x : M) : T.parameter (r x) = (u x).val := by
    rw [huval]
    apply (eq_div_iff (hs0 x)).mpr
    rw [mul_comm]
    exact hproduct x
  have hufinite (z : {z : ℂ // z ≠ 0}) : (u ⁻¹' {z}).Finite := by
    apply (hqfinite (e.symm z)).subset
    intro x hx
    exact e.injective (hx.trans (e.apply_symm_apply z).symm)
  let U : Opens {z : ℂ // z ≠ 0} :=
    ⟨{z | ‖(z : ℂ)‖ < 1}, isOpen_lt continuous_subtype_val.norm continuous_const⟩
  have hUne : (U : Set {z : ℂ // z ≠ 0}).Nonempty := by
    refine ⟨⟨(1 / 2 : ℂ), by norm_num⟩, ?_⟩
    norm_num [U]
  have hUb : Bornology.IsBounded (Subtype.val '' (U : Set {z : ℂ // z ≠ 0})) := by
    apply (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
    rintro _ ⟨z, hz, rfl⟩
    simpa [U] using hz
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  obtain ⟨_, _, _, G, hG, hcover⟩ := rawBoundaryTrajectory_proper_scalar_family_finite_fan_cover
    cfg D T r hr u (e.isProperMap.comp hsproper) (e.isOpenMap.comp hqopen)
      hufinite hru U puncturedUnitBallConnected.isPreconnected hUne hUb
  obtain ⟨f, hflifts, hf, hfend, hrel, _⟩ := rawBoundaryTrajectory_proper_scaling_phase_descent
    cfg D T p hp hphase hsa hs0 hsn hsproper S hshift
  have hfa (z : ℂ) : ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V z ∧ V z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, ∃ hw : V w ≠ 0, f w = projectivizeVector 2 (V w) hw := by
    simpa [chartAt_self_eq] using hflifts z
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖A * z‖ < 1 ∧ ‖A * z‖ < D.r := by
    have hc : ContinuousAt (fun z : ℂ => A * z) 0 := continuousAt_const.mul continuousAt_id
    have hh : ∀ᶠ z in 𝓝 (0 : ℂ), A * z ∈ ball (0 : ℂ) (min 1 D.r) :=
      hc.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one D.r_pos))
    simpa only [mem_ball, dist_zero_right, lt_min_iff] using hh.filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ∃ g : {g // g ∈ G}, f z⁻¹ = affineToCP2 (-g.val (A * z ^ 1)) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz0
    obtain ⟨x, hx⟩ : ∃ x, s x = z⁻¹ := by
      change z⁻¹ ∈ range s
      rw [hsrange]
      exact inv_ne_zero hz0
    have hux : (u x).val = A * z := by rw [huval, hx, div_inv_eq_mul]
    obtain ⟨g, hg, he⟩ := hcover x (by change ‖(u x).val‖ < 1; rw [hux]; exact hz.1)
      (by simpa only [hux] using hz.2)
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [← hx]
    change f (T.parameter (p x)) = _
    rw [hf, hmatch, he, hJ, hux, pow_one]
  have hΦa : AnalyticAt ℂ D.B.Φs 0 := D.B.Φs_analytic 0 (mem_ball_self D.B.ε_pos)
  have hΦcenter : D.B.Φs 0 = (-1 / 2, 0) := by
    simpa [complexifyPoint, axisPoint] using D.B.Φs_center
  have hxn : (D.B.Φs 0).1 ≠ (cfg.b : ℂ) := by
    rw [hΦcenter]
    intro hh
    have hh' := congrArg Complex.re hh
    norm_num at hh'
    linarith [cfg.b_pos]
  have hxe : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (D.B.Φs z).1 ≠ (cfg.b : ℂ) :=
    ((analyticAt_fst.comp hΦa).continuousAt.eventually_ne hxn).filter_mono nhdsWithin_le_nhds
  have hy : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (D.B.Φs z).2 ≠ 0 := by
    by_contra h
    have hh : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (D.B.Φs z).2 = 0 := by
      simpa only [not_ne_iff] using not_frequently.mp h
    have he : (fun z => (D.B.Φs z).2 / ((D.B.Φs z).1 - (cfg.b : ℂ))) =ᶠ[𝓝 0]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [eventually_nhdsWithin_iff.mp hh] with z hz
      by_cases hz0 : z = 0
      · simp [hz0, hΦcenter]
      · simp [hz hz0]
    have hd := Filter.EventuallyEq.deriv_eq he
    rw [D.B.Φs_normalized_jet, deriv_const] at hd
    exact one_ne_zero hd
  have hfend' : f =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => affineToCP2 (D.B.Φs z)) :=
    hfend.filter_mono nhdsWithin_le_nhds
  apply finite_branch_power_ends_projective_obstruction f (fun z _ => hfa z)
    (fun (_ : Unit) z => affineToCP2 (D.B.Φs z))
    (fun (g : {g // g ∈ G}) z => affineToCP2 (-g.val z))
    (fun _ => phaseAnchorLift D.B.Φs hΦa)
    (fun g => phaseAnchorLift (fun z => -g.val z)
      (((hG g.val g.property).1 0 (mem_ball_self D.r_pos)).neg))
    1 (by omega) A (D.B.μ : ℂ) D.B.μ cfg.b ⟨cfg.b_pos, cfg.b_lt_half⟩ D.B.μ_eq
    (by simp) (hfend'.mono fun z hz => ⟨(), by simpa using hz⟩) h₁
  · exact hfend'.mono fun z hz => ⟨_, hz.symm⟩
  · filter_upwards [hfend', hxe] with z hz hx
    rw [hz, (projectiveCoordinateRatio_affine_reconstruction.1 _).1]
    exact hx
  · apply hy.mp
    filter_upwards [hfend'] with z hz hyz
    rw [hz, (projectiveCoordinateRatio_affine_reconstruction.1 _).2.1]
    exact hyz
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hrel z hz

