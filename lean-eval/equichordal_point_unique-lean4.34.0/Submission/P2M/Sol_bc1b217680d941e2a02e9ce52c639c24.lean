import Submission.P2M.Context_93faa0d4f5c546518079b95738fecb9e
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_scaling_principal_end
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_proper_scalar_fiber_equality_of_open_seed
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_punctured_plane_finite_components
import Submission.Theorems.Thm_Geometry_Equichordal_projective_lifts_descend_of_open_holomorphic_surjection
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_analyticAt_iff_homogeneous_lift
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic
                                                                                           
                                                                                              
                                                                                             
                                                                                                
                                                                                      
                                                                                          
                                                                            
                                       
                     

open Geometry.Equichordal Set Topology Filter Function TopologicalSpace Metric
open scoped Manifold ContDiff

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

theorem _root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p))
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ p))
    (hs0 : ∀ x, T.parameter (p x) ≠ 0)
    (hsn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (p y) = T.parameter (p x))
    (hsproper : IsProperMap (fun x =>
      (⟨T.parameter (p x), hs0 x⟩ : {z : ℂ // z ≠ 0})))
    (S : M ≃ₜ M) (hshift : ∀ x, p (S x) = T.shift (p x)) :
    ∃ f : ℂ → CP2, HasLocalHolomorphicProjectiveLifts 2 f ∧
      (∀ x, f (T.parameter (p x)) = T.phase (p x)) ∧
      (f =ᶠ[𝓝 0] fun z => affineToCP2 (D.B.Φs z)) ∧
      (∀ z ≠ 0, CartesianProjectiveRelation (cfg.b : ℂ)
        (f z) (f ((D.B.μ : ℂ) * z))) ∧
      ∀ g : ℂ → CP2, ContinuousAt g 0 →
        (∀ x, g (T.parameter (p x)) = T.phase (p x)) → g = f := by
  classical
  let s := T.parameter ∘ p
  let Ω : Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne_fun continuous_id continuous_const⟩
  let q : M → Ω := fun x => ⟨s x, hs0 x⟩
  obtain ⟨hsrange, hsopen, hsfinite, _⟩ :=
    proper_holomorphic_punctured_plane_finite_components s
      (hsa.mdifferentiable (by simp)) hs0 hsn hsproper
  have hqopen : IsOpenMap q := hsopen.codRestrict _
  have hqsurj : Surjective q := by
    intro z
    have hz : z.val ∈ range s := by rw [hsrange]; exact z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  have hqfinite (z : Ω) : (q ⁻¹' {z}).Finite := by
    apply (hsfinite z).subset
    intro x hx
    exact congrArg Subtype.val hx
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  obtain ⟨ε, he0, her, hend⟩ := rawBoundaryTrajectory_proper_scaling_principal_end
    cfg D T p hp q hsproper hqopen hqfinite (fun _ => rfl) S hshift
  obtain ⟨c, ha, hchar⟩ := complexProjective_holomorphic_iff_local_lifts 2
  letI := c
  letI := ha
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  have hFa := (hchar (T.phase ∘ p)).mpr hphase
  have hV : ∃ z ∈ ball (0 : ℂ) ε, z ≠ 0 := by
    refine ⟨(ε / 2 : ℝ), ?_, ?_⟩
    · simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos he0)]
      linarith
    · exact Complex.ofReal_ne_zero.mpr (half_pos he0).ne'
  have hfiber := holomorphic_proper_scalar_fiber_equality_of_open_seed
    s hsa hs0 hsproper hsfinite (T.phase ∘ p) hFa (ball (0 : ℂ) ε) isOpen_ball hV
      (fun x y hx hxy => by
        have hx' : ‖s x‖ < ε := by simpa using hx
        have hy' : ‖s y‖ < ε := by simpa only [← hxy] using hx'
        exact (hend x hx').2.trans ((congrArg (fun z => affineToCP2 (D.B.Φs z)) hxy).trans
          (hend y hy').2.symm))
  choose lift hlift using (fun z => hqsurj z)
  let fΩ : Ω → CP2 := fun z => T.phase (p (lift z))
  have hfΩ (x : M) : fΩ (q x) = T.phase (p x) :=
    hfiber _ _ (congrArg Subtype.val (hlift (q x)))
  have hqa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(hsa.continuous.subtype_mk _).continuousAt, ?_⟩
    exact (contMDiffAt_iff.mp (hsa x)).2
  have hfΩa : HasLocalHolomorphicProjectiveLifts 2 fΩ :=
    projective_lifts_descend_of_open_holomorphic_surjection q hqa
      ⟨hqsurj, hqa.continuous, hqopen⟩ 2 (T.phase ∘ p) fΩ hphase (funext hfΩ)
  let f : ℂ → CP2 := fun z => if hz : z ≠ 0 then fΩ ⟨z, hz⟩ else affineToCP2 (D.B.Φs 0)
  have hfq (x : M) : f (s x) = T.phase (p x) := by
    dsimp only [f]
    split_ifs with hx
    · exact hfΩ x
    · exact (hx (hs0 x)).elim
  have hfend : f =ᶠ[𝓝 0] fun z => affineToCP2 (D.B.Φs z) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) he0] with z hz
    by_cases hz0 : z = 0
    · simp [f, hz0]
    · have hzrange : z ∈ range s := by rw [hsrange]; exact hz0
      obtain ⟨x, rfl⟩ := hzrange
      exact (hfq x).trans (hend x (by simpa using hz)).2
  have hflocal (z : ℂ) : ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V z ∧ V z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, ∃ hw : V w ≠ 0, f w = projectivizeVector 2 (V w) hw := by
    by_cases hz : z = 0
    · subst z
      obtain ⟨V, hV, hV0, hVe⟩ := phaseAnchorLift D.B.Φs
        (D.B.Φs_analytic 0 (mem_ball_self D.B.ε_pos))
      refine ⟨V, hV, hV0, ?_⟩
      filter_upwards [hfend, hVe] with z he ⟨hz, hv⟩
      exact ⟨hz, he.trans hv⟩
    · let zΩ : Ω := ⟨z, hz⟩
      let e := extChartAt 𝓘(ℂ, ℂ) zΩ
      have heval (w : Ω) : e w = w.val := rfl
      have hecenter : e zΩ = z := rfl
      have heT : e.target ∈ 𝓝 z := by
        have hh : e.target ∈ 𝓝 (e zΩ) := by
          simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] using
            extChartAt_target_mem_nhdsWithin (I := 𝓘(ℂ, ℂ)) zΩ
        rwa [hecenter] at hh
      obtain ⟨V, hV, hV0, hVe⟩ := hfΩa zΩ
      change AnalyticAt ℂ V z at hV
      change V z ≠ 0 at hV0
      change ∀ᶠ w in 𝓝 z, ∃ hw : V w ≠ 0,
        fΩ (e.symm w) = projectivizeVector 2 (V w) hw at hVe
      refine ⟨V, hV, hV0, ?_⟩
      filter_upwards [heT, hVe] with w hw ⟨hvw, hv⟩
      have hew : (e.symm w).val = w := e.right_inv hw
      have hfval : f (e.symm w).val = fΩ (e.symm w) := by
        dsimp only [f]
        split_ifs with hx
        · rfl
        · exact (hx (e.symm w).property).elim
      exact ⟨hvw, (congrArg f hew).symm.trans (hfval.trans hv)⟩
  have hflifts : HasLocalHolomorphicProjectiveLifts 2 f := by
    intro z
    simpa [chartAt_self_eq] using hflocal z
  have hfa := (hchar f).mpr hflifts
  refine ⟨f, hflifts, hfq, hfend, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ : ∃ x, s x = z := by
      change z ∈ range s
      rw [hsrange]
      exact hz
    have hsS : s (S x) = (D.B.μ : ℂ) * s x := by
      change T.parameter (p (S x)) = _
      rw [hshift, T.parameter_shift]
      rfl
    rw [← hsS, hfq, hfq, hshift]
    exact T.phase_relation _
  · intro g hg hgq
    have heq : ∀ z ≠ 0, g z = f z := by
      intro z hz
      obtain ⟨x, rfl⟩ : ∃ x, s x = z := by
        change z ∈ range s
        rw [hsrange]
        exact hz
      exact (hgq x).trans (hfq x).symm
    funext z
    by_cases hz : z = 0
    · subst z
      have he : g =ᶠ[𝓝[≠] (0 : ℂ)] f := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact heq z hz
      exact tendsto_nhds_unique_of_eventuallyEq
        (hg.mono_left nhdsWithin_le_nhds)
        (hfa.continuous.continuousAt.mono_left nhdsWithin_le_nhds) he
    · exact heq z hz

