import Submission.P2M.Context_eaa6e58182c94bafb8e847b5d4c60210
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_finite_horizontal_model
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_nonzero_germs
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_phase_nonconstant_of_dense_ordinary
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_manifold_compatible_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_manifold_equalizer_derivedSet
import Submission.Theorems.Thm_Geometry_Equichordal_proper_finite_map_derivedSet_image
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic.FinCases
                                                                     
                                                                                        
                                                                                 
                                                                                                    
                                                                                      
                                                                            
                                                                          
                                                                                             
                                                                                  
                                                                           
                                      
                                                        
                              

open Geometry.Equichordal Set Metric Filter Topology IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (X : Type) (tX : TopologicalSpace X), letI := tX;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ cX : ChartedSpace ℂ X, letI := cX;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ∃ q : X → ball (0 : ℂ) D.r × ball (0 : ℂ) D.r,
          IsProperMap q ∧ (∀ w, (q ⁻¹' {w}).Finite) ∧
          range q = derivedSet (boundaryHorizontalEndpointMatches D n) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (q x).1.val) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (q x).2.val) ∧
          IsOpenMap (fun x => (q x).1) ∧ IsOpenMap (fun x => (q x).2) ∧
          ∀ x,
            (¬ ∀ᶠ y in 𝓝 x, (q y).1 = (q x).1) ∧
            (¬ ∀ᶠ y in 𝓝 x, (q y).2 = (q x).2) := by
  classical
  let O : TopologicalSpace.Opens ℂ := ⟨ball 0 D.r, isOpen_ball⟩
  let : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  obtain ⟨M, _, _, hdense, himage, hlifts⟩ :=
    boundaryAnchoredHistory_finite_horizontal_model cfg D n
  obtain ⟨C, hC, hiff⟩ := complexProjective_holomorphic_iff_local_lifts 2
  let : ChartedSpace (Fin 2 → ℂ) CP2 := C
  let : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω CP2 := hC
  let f : O → CP2 := fun z => affineToCP2 (-D.B.Φs z.val)
  let g : M.carrier → CP2 := fun x => anchoredHistoryPhase (M.history x) 0
  let t : M.carrier → O := fun x => anchoredHistoryParameter (M.history x)
  let p : O × M.carrier → O × O := fun x => (x.1, t x.2)
  have hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω f := by
    apply (hiff f).mpr
    let V : O → Fin 3 → ℂ := fun x => ![-(D.B.Φs x.val).1, -(D.B.Φs x.val).2, 1]
    have hV : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω V := by
      intro a
      have hΦ := D.B.Φs_analytic a.val (ball_subset_ball D.r_lt_pair.le a.property)
      have ha : AnalyticAt ℂ (fun z => ![-(D.B.Φs z).1, -(D.B.Φs z).2, (1 : ℂ)]) a.val := by
        apply analyticAt_pi_iff.mpr
        intro i
        fin_cases i
        · exact (analyticAt_fst.comp hΦ).neg
        · exact (analyticAt_snd.comp hΦ).neg
        · exact analyticAt_const
      exact ha.contDiffAt.contMDiffAt.comp a (contMDiff_subtype_val a)
    have hVne (x : O) : V x ≠ 0 := by
      intro h
      simpa [V] using congrFun h 2
    intro a
    let e := extChartAt 𝓘(ℂ, ℂ) a
    have he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e a) :=
      (contMDiffWithinAt_extChartAt_symm_range_self (n := ω) a).contMDiffAt (by simp)
    have hea : e.symm (e a) = a := e.left_inv (mem_extChartAt_source a)
    refine ⟨V ∘ e.symm, ((hV a).comp_of_eq he hea).contDiffAt.analyticAt,
      ?_, ?_⟩
    · exact hVne (e.symm (e a))
    · exact Filter.Eventually.of_forall fun z => ⟨hVne (e.symm z), rfl⟩
  have hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω g := (hiff g).mpr (hlifts 0)
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply D.B.Φs_injective (ball_subset_ball D.r_lt_pair.le x.property)
      (ball_subset_ball D.r_lt_pair.le y.property)
    exact neg_injective ((cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective hxy)
  have hfn (x : O) : ¬ ∀ᶠ y in 𝓝 x, f y = f x := by
    intro he
    have hs : ({x} : Set O) ∈ 𝓝 x := he.mono fun _ h => hfi h
    have hsingle : ({x.val} : Set ℂ) ∈ 𝓝 x.val := by
      have hi := O.isOpen.isOpenMap_subtype_val
      have hx := hi.image_mem_nhds hs
      simpa only [image_singleton] using hx
    exact infinite_of_mem_nhds x.val hsingle (finite_singleton _)
  have hgn : ∀ x : M.carrier, ¬ ∀ᶠ y in 𝓝 x, g y = g x :=
    boundaryAnchoredHistory_phase_nonconstant_of_dense_ordinary cfg D n M.history
      M.history_continuous hdense (fun x h =>
        (finiteBoundaryHistoryModel_nonzero_germs cfg D n M).1 x
          (h.mono fun _ he => congrArg Subtype.val he)) 0
  have hp : IsProperMap p := isProperMap_id.prodMap M.parameter_proper
  have hpfinite (w : O × O) : (p ⁻¹' {w}).Finite := by
    apply ((finite_singleton w.1).prod (M.parameter_finite w.2)).subset
    intro x hx
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  have hR : p '' {x : O × M.carrier | f x.1 = g x.2} =
      boundaryHorizontalEndpointMatches D n := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨M.history x.2, ?_, rfl, hx.symm⟩
      rw [← himage]
      exact mem_range_self x.2
    · rintro ⟨H, hH, hparam, hphase⟩
      rw [← himage] at hH
      obtain ⟨x, rfl⟩ := hH
      exact ⟨(w.1, x), hphase.symm, Prod.ext rfl hparam⟩
  obtain ⟨X, tX, hX2, hXsc, cX, hXm, π, hπ, hπrange, hπproper, hπfinite,
    _, _, hπ1, hπ2, hπnon⟩ :=
    holomorphic_manifold_compatible_proper_normalization f g hf hg hfn hgn
  let := tX
  let := hX2
  let := hXsc
  let := cX
  let := hXm
  let q : X → O × O := p ∘ π
  have hq1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (q x).1.val) :=
    contMDiff_subtype_val.comp hπ.fst
  have hq2 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (q x).2.val) :=
    M.parameter_analytic.comp hπ.snd
  refine ⟨X, tX, hX2, hXsc, cX, hXm, q, hp.comp hπproper, ?_, ?_,
    hq1, hq2, hπ1.1, M.parameter_open.comp hπ2.1, ?_⟩
  · intro w
    exact (hpfinite w).preimage' (fun a _ => hπfinite a)
  · change range (p ∘ π) = _
    rw [range_comp, hπrange, ← holomorphic_manifold_equalizer_derivedSet f g hf hg hfn hgn,
      ← proper_finite_map_derivedSet_image p hp hpfinite, hR]
  · intro x
    refine ⟨(hπnon x).1, ?_⟩
    intro he
    obtain ⟨U, hconst, hU, hxU⟩ := mem_nhds_iff.mp he
    have hn : ((fun y => (π y).2) '' U) ∈ 𝓝 (π x).2 :=
      hπ2.1.image_mem_nhds (hU.mem_nhds hxU)
    apply (show ¬ ∀ᶠ y in 𝓝 (π x).2, t y = t (π x).2 from ?_)
    apply eventually_of_mem hn
    rintro y ⟨z, hz, rfl⟩
    exact hconst hz
    intro heq
    apply (finiteBoundaryHistoryModel_nonzero_germs cfg D n M).1 (π x).2
    exact heq.mono fun z hz => congrArg Subtype.val hz

