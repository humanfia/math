import Submission.P2M.Context_ea4ba3c6ed384a0f8e957103d17278bf
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_intrinsic_normalized_append
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_complex_curve_directLimit
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_precompact_stage_exhaustion
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_compact_subset_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_directLimit_rescaled_coordinate
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_holomorphic_lift
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_holomorphic_phases_discrete_fibers
                                                                          
                                                                                            
                                                                             
                                                                                
                                                                         
                                                                                   
                                                                     
                                                                                      
                                                                                                   

open Geometry.Equichordal Set Topology Filter Metric Function
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false in
theorem _root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z))) :
    ∃ step : ∀ n, (N n).carrier → (N (n + 1)).carrier,
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (step n) ∧
        IsOpenEmbedding (step n) ∧ IsCompact (closure (range (step n))) ∧
        (∀ x, (N (n + 1)).history (step n x) =
          anchoredHistoryAppend (boundaryHistoryScale D) h n ((N n).history x)) ∧
        range (step n) = (N (n + 1)).history ⁻¹'
          range (anchoredHistoryAppend (boundaryHistoryScale D) h n)) ∧
      ∃ f : ∀ i j, i ≤ j → C((N i).carrier, (N j).carrier),
        ∃ ds : DirectedSystem (fun n => (N n).carrier) (f · · ·),
          (∀ i j hij x, f i j hij x = Nat.leRecOn hij (fun {n} => step n) x) ∧
          (letI := ds;
            let X := DirectLimit (fun n => (N n).carrier) f
            T2Space X ∧ SecondCountableTopology X ∧ LocallyCompactSpace X ∧
            (∀ n, IsOpenEmbedding (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) ∧
              IsCompact (closure (range (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X))))) ∧
            (∀ K : Set X, IsCompact K → ∃ n, ∃ L : Set (N n).carrier,
              IsCompact L ∧ (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) '' L = K) ∧
            ∃ c : ChartedSpace ℂ X, letI := c;
              IsManifold 𝓘(ℂ, ℂ) ω X ∧
              (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X))) ∧
              ∃ (Ψ : X → ℂ) (Sh : X → CP2),
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ψ ∧
                HasLocalHolomorphicProjectiveLifts 2 Sh ∧
                (∀ n (x : (N n).carrier),
                  Ψ ⟦⟨n, x⟩⟧ = ((D.B.μ : ℂ) ^ n)⁻¹ *
                    (anchoredHistoryParameter ((N n).history x)).val ∧
                  Sh ⟦⟨n, x⟩⟧ = anchoredHistoryPhase ((N n).history x) 0) ∧
                Surjective Ψ ∧ IsOpenMap Ψ ∧
                (∀ z : ℂ, IsDiscrete (Ψ ⁻¹' {z})) ∧
                (∀ x, ¬ ∀ᶠ y in 𝓝 x, Ψ y = Ψ x) ∧
                ∀ x, ¬ ∀ᶠ y in 𝓝 x, Sh y = Sh x) := by
  classical
  have hstep (n : ℕ) : ∃ s : (N n).carrier → (N (n + 1)).carrier,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧ IsOpenEmbedding s ∧
      IsCompact (closure (range s)) ∧
      (∀ x, (N (n + 1)).history (s x) =
        anchoredHistoryAppend (boundaryHistoryScale D) h n ((N n).history x)) ∧
      range s = (N (n + 1)).history ⁻¹'
        range (anchoredHistoryAppend (boundaryHistoryScale D) h n) := by
    have hlocal (k : ℕ) (x : (N k).carrier) :
        ∃ W ∈ 𝓝 x, InjOn (N k).history W := by
      obtain ⟨W, hW, hx, hi⟩ := (N k).history_local x
      exact ⟨W, hW.mem_nhds hx, hi⟩
    obtain ⟨ht, e, hea, heia, heo, hecompact, heq, heimage, -⟩ :=
      boundaryAnchoredHistory_intrinsic_normalized_append cfg D n h
        (N n).history (N (n + 1)).history (N n).history_proper
        (N (n + 1)).history_proper (hlocal n) (hlocal (n + 1))
        (N n).history_germs (N (n + 1)).history_germs
        (N n).history_image (N (n + 1)).history_image
        (N n).parameter_analytic (N (n + 1)).parameter_analytic
        (N n).phase_lifts (N (n + 1)).phase_lifts
    exact ⟨fun x => (e x).val, contMDiff_subtype_val.comp hea, heo, hecompact, heq, heimage⟩
  choose step hstep using hstep
  obtain ⟨f, ds, hf, hgen, hT2, hcount, hjopen, hexhaust, c, hm, hja⟩ :=
    sequential_complex_curve_directLimit (fun n => (N n).carrier) step
      (fun n => (hstep n).2.1) (fun n => (hstep n).1)
  let := ds
  let X := DirectLimit (fun n => (N n).carrier) f
  let : T2Space X := hT2
  let : SecondCountableTopology X := hcount
  let : ChartedSpace ℂ X := c
  let : IsManifold 𝓘(ℂ, ℂ) ω X := hm
  have hfo : ∀ i j hij, IsOpenEmbedding (f i j hij) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      have he : (f i i le_rfl : _ → _) = id := by
        funext x
        simpa only [Nat.leRecOn_self, id_eq] using hf i i le_rfl x
      rw [he]
      exact IsOpenEmbedding.id
    | succ j hij ih =>
      have he : (f i (j + 1) (Nat.le_succ_of_le hij) : _ → _) = step j ∘ f i j hij := by
        funext x
        simp only [hf, Nat.leRecOn_succ hij, Function.comp_apply]
      rw [he]
      exact (hstep j).2.1.comp ih
  have hfstep (n : ℕ) : (f n (n + 1) (Nat.le_succ n) : _ → _) = step n := by
    funext x
    simpa only [Nat.leRecOn_succ'] using hf n (n + 1) (Nat.le_succ n) x
  obtain ⟨hlc, hjcompact, -⟩ := directLimit_precompact_stage_exhaustion
    (fun n => (N n).carrier) f hfo (fun n => by
      rw [hfstep]; exact (hstep n).2.2.1)
  let param (n : ℕ) (x : (N n).carrier) : ℂ :=
    (anchoredHistoryParameter ((N n).history x)).val
  have hparamstep (n : ℕ) (x : (N n).carrier) :
      param (n + 1) (f n (n + 1) (Nat.le_succ n) x) = (D.B.μ : ℂ) * param n x := by
    rw [hfstep]
    dsimp only [param]
    rw [(hstep n).2.2.2.1 x]
    rfl
  have hparamnon (n : ℕ) (x : (N n).carrier) :
      ¬ ∀ᶠ y in 𝓝 x, param n y = param n x := by
    intro he
    have hopen : IsOpenMap (param n) := isOpen_ball.isOpenMap_subtype_val.comp
      (N n).parameter_open
    have hc : ∀ᶠ z in 𝓝 (param n x), z = param n x := hopen.nhds_le x he
    have hc' : ∀ᶠ z in 𝓝[≠] (param n x), False := by
      filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
      exact hne hz
    exact (Filter.Eventually.exists hc').elim fun _ hf => hf
  have hcover (n : ℕ) : ball (0 : ℂ) D.r ⊆ range (param n) := by
    intro z hz
    obtain ⟨x, hx⟩ := (N n).parameter_surjective ⟨z, hz⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt D.B.μ_mem.1)
  have hμlt : ‖(D.B.μ : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1]
      using D.B.μ_mem.2
  obtain ⟨Ψ, hΨ, -⟩ := sequential_directLimit_rescaled_coordinate
    (fun n => (N n).carrier) f hfo hja (D.B.μ : ℂ) hμ hμlt param
    (fun n => (N n).parameter_analytic) hparamstep hparamnon D.r D.r_pos hcover
  obtain ⟨C, hC, hCtest⟩ := complexProjective_holomorphic_iff_local_lifts 2
  let := C
  let := hC
  let phase (n : ℕ) (x : (N n).carrier) : CP2 :=
    anchoredHistoryPhase ((N n).history x) 0
  have hphase (n : ℕ) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (phase n) :=
    (hCtest _).mpr ((N n).phase_lifts 0)
  have hphasestep (n : ℕ) (x : (N n).carrier) :
      phase (n + 1) (step n x) = phase n x := by
    dsimp only [phase]
    rw [(hstep n).2.2.2.1 x]
    simp [anchoredHistoryPhase, anchoredHistoryAppend]
  have hphasecompat (i j : ℕ) (hij : i ≤ j) (x : (N i).carrier) :
      phase i x = phase j (f i j hij x) := by
    induction j, hij using Nat.le_induction with
    | base => simp only [hf, Nat.leRecOn_self]
    | succ j hij ih =>
      rw [← DirectedSystem.map_map' f hij (Nat.le_succ j), hfstep, hphasestep]
      exact ih
  obtain ⟨Sh, hSh, -⟩ := directLimit_holomorphic_lift (fun n => (N n).carrier)
    f hfo hja phase hphase hphasecompat
  have hShnon (x : X) : ¬ ∀ᶠ y in 𝓝 x, Sh y = Sh x := by
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    have hn := ((boundaryAnchoredHistory_holomorphic_phases_discrete_fibers cfg D n
      (fun x => anchoredHistoryParameter ((N n).history x))
      (N n).parameter_proper.isClosedMap (N n).parameter_open
      (N n).history (N n).history_proper.continuous (fun _ => rfl)
      (N n).phase_lifts).2 0).1 a
    intro he
    apply hn
    have he' := (hja n).continuous.continuousAt.eventually he
    simpa only [hSh.2, phase] using he'
  refine ⟨step, hstep, f, ds, hf, hT2, hcount, hlc, ?_, ?_, c, hm, hja,
    Ψ, Sh, hΨ.1, (hCtest Sh).mp hSh.1, ?_, hΨ.2.2.1, hΨ.2.2.2.1,
    hΨ.2.2.2.2.1, hΨ.2.2.2.2.2, hShnon⟩
  · exact fun n => ⟨hjopen n, hjcompact n⟩
  · exact fun K hK => directLimit_compact_subset_lifts (fun n => (N n).carrier) f hfo K hK
  · exact fun n x => ⟨hΨ.2.1 n x, hSh.2 n x⟩

