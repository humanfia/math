import Submission.P2M.Context_f73f1fbbe59b47a8b6f4a0cf9cfbe41c
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_phase_no_constant_germ
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_projective_model_exceptional_values
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveArrow_source_localHomeomorph_affine
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_noncompact_holomorphic_normalization
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Tactic.FieldSimp
                                                                       
                                                                                           
                                                                                                    
                                                                                               
                                                                          
                                                                                  
                                                                                      
                                                                            
                                                                                                      
                                         
                               

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (q : M → ball (0 : ℂ) D.r) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (H : M → BoundaryAnchoredHistory D n) (hH : Continuous H)
    (hparam : ∀ x, anchoredHistoryParameter (H x) = q x)
    (hlifts : ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
      (fun x => anchoredHistoryPhase (H x) i)) :
    Dense {x : M | (H x).IsOrdinary} ∧
    ∀ i : Fin (n + 1),
      (∀ x : M, ¬ ∀ᶠ y in 𝓝 x,
        anchoredHistoryPhase (H y) i = anchoredHistoryPhase (H x) i) ∧
      (∀ p : CP2, IsDiscrete {x : M | anchoredHistoryPhase (H x) i = p}) ∧
      ∀ (K : Set M), IsCompact K → ∀ p : CP2,
        (K ∩ {x : M | anchoredHistoryPhase (H x) i = p}).Finite := by
  classical
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  let Z : Fin (n + 1) → Set M := fun i =>
    {x | anchoredHistoryPhase (H x) i ∈ cartesianProjectiveExceptionalLocus (cfg.b : ℂ)}
  let S : Set M := ⋃ i, Z i
  let E : Set (ball (0 : ℂ) D.r) := q '' S
  obtain ⟨_, _, _, _, _, _, _, hEdense, _, _, _, hgood⟩ :=
    boundaryAnchoredHistory_projective_model_exceptional_values cfg D n q hclosed hopen H hparam hlifts
  have hdense : Dense {x : M | (H x).IsOrdinary} := by
    apply (hEdense.preimage hopen).mono
    intro x hx i
    obtain ⟨v, hv⟩ := (complexProjective_homogeneous_coordinates 2).2.1
      (anchoredHistoryPhase (H x) i)
    obtain ⟨hz, hl, hr⟩ := hgood (q x) hx x rfl i v.val v.property hv
    refine ⟨(v.val 0 / v.val 2, v.val 1 / v.val 2),
      hv.symm.trans ((cartesian_projective_affine_chart (cfg.b : ℂ)).2.1 v.val v.property hz), ?_, ?_⟩
    · have he : (v.val 0 / v.val 2 - (cfg.b : ℂ)) ^ 2 + (v.val 1 / v.val 2) ^ 2 =
          ((v.val 0 - (cfg.b : ℂ) * v.val 2) ^ 2 + v.val 1 ^ 2) / v.val 2 ^ 2 := by
        field_simp
      rw [he]
      exact div_ne_zero hl (pow_ne_zero _ hz)
    · have he : (v.val 0 / v.val 2 + (cfg.b : ℂ)) ^ 2 + (v.val 1 / v.val 2) ^ 2 =
          ((v.val 0 + (cfg.b : ℂ) * v.val 2) ^ 2 + v.val 1 ^ 2) / v.val 2 ^ 2 := by
        field_simp
      rw [he]
      exact div_ne_zero hr (pow_ne_zero _ hz)
  have hqc : Continuous q := by
    have he : q = fun x => anchoredHistoryParameter (H x) := funext fun x => (hparam x).symm
    rw [he]
    exact hH.subtype_val.fst
  have hτo : IsOpenMap (fun x => (q x).val) := isOpen_ball.isOpenMap_subtype_val.comp hopen
  have hτc : Continuous (fun x => (q x).val) := continuous_subtype_val.comp hqc
  have hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryParameter (H y) = anchoredHistoryParameter (H x) := by
    intro x hh
    have he : ∀ᶠ z in 𝓝 (q x).val, z = (q x).val := by
      rw [← hτo.map_nhds_eq hτc.continuousAt]
      exact hh.mono fun y hy => congrArg Subtype.val ((hparam y).symm.trans (hy.trans (hparam x)))
    obtain ⟨z, hze, hzne⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (q x).val, z ≠ (q x).val)).exists
    exact hzne hze
  have hanchor : Function.Injective (boundaryHistoryAnchor D) := by
    intro z w he
    apply Subtype.ext
    apply D.B.Φs_injective (ball_subset_ball D.r_lt_pair.le z.property)
      (ball_subset_ball D.r_lt_pair.le w.property)
    exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective he
  have hphase := anchored_projective_history_phase_no_constant_germ
    (cfg.b : ℂ) (boundaryHistoryAnchor D) hanchor
    {a | ∃ p : ℂ × ℂ, a.val.1 = affineToCP2 p ∧ affineDiscriminant (cfg.b : ℂ) p ≠ 0}
    (cartesianProjectiveArrow_source_localHomeomorph_affine (cfg.b : ℂ)) n H hH hnon
    (hdense.mono (fun x hx i => by
      obtain ⟨p, hp, hd, _⟩ := hx i.castSucc
      exact ⟨p, hp, hd⟩))
  obtain ⟨C, hC, hCa⟩ := complexProjective_holomorphic_iff_local_lifts 2
  letI := C
  letI := hC
  refine ⟨hdense, fun i => ?_⟩
  have ha := (hCa (fun x => anchoredHistoryPhase (H x) i)).mpr (hlifts i)
  have hdis := (currentImageGermQuotient_noncompact_holomorphic_normalization
    (fun x => anchoredHistoryPhase (H x) i) ha (hphase i)).2.2.2.2.1
  refine ⟨hphase i, hdis, fun K hK p => ?_⟩
  exact (hK.inter_right (isClosed_singleton.preimage ha.continuous)).finite
    ((hdis p).mono inter_subset_right)

