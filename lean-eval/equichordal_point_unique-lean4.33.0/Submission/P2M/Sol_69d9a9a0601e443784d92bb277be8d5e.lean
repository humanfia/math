import Submission.P2M.Context_1f129306cadd4956b2807b771d29e5b6
import Submission.Theorems.Thm_Geometry_Equichordal_finite_product_complex_analytic_model
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_proper_projections
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Tactic.FinCases
                                                                              
                                                                                      
                                                                                  
                                                                            
                                                                                       
                                                                     
                              

open Geometry.Equichordal Topology Set Filter Metric
open scoped Manifold ContDiff

set_option maxHeartbeats 300000

theorem _root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ∃ (A : Type) (_ : TopologicalSpace A) (_ : T2Space A)
        (_ : ChartedSpace E A) (_ : IsManifold 𝓘(ℂ, E) ω A),
        ∃ i : BoundaryAnchoredHistory D n → A,
          IsClosedEmbedding i ∧
          ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
            (p : X → BoundaryAnchoredHistory D n),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p) ↔
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                (fun x => (anchoredHistoryParameter (p x)).val) ∧
              ∀ j : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
                (fun x => anchoredHistoryPhase (p x) j) := by
  classical
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  obtain ⟨C, hC, hClift⟩ := complexProjective_holomorphic_iff_local_lifts 2
  letI := C
  letI := hC
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 D.r, isOpen_ball⟩
  obtain ⟨E, hE, hEℂ, hEc, A, hA, hA2, hAC, hAM, e, he⟩ :=
    finite_product_complex_analytic_model (B := U) (Y := CP2) (F := ℂ)
      (G := Fin 2 → ℂ) (n + 1)
  letI := hE
  letI := hEℂ
  letI := hEc
  letI := hA
  letI := hA2
  letI := hAC
  letI := hAM
  let k : BoundaryAnchoredHistory D n → U × (Fin (n + 1) → CP2) :=
    fun H => (anchoredHistoryParameter H, anchoredHistoryPhase H)
  have hkc : Continuous k :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hki : Function.Injective k := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : U × (Fin (n + 1) → CP2) => z.1) hab
    · apply Subtype.ext
      exact congrArg Prod.snd hab
  have haff : Continuous affineToCP2 := by
    have hv : Continuous (fun p : ℂ × ℂ => (![p.1, p.2, 1] : Fin 3 → ℂ)) := by
      apply continuous_pi
      intro j
      fin_cases j <;> fun_prop
    have hv0 (p : ℂ × ℂ) : (![p.1, p.2, 1] : Fin 3 → ℂ) ≠ 0 := by
      intro hh
      have he := congrFun hh 2
      simpa using he
    change Continuous (fun p : ℂ × ℂ => projectivizeVector 2 ![p.1, p.2, 1] (hv0 p))
    have hc := (complexProjective_homogeneous_coordinates 2).1.comp (hv.subtype_mk hv0)
    exact hc
  have hφc := haff.comp ((D.B.Φs_analytic.mono (ball_subset_ball D.r_lt_pair.le)).continuousOn.restrict)
  have hφ : Continuous (boundaryHistoryAnchor D) := hφc
  have hkp : IsProperMap k := isProperMap_of_comp_of_t2 hkc continuous_fst
    (anchored_projective_history_proper_projections (cfg.b : ℂ) (boundaryHistoryAnchor D) hφ n).1
  have hk : IsClosedEmbedding k :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap hkc hki hkp.isClosedMap
  refine ⟨E, hE, hEℂ, hEc, A, hA, hA2, hAC, hAM, e ∘ k,
    e.isClosedEmbedding.comp hk, ?_⟩
  intro X _ _ p
  change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (e ∘ (k ∘ p)) ↔ _
  apply (he X (k ∘ p)).trans
  constructor
  · rintro ⟨hb, hp⟩
    refine ⟨contMDiff_subtype_val.comp hb, fun j => (hClift _).mp (hp j)⟩
  · rintro ⟨hb, hp⟩
    refine ⟨?_, fun j => (hClift _).mpr (hp j)⟩
    intro x
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp (hb x)

