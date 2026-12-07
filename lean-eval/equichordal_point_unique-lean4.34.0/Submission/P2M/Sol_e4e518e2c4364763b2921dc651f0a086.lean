import Submission.P2M.Context_c3b5450ccb8248938493273edd226b0a
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_nonzero_germs
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
                                                                       
                                                                                 
                                                                          
                                                                            
                                                        
                                                 
                                                   
                               
                              

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (M : FiniteBoundaryHistoryModel cfg D n) :
    IsProperMap M.history ∧
    (∀ H : BoundaryAnchoredHistory D n, (M.history ⁻¹' {H}).Finite) ∧
    Dense {x : M.carrier | (M.history x).IsOrdinary} ∧
    range M.history = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
  classical
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  letI : LocallyCompactSpace M.carrier := ChartedSpace.locallyCompactSpace ℂ M.carrier
  have hp : IsProperMap M.history := isProperMap_of_comp_of_t2 M.history_continuous
    (continuous_fst.comp continuous_subtype_val) M.parameter_proper
  have hfinite (H : BoundaryAnchoredHistory D n) : (M.history ⁻¹' {H}).Finite :=
    (M.parameter_finite (anchoredHistoryParameter H)).subset
      (fun x hx => congrArg anchoredHistoryParameter hx)
  obtain ⟨_, hnon⟩ := finiteBoundaryHistoryModel_nonzero_germs cfg D n M
  let F : Fin (n + 1) × Fin 3 → M.carrier → ℂ := fun ij x =>
    ![M.vector ij.1 x 2,
      (M.vector ij.1 x 0 - (cfg.b : ℂ) * M.vector ij.1 x 2) ^ 2 + M.vector ij.1 x 1 ^ 2,
      (M.vector ij.1 x 0 + (cfg.b : ℂ) * M.vector ij.1 x 2) ^ 2 + M.vector ij.1 x 1 ^ 2] ij.2
  have hFc (ij) : Continuous (F ij) := by
    obtain ⟨i,j⟩ := ij
    have hf : ContDiff ℂ ω (fun v : Fin 3 → ℂ =>
        ![v 2, (v 0 - (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2,
          (v 0 + (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2] j) := by
      fin_cases j <;> dsimp <;> fun_prop
    exact (hf.contMDiff.comp (M.vector_analytic i)).continuous
  have hFn (ij) (x) : ¬ ∀ᶠ y in 𝓝 x, F ij y = 0 := by
    obtain ⟨i,j⟩ := ij
    fin_cases j
    · exact (hnon i x).1
    · exact (hnon i x).2.1
    · exact (hnon i x).2.2
  have hFd (ij) : Dense {x | F ij x ≠ 0} := by
    intro x
    apply mem_closure_iff_frequently.mpr
    simpa only [Filter.Frequently, mem_ofPred_eq, not_not] using hFn ij x
  have hG : Dense (⋂ ij, {x | F ij x ≠ 0}) := dense_iInter_of_isOpen
    (fun ij => isOpen_ne.preimage (hFc ij)) hFd
  have hOrd : (⋂ ij, {x | F ij x ≠ 0}) ⊆ {x | (M.history x).IsOrdinary} := by
    intro x hx i
    have hx' := mem_iInter.mp hx
    have hz : M.vector i x 2 ≠ 0 := hx' (i,0)
    have hl : (M.vector i x 0 - (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2 ≠ 0 := hx' (i,1)
    have hr : (M.vector i x 0 + (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2 ≠ 0 := hx' (i,2)
    have hv : M.vector i x ≠ 0 := fun h => hz (congrFun h 2)
    refine ⟨(M.vector i x 0 / M.vector i x 2, M.vector i x 1 / M.vector i x 2),
      (M.vector_represents i x hv).trans
        ((cartesian_projective_affine_chart (cfg.b : ℂ)).2.1 _ hv hz), ?_, ?_⟩
    · have he : (M.vector i x 0 / M.vector i x 2 - (cfg.b : ℂ)) ^ 2 +
          (M.vector i x 1 / M.vector i x 2) ^ 2 =
          ((M.vector i x 0 - (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2) /
            M.vector i x 2 ^ 2 := by field_simp
      rw [he]
      exact div_ne_zero hl (pow_ne_zero _ hz)
    · have he : (M.vector i x 0 / M.vector i x 2 + (cfg.b : ℂ)) ^ 2 +
          (M.vector i x 1 / M.vector i x 2) ^ 2 =
          ((M.vector i x 0 + (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2) /
            M.vector i x 2 ^ 2 := by field_simp
      rw [he]
      exact div_ne_zero hr (pow_ne_zero _ hz)
  have hd := hG.mono hOrd
  refine ⟨hp, hfinite, hd, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact M.history_continuous.continuousAt.continuousWithinAt.mem_closure (hd x)
      (fun _ h => h)
  · apply closure_minimal
    · intro H hH
      exact M.covers_ordinary H hH
    · exact hp.isClosedMap.isClosed_range

