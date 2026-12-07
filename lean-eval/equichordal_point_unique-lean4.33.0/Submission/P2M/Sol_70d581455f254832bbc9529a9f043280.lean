import Submission.P2M.Context_d04ac584c68a4814a6a411ec0f15ec8b
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Theorems.Thm_Geometry_Equichordal_tdyn_reflectVertical
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_involution_geometry
                                                             
                                                             
                                                              
                                                                         

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution (cfg : GeneralizedConfig)
    (T : frontier cfg.K ≃ₜ frontier cfg.K)
    (hT : ∀ q : frontier cfg.K, (T q).1 = tdynFormula cfg.b q.1) :
    ∀ (q : frontier cfg.K) (hq : reflectVertical q.1 ∈ frontier cfg.K),
      (T ⟨reflectVertical q.1, hq⟩).1 = reflectVertical (T.symm q).1 := by
  have hinverse (q : frontier cfg.K) :
      (T.symm q).1 = tdynFormula (-cfg.b) q.1 := by
    let p : frontier cfg.K := T.symm q
    have hpR := endpointFlip_boundary cfg.compact_K cfg.convex_K
      cfg.chord_right p.property
    have hpL := endpointFlip_boundary cfg.compact_K cfg.convex_K
      cfg.chord_left hpR.2
    have hLL := (endpointFlip_involution_geometry hpL.1).2.2
    have hRR := (endpointFlip_involution_geometry hpR.1).2.2
    have hcomp : tdynFormula (-cfg.b) (tdynFormula cfg.b p.1) = p.1 := by
      simp only [tdynFormula, neg_neg]
      rw [hLL, hRR]
    have hTp : tdynFormula cfg.b p.1 = q.1 := by
      rw [← hT]
      exact congrArg Subtype.val (T.apply_symm_apply q)
    rw [hTp] at hcomp
    exact hcomp.symm
  intro q hq
  rw [hT, (tdyn_reflectVertical cfg.b q.1).1, hinverse]

