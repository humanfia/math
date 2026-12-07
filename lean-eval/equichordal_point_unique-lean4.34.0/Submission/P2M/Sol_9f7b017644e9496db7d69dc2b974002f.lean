import Submission.P2M.Context_8060bc8cacb74e23af2fbb6c631de119
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_real_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_tdyn_reflectVertical
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_involution_geometry
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
                                                                  
                                                             
                                                              
                                                                         
                                                             

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution (cfg : GeneralizedConfig)
    (T : frontier cfg.K ≃ₜ frontier cfg.K)
    (hT : ∀ q : frontier cfg.K, (T q).1 = tdynFormula cfg.b q.1)
    (q : frontier cfg.K) :
    complexTdyn cfg.b (complexifyPoint (reflectVertical q.1)) =
      complexifyPoint (reflectVertical (T.symm q).1) := by
  have hL := endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left q.2
  have hR := endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hL.2
  have hback : q.1 ∈ dynDomain (-cfg.b) := by
    simpa only [dynDomain, neg_neg, mem_setOf_eq] using And.intro hL.1 hR.1
  have hrefDomain := (tdyn_reflectVertical cfg.b q.1).2.mpr hback
  have hinverse : (T.symm q).1 = tdynFormula (-cfg.b) q.1 := by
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
  rw [(complexTdyn_real_analytic cfg.b (reflectVertical q.1) hrefDomain).1,
    (tdyn_reflectVertical cfg.b q.1).1, ← hinverse]

