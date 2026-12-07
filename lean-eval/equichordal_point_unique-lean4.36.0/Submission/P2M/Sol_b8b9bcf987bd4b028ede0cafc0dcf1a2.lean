import Submission.P2M.Context_c806ce5be7a44a6080dea1623dd4199b
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_cofinite_arithmetic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_scale_cofinite
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eq_iff_frequently_eval_eq
import Mathlib.Analysis.Complex.Basic
                                                            
                                    
                     
                                                                         
                                                                    
                                                                          
                                     

open Filter Topology
open Geometry.Equichordal

theorem _root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution (μ b : ℝ) (hμ : (μ : ℂ) ≠ 0) (X W D : RatFunc ℂ) (a : ℂ)
    (hdir : ∃ᶠ z in 𝓝[≠] a,
      (RatFunc.eval (RingHom.id ℂ) z D) ^ 2 *
        (1 + (RatFunc.eval (RingHom.id ℂ) z W) ^ 2) = 1)
    (hx : ∃ᶠ z in 𝓝[≠] a,
      RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X =
        -RatFunc.eval (RingHom.id ℂ) z X + RatFunc.eval (RingHom.id ℂ) z D)
    (hcross : ∃ᶠ z in 𝓝[≠] a,
      (RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X - (b : ℂ)) *
        RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) W =
      (RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X + (b : ℂ)) *
        RatFunc.eval (RingHom.id ℂ) z W) : RatIdentitiesP8 μ b X W D := by
  let ev (r : RatFunc ℂ) (z : ℂ) := RatFunc.eval (RingHom.id ℂ) z r
  have eadd (r s : RatFunc ℂ) := ((ratfunc_eval_cofinite_arithmetic r s).1).filter_mono (nhdsNE_le_cofinite a)
  have emul (r s : RatFunc ℂ) := ((ratfunc_eval_cofinite_arithmetic r s).2.1).filter_mono (nhdsNE_le_cofinite a)
  have eneg (r : RatFunc ℂ) := ((ratfunc_eval_cofinite_arithmetic r r).2.2.1).filter_mono (nhdsNE_le_cofinite a)
  have epow (r : RatFunc ℂ) := ((ratfunc_eval_cofinite_arithmetic r r).2.2.2.2 2).filter_mono (nhdsNE_le_cofinite a)
  have esub (r s : RatFunc ℂ) : ev (r - s) =ᶠ[𝓝[≠] a]
      (fun z => ev r z - ev s z) := by
    filter_upwards [eadd r (-s), eneg s] with z ha hn
    simpa only [sub_eq_add_neg, hn, ev] using ha
  have eX := (ratfunc_eval_scale_cofinite (μ : ℂ) hμ X).filter_mono (nhdsNE_le_cofinite a)
  have eW := (ratfunc_eval_scale_cofinite (μ : ℂ) hμ W).filter_mono (nhdsNE_le_cofinite a)
  refine ⟨hμ, ?_, ?_, ?_⟩
  · apply (ratfunc_eq_iff_frequently_eval_eq _ _ a).mpr
    apply hdir.mp
    filter_upwards [emul (D ^ 2) (1 + W ^ 2), eadd 1 (W ^ 2),
      epow D, epow W] with z hm ha hd hw
    intro hz
    rw [hm, ha, hd, hw]
    simpa only [RatFunc.eval_one] using hz
  · apply (ratfunc_eq_iff_frequently_eval_eq _ _ a).mpr
    apply hx.mp
    filter_upwards [eX, eadd (-X) D, eneg X] with z hs ha hn
    intro hz
    rw [hs, ha, hn]
    exact hz
  · apply (ratfunc_eq_iff_frequently_eval_eq _ _ a).mpr
    apply hcross.mp
    filter_upwards [eX, eW,
      esub (scaleRatFunc (μ : ℂ) hμ X) (RatFunc.C (b : ℂ)),
      eadd (scaleRatFunc (μ : ℂ) hμ X) (RatFunc.C (b : ℂ)),
      emul (scaleRatFunc (μ : ℂ) hμ X - RatFunc.C (b : ℂ))
        (scaleRatFunc (μ : ℂ) hμ W),
      emul (scaleRatFunc (μ : ℂ) hμ X + RatFunc.C (b : ℂ)) W]
      with z hsx hsw hsub hadd hmulL hmulR
    intro hz
    dsimp only [ev] at hsub
    rw [hmulL, hmulR, hsub, hadd, hsx, hsw]
    simpa only [RatFunc.eval_C, RingHom.id_apply] using hz

