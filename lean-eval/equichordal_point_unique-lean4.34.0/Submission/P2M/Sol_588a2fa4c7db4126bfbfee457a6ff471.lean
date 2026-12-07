import Submission.P2M.Context_94ae16cae88346a39d55df11d81de183
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_order_zero_pos
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_equichordal_endpoint_multiplier
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_meromorphic_orders
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_cofinite_arithmetic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_scale_cofinite
import Mathlib.Tactic
                                                                           
                                                                                    
                                                                   
                                                                         
                                                                    
                     

open Filter Topology Set Geometry.Equichordal

theorem _root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0) :
    ratFiniteOrder 0 W = 1 := by
  have hden : 0 < 1 + 2 * b := by linarith [hb.1]
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact div_pos (by linarith [hb.2]) hden
  have hμlt : μ < 1 := by
    rw [hμeq]
    exact (div_lt_one hden).mpr (by linarith [hb.1])
  have hpos := ratfunc_equichordal_order_zero_pos ⟨hμpos, hμlt⟩ hb hP8 hW
  let n : ℕ := (ratFiniteOrder 0 W).toNat
  have hn : (n : ℤ) = ratFiniteOrder 0 W := Int.toNat_of_nonneg hpos.le
  have hnpos : 0 < n := by omega
  let ev (r : RatFunc ℂ) (z : ℂ) := RatFunc.eval (RingHom.id ℂ) z r
  have eadd (r s : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r s).1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have emul (r s : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r s).2.1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have eneg (r : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r r).2.2.1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have epow (r : RatFunc ℂ) :=
    ((ratfunc_eval_cofinite_arithmetic r r).2.2.2.2 2).filter_mono
      (nhdsNE_le_cofinite (0 : ℂ))
  have esub (r s : RatFunc ℂ) : ev (r - s) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ev r z - ev s z) := by
    filter_upwards [eadd r (-s), eneg s] with z ha hh
    simpa only [sub_eq_add_neg, hh, ev] using ha
  have eX := (ratfunc_eval_scale_cofinite (μ : ℂ) hP8.μ_ne_zero X).filter_mono
    (nhdsNE_le_cofinite (0 : ℂ))
  have eW := (ratfunc_eval_scale_cofinite (μ : ℂ) hP8.μ_ne_zero W).filter_mono
    (nhdsNE_le_cofinite (0 : ℂ))
  have hdir : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ev D z ^ 2 * (1 + ev W z ^ 2) = 1 := by
    filter_upwards [emul (D ^ 2) (1 + W ^ 2), eadd 1 (W ^ 2), epow D, epow W]
      with z hm ha hd hw
    have hh := congrArg (fun r => ev r z) hP8.direction
    dsimp only [ev] at hh ⊢
    rw [hm, ha, hd, hw] at hh
    simpa only [RatFunc.eval_one] using hh
  have hshift : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ev X ((μ : ℂ) * z) = -ev X z + ev D z := by
    filter_upwards [eX, eadd (-X) D, eneg X] with z hs ha hn
    have hh := congrArg (fun r => ev r z) hP8.xShift
    dsimp only [ev] at hh ⊢
    rw [hs, ha, hn] at hh
    exact hh
  have hcross : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (ev X ((μ : ℂ) * z) - (b : ℂ)) * ev W ((μ : ℂ) * z) =
      (ev X ((μ : ℂ) * z) + (b : ℂ)) * ev W z := by
    filter_upwards [eX, eW,
      esub (scaleRatFunc (μ : ℂ) hP8.μ_ne_zero X) (RatFunc.C (b : ℂ)),
      eadd (scaleRatFunc (μ : ℂ) hP8.μ_ne_zero X) (RatFunc.C (b : ℂ)),
      emul (scaleRatFunc (μ : ℂ) hP8.μ_ne_zero X - RatFunc.C (b : ℂ))
        (scaleRatFunc (μ : ℂ) hP8.μ_ne_zero W),
      emul (scaleRatFunc (μ : ℂ) hP8.μ_ne_zero X + RatFunc.C (b : ℂ)) W]
      with z hsx hsw hsub hadd hmulL hmulR
    have hh := congrArg (fun r => ev r z) hP8.cross
    dsimp only [ev] at hh hsub ⊢
    rw [hmulL, hmulR, hsub, hadd, hsx, hsw] at hh
    simpa only [RatFunc.eval_C, RingHom.id_apply] using hh
  have ho := ratfunc_meromorphic_orders W hW
  have horder : meromorphicOrderAt (ev W) 0 = (n : WithTop ℤ) := by
    rw [ho.2.1 0, ← hn]
    rfl
  have hm := (meromorphic_equichordal_endpoint_multiplier μ b ⟨hμpos, hμlt⟩ hb.1
    (ev X) (ev W) (ev D) n hnpos (ho.1 0) horder hdir hshift hcross).1
  have hn1 : n = 1 := (pow_right_strictAnti₀ hμpos hμlt).injective (by
    rw [pow_one]
    exact hm.trans hμeq.symm)
  rw [← hn, hn1]
  rfl

