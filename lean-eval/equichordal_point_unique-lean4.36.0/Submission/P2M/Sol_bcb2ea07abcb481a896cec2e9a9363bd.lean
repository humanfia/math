import Submission.P2M.Context_d0ebf620610649b29a72320d8f83086f
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_cofinite_arithmetic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_scale_cofinite
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_meromorphic_orders
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_identitiesP8_of_germ_equations
                                                            
                                         
                                     
                     
                                                                         
                                                                    
                                                                   
                                                                               

open Filter Topology Set
open Geometry.Equichordal

private theorem scale_tendsto (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun z : ℂ => c * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : ContinuousAt (fun z : ℂ => c * z) 0 := by fun_prop
    simpa only [mul_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero hc hz

theorem _root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution (μ b : ℝ) (hμ : μ ≠ 0) (hb : b ≠ 0)
    (x w d : ℂ → ℂ) (W : RatFunc ℂ) (hW : W ≠ 0)
    (hWg : w =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z W))
    (hdir : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ^ 2 * (1 + w z ^ 2) = 1)
    (hshift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x ((μ : ℂ) * z) = -x z + d z)
    (hcross : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (x ((μ : ℂ) * z) - (b : ℂ)) * w ((μ : ℂ) * z) =
      (x ((μ : ℂ) * z) + (b : ℂ)) * w z) :
    ∃ X D : RatFunc ℂ, RatIdentitiesP8 μ b X W D ∧
      x =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z X) ∧
      d =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z D) := by
  have ho := ratfunc_meromorphic_orders W hW
  have hw0 : MeromorphicAt w 0 := (ho.1 0).congr hWg.symm
  have hwn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), w z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hw0).mp (by
      rw [meromorphicOrderAt_congr hWg, ho.2.1 0]
      simp)
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  let v : ℂ → ℂ := fun z => w ((μ : ℂ)⁻¹ * z)
  have hv : MeromorphicAt v 0 := by
    have hh : MeromorphicAt w ((μ : ℂ)⁻¹ * 0) := by simpa using hw0
    exact hh.comp_analyticAt (by fun_prop)
  have hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (x z - (b : ℂ)) * w z = (x z + (b : ℂ)) * v z := by
    filter_upwards [(scale_tendsto (μ : ℂ)⁻¹ (inv_ne_zero hμc)).eventually hcross]
      with z hz
    simpa only [v, ← mul_assoc, mul_inv_cancel₀ hμc, one_mul] using hz
  have hΔ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), w z - v z ≠ 0 := by
    apply (hw0.sub hv).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    have hfalse : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [h, hc, hwn] with z hz hcz hwz
      have hwvz : w z = v z := sub_eq_zero.mp hz
      rw [← hwvz] at hcz
      have hh : (b : ℂ) * w z = 0 := by linear_combination -hcz / 2
      exact (mul_ne_zero hbc hwz) hh
    exact (Filter.Eventually.exists hfalse).choose_spec
  let ev (r : RatFunc ℂ) (z : ℂ) := RatFunc.eval (RingHom.id ℂ) z r
  have eadd (r s : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r s).1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have emul (r s : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r s).2.1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have eneg (r : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r r).2.2.1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have einv (r : RatFunc ℂ) :=
    (ratfunc_eval_cofinite_arithmetic r r).2.2.2.1.filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  have esub (r s : RatFunc ℂ) : ev (r - s) =ᶠ[𝓝[≠] 0]
      (fun z => ev r z - ev s z) := by
    filter_upwards [eadd r (-s), eneg s] with z ha hn
    simpa only [sub_eq_add_neg, hn, ev] using ha
  have ediv (r s : RatFunc ℂ) : ev (r / s) =ᶠ[𝓝[≠] 0]
      (fun z => ev r z / ev s z) := by
    filter_upwards [emul r s⁻¹, einv s] with z hm hi
    simpa only [div_eq_mul_inv, hi, ev] using hm
  let V := scaleRatFunc (μ : ℂ)⁻¹ (inv_ne_zero hμc) W
  have hVg : v =ᶠ[𝓝[≠] 0] ev V := by
    have hs := (ratfunc_eval_scale_cofinite (μ : ℂ)⁻¹ (inv_ne_zero hμc) W).filter_mono
      (nhdsNE_le_cofinite (0 : ℂ))
    filter_upwards [hs, (scale_tendsto (μ : ℂ)⁻¹ (inv_ne_zero hμc)).eventually hWg]
      with z hz hWz
    exact hWz.trans hz.symm
  let X : RatFunc ℂ := RatFunc.C (b : ℂ) * (W + V) / (W - V)
  have hXg : x =ᶠ[𝓝[≠] 0] ev X := by
    filter_upwards [hc, hΔ, ediv (RatFunc.C (b : ℂ) * (W + V)) (W - V),
      emul (RatFunc.C (b : ℂ)) (W + V), eadd W V, esub W V, hWg, hVg]
      with z hcz hdz hdiv hmul hadd hsub hWz hVz
    have hformula : x z = (b : ℂ) * (w z + v z) / (w z - v z) := by
      apply (eq_div_iff hdz).mpr
      linear_combination hcz
    change x z = ev (RatFunc.C (b : ℂ) * (W + V) / (W - V)) z
    dsimp only [ev] at hdiv hsub hWz hVz ⊢
    rw [hdiv, hmul, hadd, hsub, ← hWz, ← hVz]
    simpa only [ev, RatFunc.eval_C, RingHom.id_apply] using hformula
  let D : RatFunc ℂ := scaleRatFunc (μ : ℂ) hμc X + X
  have hXscale := (scale_tendsto (μ : ℂ) hμc).eventually hXg
  have hWscale := (scale_tendsto (μ : ℂ) hμc).eventually hWg
  have hDg : d =ᶠ[𝓝[≠] 0] ev D := by
    filter_upwards [hshift, hXg, hXscale, eadd (scaleRatFunc (μ : ℂ) hμc X) X,
      (ratfunc_eval_scale_cofinite (μ : ℂ) hμc X).filter_mono (nhdsNE_le_cofinite 0)]
      with z hz hXz hXsz hadd hs
    change d z = ev (scaleRatFunc (μ : ℂ) hμc X + X) z
    dsimp only [ev] at hXsz hXz ⊢
    rw [hadd, hs, ← hXsz, ← hXz]
    linear_combination -hz
  have hP8 : RatIdentitiesP8 μ b X W D := by
    apply ratfunc_identitiesP8_of_germ_equations μ b hμc X W D 0
    · apply Filter.Eventually.frequently
      filter_upwards [hdir, hDg, hWg] with z hz hDz hWz
      simpa only [hDz, hWz, ev] using hz
    · apply Filter.Eventually.frequently
      filter_upwards [hshift, hXg, hDg, hXscale] with z hz hXz hDz hXsz
      simpa only [hXz, hDz, hXsz, ev] using hz
    · apply Filter.Eventually.frequently
      filter_upwards [hcross, hXscale, hWg, hWscale] with z hz hXsz hWz hWsz
      simpa only [hXsz, hWz, hWsz, ev] using hz
  exact ⟨X, D, hP8, hXg, hDg⟩

