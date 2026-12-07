import Submission.P2M.Context_cfafa3238e19405b8d71bd891ab36843
import Submission.Theorems.Thm_Geometry_Equichordal_affine_root_cover_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_continuousAt_of_analytic_comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
                                                                     
                                                                                    
                                          
                     

open Geometry.Equichordal Filter Topology

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem _root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℂ) (p q : E → ℂ × ℂ) (x : E)
    (hp : AnalyticAt ℂ p x) (hq : ContinuousAt q x)
    (hrel : ∀ᶠ y in 𝓝 x, CartesianAffineRelation b (p y) (q y))
    (hD : affineDiscriminant b (p x) ≠ 0) : AnalyticAt ℂ q x := by
  obtain ⟨ha, hi, e, he, hei⟩ := affine_root_cover_homeomorph b
  let r : E → ℂ := fun y => (affineRootCoordinate b (p y, q y)).2
  have hrc : ContinuousAt r x :=
    continuous_snd.continuousAt.comp ((ha _ (Set.mem_univ _)).continuousAt.comp
      (hp.continuousAt.prodMk hq))
  have hDa : AnalyticAt ℂ (fun y => affineDiscriminant b (p y)) x := by
    unfold affineDiscriminant
    exact ((analyticAt_fst.comp hp).sub analyticAt_const).pow 2 |>.add
      ((analyticAt_snd.comp hp).pow 2)
  have hDn : ∀ᶠ y in 𝓝 x, affineDiscriminant b (p y) ≠ 0 :=
    hDa.continuousAt.eventually_ne hD
  have hident : ∀ᶠ y in 𝓝 x,
      r y ^ 2 = affineDiscriminant b (p y) ∧
      affineRootReconstruction b (p y, r y) = (p y, q y) := by
    filter_upwards [hrel, hDn] with y hy hDy
    let w : {w : affineCartesianSet b // affineDiscriminant b w.val.1 ≠ 0} :=
      ⟨⟨(p y, q y), hy⟩, hDy⟩
    have hc : (e w).val.val = (p y, r y) := he w
    have hsq := (e w).val.prop
    change affineDiscriminant b (e w).val.val.1 = (e w).val.val.2 ^ 2 at hsq
    rw [hc] at hsq
    have hrec := hei (e w)
    rw [e.symm_apply_apply, hc] at hrec
    exact ⟨hsq.symm, hrec.symm⟩
  have hr0 : r x ≠ 0 := by
    intro hr
    exact hD (by simpa [hr] using hident.self_of_nhds.1.symm)
  have hrsq : AnalyticAt ℂ (fun y => r y ^ 2) x :=
    hDa.congr (hident.mono fun _ h => h.1.symm)
  have hra : AnalyticAt ℂ r x := by
    apply analyticAt_of_continuousAt_of_analytic_comp r (fun t : ℂ => t ^ 2) x hrc
      (analyticAt_id.pow 2) _ hrsq
    have hd : deriv (fun t : ℂ => t ^ 2) (r x) = 2 * r x := by
      simpa using ((hasDerivAt_id (r x)).pow 2).deriv
    rw [hd]
    exact mul_ne_zero (by norm_num) hr0
  have hrec : AnalyticAt ℂ (fun y => affineRootReconstruction b (p y, r y)) x :=
    (hi (p x, r x) hr0).comp (f := fun y => (p y, r y)) (x := x) (hp.prod hra)
  have hqs : AnalyticAt ℂ (fun y => (affineRootReconstruction b (p y, r y)).2) x :=
    analyticAt_snd.comp hrec
  exact hqs.congr (hident.mono fun _ h => congrArg Prod.snd h.2)

