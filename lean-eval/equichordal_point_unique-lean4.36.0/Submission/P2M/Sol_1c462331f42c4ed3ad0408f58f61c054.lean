import Submission.P2M.Context_43129330cff249dcad95d553907d2423
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphicAt_of_punctured_differentiable_pow
import Submission.Theorems.Thm_Geometry_Equichordal_affine_root_cover_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_continuous_lift_analyticAt
import Mathlib.Analysis.Meromorphic.Order
                                                                                      
                                                                     
                                                                                    
                                         

open Geometry.Equichordal Filter Topology

theorem _root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution (b a : ℂ) (p q : ℂ → ℂ × ℂ)
    (hp1 : MeromorphicAt (fun z => (p z).1) a)
    (hp2 : MeromorphicAt (fun z => (p z).2) a)
    (hq : ∀ᶠ z in 𝓝[≠] a, ContinuousAt q z)
    (hrel : ∀ᶠ z in 𝓝[≠] a, CartesianAffineRelation b (p z) (q z))
    (hD : meromorphicOrderAt (fun z => affineDiscriminant b (p z)) a ≠ ⊤) :
    MeromorphicAt (fun z => (q z).1) a ∧
      MeromorphicAt (fun z => (q z).2) a ∧
      MeromorphicAt (fun z => (affineRootCoordinate b (p z, q z)).2) a ∧
      ∀ᶠ z in 𝓝[≠] a,
        (affineRootCoordinate b (p z, q z)).2 ^ 2 = affineDiscriminant b (p z) := by
  let r : ℂ → ℂ := fun z => (affineRootCoordinate b (p z, q z)).2
  have hDm : MeromorphicAt (fun z => affineDiscriminant b (p z)) a :=
    ((hp1.sub (.const b a)).pow 2).add (hp2.pow 2)
  have hDn : ∀ᶠ z in 𝓝[≠] a, affineDiscriminant b (p z) ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hDm).mp hD
  have hqa : ∀ᶠ z in 𝓝[≠] a, AnalyticAt ℂ q z := by
    filter_upwards [hp1.eventually_analyticAt, hp2.eventually_analyticAt, hq, hDn,
      eventually_nhdsNE_eventually_nhds_iff.mpr hrel] with z hz1 hz2 hzq hzD hzrel
    exact cartesian_affine_continuous_lift_analyticAt b p q z (hz1.prod hz2) hzq hzrel hzD
  obtain ⟨ha, _, e, he, hei⟩ := affine_root_cover_homeomorph b
  have hra : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ r z := by
    filter_upwards [hp1.eventually_analyticAt, hp2.eventually_analyticAt, hqa]
      with z hz1 hz2 hzq
    exact (analyticAt_snd.comp ((ha _ (Set.mem_univ _)).comp
      (f := fun z => (p z, q z)) ((hz1.prod hz2).prod hzq))).differentiableAt
  have hident : ∀ᶠ z in 𝓝[≠] a, r z ^ 2 = affineDiscriminant b (p z) ∧
      affineRootReconstruction b (p z, r z) = (p z, q z) := by
    filter_upwards [hrel, hDn] with z hz hDz
    let w : {w : affineCartesianSet b // affineDiscriminant b w.val.1 ≠ 0} :=
      ⟨⟨(p z, q z), hz⟩, hDz⟩
    have hc : (e w).val.val = (p z, r z) := he w
    have hsq := (e w).val.prop
    change affineDiscriminant b (e w).val.val.1 = (e w).val.val.2 ^ 2 at hsq
    rw [hc] at hsq
    have hrec := hei (e w)
    rw [e.symm_apply_apply, hc] at hrec
    exact ⟨hsq.symm, hrec.symm⟩
  have hrm : MeromorphicAt r a :=
    meromorphicAt_of_punctured_differentiable_pow r a 2 (by decide) hra
      (hDm.congr (hident.mono fun _ hz => hz.1.symm))
  have hrec1 : MeromorphicAt (fun z => (affineRootReconstruction b (p z, r z)).2.1) a :=
    (MeromorphicAt.const (-b) a).add
      (((MeromorphicAt.const 1 a).sub hrm).mul ((hp1.sub (.const b a)).div hrm))
  have hrec2 : MeromorphicAt (fun z => (affineRootReconstruction b (p z, r z)).2.2) a :=
    ((MeromorphicAt.const 1 a).sub hrm).mul (hp2.div hrm)
  exact ⟨hrec1.congr (hident.mono fun _ hz => congrArg (fun w => w.2.1) hz.2),
    hrec2.congr (hident.mono fun _ hz => congrArg (fun w => w.2.2) hz.2),
    hrm, hident.mono fun _ hz => hz.1⟩

