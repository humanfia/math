import Submission.P2M.Context_1accb408764b4a719deab054a5e2eb90
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.Homeomorph.Defs
                                                                 
                     
                                              
                                       
                                       

open Geometry.Equichordal

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private lemma parameterMap_analytic (b : ℂ) :
    AnalyticOnNhd ℂ (affineParameterMap b) affineParameterDomain := by
  intro z hz
  change z.2 ≠ 0 at hz
  unfold affineParameterMap affineParameterSource affineParameterTarget
    signedAffineSource signedAffineTarget complexCircleDirection
  fun_prop

private lemma parameterInverse_analytic (b : ℂ) :
    AnalyticOnNhd ℂ (affineParameterInverse b) Set.univ := by
  intro w _
  unfold affineParameterInverse
  fun_prop

theorem _root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution (b : ℂ) :
    IsOpen affineParameterDomain ∧
    AnalyticOnNhd ℂ (affineParameterMap b) affineParameterDomain ∧
    AnalyticOnNhd ℂ (affineParameterInverse b) Set.univ ∧
    ∃ e : affineParameterDomain ≃ₜ affineCartesianSet b,
      (∀ z, (e z).val = affineParameterMap b z.val) ∧
      (∀ w, (e.symm w).val = affineParameterInverse b w.val) := by
  have hopen : IsOpen affineParameterDomain := by
    exact isOpen_ne.preimage continuous_snd
  have hm := parameterMap_analytic b
  have hi := parameterInverse_analytic b
  have halg := affine_parameter_inverse b
  refine ⟨hopen, hm, hi, ?_⟩
  refine ⟨{
    toFun := fun z => ⟨affineParameterMap b z.val, (halg.1 z.val z.property).1⟩
    invFun := fun w => ⟨affineParameterInverse b w.val, (halg.2 w.val w.property).1⟩
    left_inv := fun z => Subtype.ext (halg.1 z.val z.property).2
    right_inv := fun w => Subtype.ext (halg.2 w.val w.property).2
    continuous_toFun := ?_
    continuous_invFun := ?_
  }, fun _ => rfl, fun _ => rfl⟩
  · exact (hm.continuousOn.domRestrict).subtype_mk _
  · exact ((hi.continuousOn.mono (Set.subset_univ _)).domRestrict).subtype_mk _

