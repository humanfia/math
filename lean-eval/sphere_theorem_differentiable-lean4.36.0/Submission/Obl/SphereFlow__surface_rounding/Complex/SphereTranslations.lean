import Mathlib
import LeanPool.JacobianDiffgeo.ProjectiveLine.Holomorphy

open Set Filter
open scoped Manifold ContDiff Topology OnePoint

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

noncomputable def sphereTranslation (a : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.addRight a).onePointCongr

@[scoped simp] theorem sphereTranslation_coe (a z : ℂ) :
    sphereTranslation a (z : OnePoint ℂ) = ((z + a : ℂ) : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereTranslation_infty (a : ℂ) :
    sphereTranslation a (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereTranslation_symm (a : ℂ) :
    (sphereTranslation a).symm = sphereTranslation (-a) := by
  ext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => change ((z - a : ℂ) : OnePoint ℂ) = ((z + -a : ℂ) : OnePoint ℂ)
             rw [sub_eq_add_neg]

theorem contMDiff_sphereTranslation (a : ℂ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereTranslation a) := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    rw [RS.P1.contMDiffAt_iff_analyticAt_of_eq_infty (sphereTranslation_infty a),
      RS.P1.chartAt_infty, RS.P1.invChart_apply_infty]
    refine ⟨(sphereTranslation a).continuous.continuousAt, ?_⟩
    have hrat : AnalyticAt ℂ (fun w : ℂ => w / (1 + a * w)) 0 :=
      analyticAt_id.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by simp)
    apply hrat.congr
    filter_upwards [] with w
    symm
    change RS.P1.invChart (sphereTranslation a (RS.P1.invChart.symm w)) = w / (1 + a * w)
    by_cases hw : w = 0
    · simp [hw]
    · rw [RS.P1.invChart_symm_apply, RS.P1.inversion_coe hw,
        sphereTranslation_coe, RS.P1.invChart_apply_coe]
      field_simp
  | coe z =>
    rw [RS.P1.contMDiffAt_iff_analyticAt_of_ne_infty (by simp :
      sphereTranslation a (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ)),
      RS.P1.chartAt_coe, RS.P1.coeChart_apply_coe]
    refine ⟨(sphereTranslation a).continuous.continuousAt, ?_⟩
    simp only [Function.comp_def, RS.P1.coeChart_symm_apply, sphereTranslation_coe,
      RS.P1.coeChart_apply_coe]
    exact analyticAt_id.add analyticAt_const

noncomputable def sphereTranslationDiffeomorph (a : ℂ) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω where
  toEquiv := (sphereTranslation a).toEquiv
  contMDiff_toFun := contMDiff_sphereTranslation a
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereTranslation a).symm
    rw [sphereTranslation_symm]
    exact contMDiff_sphereTranslation (-a)

end Submission.Obl.SphereFlow__surface_rounding.Complex
