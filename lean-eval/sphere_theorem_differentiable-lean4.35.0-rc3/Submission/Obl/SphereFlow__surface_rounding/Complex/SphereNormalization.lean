import Submission.Obl.SphereFlow__surface_rounding.Complex.SphereTranslations

open Set Filter
open scoped Manifold ContDiff Topology OnePoint

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

@[scoped simp] theorem sphereTranslationDiffeomorph_coe (a z : ℂ) :
    sphereTranslationDiffeomorph a (z : OnePoint ℂ) = ((z + a : ℂ) : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereTranslationDiffeomorph_infty (a : ℂ) :
    sphereTranslationDiffeomorph a (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

/-- Any sphere point can be carried to infinity by a biholomorphism. -/
theorem exists_sphere_biholomorph_to_infty (q : OnePoint ℂ) :
    ∃ A : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω,
      A q = (∞ : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty => exact ⟨Diffeomorph.refl _ _ _, rfl⟩
  | coe b =>
    refine ⟨(sphereTranslationDiffeomorph (-b)).trans RS.P1.inversionDiffeomorph, ?_⟩
    change RS.P1.inversion (sphereTranslationDiffeomorph (-b) (b : OnePoint ℂ)) = _
    simp

/-- Two distinct sphere points can be normalized to zero and infinity. -/
theorem exists_sphere_biholomorph_zero_infty (p q : OnePoint ℂ) (hpq : p ≠ q) :
    ∃ A : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω,
      A p = ((0 : ℂ) : OnePoint ℂ) ∧ A q = (∞ : OnePoint ℂ) := by
  obtain ⟨B, hB⟩ := exists_sphere_biholomorph_to_infty q
  have hp : B p ≠ (∞ : OnePoint ℂ) := fun h => hpq (B.injective (h.trans hB.symm))
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hp
  refine ⟨B.trans (sphereTranslationDiffeomorph (-a)), ?_, ?_⟩
  · change sphereTranslationDiffeomorph (-a) (B p) = _
    rw [← ha]
    simp
  · change sphereTranslationDiffeomorph (-a) (B q) = _
    rw [hB]
    rfl

noncomputable def sphereScaling (a : ℂ) (ha : a ≠ 0) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.mulLeft₀ a ha).onePointCongr

@[scoped simp] theorem sphereScaling_coe (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    sphereScaling a ha (z : OnePoint ℂ) = ((a * z : ℂ) : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereScaling_infty (a : ℂ) (ha : a ≠ 0) :
    sphereScaling a ha (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereScaling_symm (a : ℂ) (ha : a ≠ 0) :
    (sphereScaling a ha).symm = sphereScaling a⁻¹ (inv_ne_zero ha) := by
  ext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => rfl

theorem contMDiff_sphereScaling (a : ℂ) (ha : a ≠ 0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereScaling a ha) := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    rw [RS.P1.contMDiffAt_iff_analyticAt_of_eq_infty (sphereScaling_infty a ha),
      RS.P1.chartAt_infty, RS.P1.invChart_apply_infty]
    refine ⟨(sphereScaling a ha).continuous.continuousAt, ?_⟩
    have heq : (RS.P1.invChart ∘ sphereScaling a ha ∘ RS.P1.invChart.symm : ℂ → ℂ) =
        fun w => a⁻¹ * w := by
      funext w
      by_cases hw : w = 0
      · simp [hw]
      · simp [RS.P1.invChart_symm_apply, RS.P1.inversion_coe hw, mul_comm]
    rw [heq]
    exact analyticAt_const.mul analyticAt_id
  | coe z =>
    rw [RS.P1.contMDiffAt_iff_analyticAt_of_ne_infty (by simp :
      sphereScaling a ha (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ)),
      RS.P1.chartAt_coe, RS.P1.coeChart_apply_coe]
    refine ⟨(sphereScaling a ha).continuous.continuousAt, ?_⟩
    simp only [Function.comp_def, RS.P1.coeChart_symm_apply, sphereScaling_coe,
      RS.P1.coeChart_apply_coe]
    exact analyticAt_const.mul analyticAt_id

noncomputable def sphereScalingDiffeomorph (a : ℂ) (ha : a ≠ 0) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω where
  toEquiv := (sphereScaling a ha).toEquiv
  contMDiff_toFun := contMDiff_sphereScaling a ha
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereScaling a ha).symm
    rw [sphereScaling_symm]
    exact contMDiff_sphereScaling a⁻¹ (inv_ne_zero ha)

end Submission.Obl.SphereFlow__surface_rounding.Complex
