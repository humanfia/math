import Mathlib
import LeanPool.JacobianDiffgeo.ProjectiveLine.Holomorphy
import Submission.Obl.SphereFlow__surface_rounding.Complex.HolomorphicCharts

open Set Filter
open scoped Manifold ContDiff Topology OnePoint ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

noncomputable def sphereConjugation : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjCLE.toHomeomorph.onePointCongr

@[scoped simp] theorem sphereConjugation_coe (z : ℂ) :
    sphereConjugation (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereConjugation_infty :
    sphereConjugation (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

@[scoped simp] theorem sphereConjugation_involutive (p : OnePoint ℂ) :
    sphereConjugation (sphereConjugation p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => simp

@[scoped simp] theorem sphereConjugation_symm : sphereConjugation.symm = sphereConjugation := by
  ext p
  apply sphereConjugation.injective
  simp

theorem sphereChart_conjugation {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (p : OnePoint ℂ) :
    e (sphereConjugation p) = conj (e p) := by
  simp only [RS.P1.atlas_eq, mem_insert_iff, mem_singleton_iff] at he
  rcases he with rfl | rfl <;> induction p using OnePoint.rec <;> simp

theorem sphereChart_symm_conjugation {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (z : ℂ) :
    e.symm (conj z) = sphereConjugation (e.symm z) := by
  simp only [RS.P1.atlas_eq, mem_insert_iff, mem_singleton_iff] at he
  rcases he with rfl | rfl
  · simp
  · by_cases hz : z = 0
    · simp [hz]
    · simp [RS.P1.invChart_symm_apply, RS.P1.inversion_coe hz,
        RS.P1.inversion_coe ((map_ne_zero conj).2 hz)]

theorem sphereChart_source_conjugation {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (p : OnePoint ℂ) :
    sphereConjugation p ∈ e.source ↔ p ∈ e.source := by
  simp only [RS.P1.atlas_eq, mem_insert_iff, mem_singleton_iff] at he
  rcases he with rfl | rfl <;> induction p using OnePoint.rec <;> simp

theorem analyticAt_conjugation {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) (conj z) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hh : ∀ᶠ w in 𝓝 (conj z), AnalyticAt ℂ f (conj w) := by
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
      simpa only [starRingEnd_self_apply] using Complex.continuous_conj.tendsto (conj z)
    exact ht.eventually hf.eventually_analyticAt
  filter_upwards [hh] with w hw
  convert! hw.differentiableAt.conj_conj using 1
  simp only [starRingEnd_self_apply]

/-- Conjugating both source and target preserves holomorphic sphere maps. -/
theorem contMDiff_sphere_conjugate {F : OnePoint ℂ → OnePoint ℂ}
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ F ∘ sphereConjugation) := by
  intro p
  let c := chartAt ℂ p
  let e := chartAt ℂ (F (sphereConjugation p))
  have hc : c ∈ atlas ℂ (OnePoint ℂ) := chart_mem_atlas _ _
  have he : e ∈ atlas ℂ (OnePoint ℂ) := chart_mem_atlas _ _
  have hcp : p ∈ c.source := mem_chart_source _ _
  have hcp' : sphereConjugation p ∈ c.source :=
    (sphereChart_source_conjugation hc p).2 hcp
  have hep : F (sphereConjugation p) ∈ e.source := mem_chart_source _ _
  have hep' : sphereConjugation (F (sphereConjugation p)) ∈ e.source :=
    (sphereChart_source_conjugation he _).2 hep
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
    (IsManifold.subset_maximalAtlas he) hcp hep').mpr
  refine ⟨sphereConjugation.continuous.continuousAt.comp
    (hF.continuous.continuousAt.comp sphereConjugation.continuous.continuousAt), ?_⟩
  have hh := analyticAt_conjugation (analyticAt_in_charts hF hc he hcp' hep)
  have heq : (fun z => e (sphereConjugation (F (sphereConjugation (c.symm z))))) =
      (fun w => conj (e (F (c.symm (conj w))))) := by
    funext w
    rw [sphereChart_conjugation he, sphereChart_symm_conjugation hc]
  rw [sphereChart_conjugation hc, starRingEnd_self_apply] at hh
  have hd : ContDiffAt ℂ ω (fun z => e (sphereConjugation (F (sphereConjugation (c.symm z)))))
      (c p) := by
    rw [heq]
    exact hh.contDiffAt
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, contDiffWithinAt_univ, Function.comp_def, id_eq] using hd

end Submission.Obl.SphereFlow__surface_rounding.Complex
