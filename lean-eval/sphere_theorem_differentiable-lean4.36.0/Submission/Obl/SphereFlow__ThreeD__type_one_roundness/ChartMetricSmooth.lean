import Mathlib
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartMetricDef

/-!
# Smoothness of the coordinate expression of a smooth Riemannian metric

If `g` is a smooth Riemannian metric on `M` (smoothness expressed as in the hypothesis `hg`), then
for every `p : M`, the map `u ↦ chartMetric g p u` is `C^∞` on the target of the extended chart
at `p`.

Proof: let `e` be the trivialization of the tangent bundle at `p`. For `v : E`, the local section
`x ↦ e.symmL ℝ x v` is smooth on `(chartAt H p).source` (its trivialization is constant). By
`ContMDiffOn.inner_bundle` (with the Riemannian bundle structure given by `g`), the function
`x ↦ g x (e.symmL ℝ x v) (e.symmL ℝ x w)` is smooth there; composing with the inverse chart gives
`fun u ↦ chartMetric g p u v w`, since `e.symmL ℝ x` is the derivative of the inverse chart at
`extChartAt I p x` (`TangentBundle.symmL_trivializationAt`). In finite dimension, smoothness of all
the applications gives smoothness of the bilinear-form-valued map (`contDiffOn_clm_apply`).
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace ChartMetric

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

set_option linter.unusedSectionVars false in
/-- The coordinate expression of a smooth Riemannian metric is smooth on the chart target. -/
theorem chartMetric_contDiffOn (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))) (p : M) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartMetric g p) (extChartAt I p).target := by
  -- the Riemannian bundle structure on the tangent bundle given by `g`, which is smooth by `hg`
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have _ : IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E
      (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, hg, fun _ _ _ => rfl⟩⟩
  have hbs : (trivializationAt E (TangentSpace I : M → Type _) p).baseSet = (chartAt H p).source :=
    TangentBundle.trivializationAt_baseSet p
  -- smoothness of the local frame sections `x ↦ e.symmL ℝ x v`
  have hsec : ∀ v : E, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' E x
        ((trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ x v))
      (chartAt H p).source := by
    intro v
    rw [← hbs, Trivialization.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := v)).congr ?_
    intro x hx
    rw [Trivialization.symmL_apply _ hx, Trivialization.apply_mk_symm _ hx]
  -- smoothness of the metric evaluated on the local frame
  have hinner : ∀ v w : E, ContMDiffOn I 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => g.inner x
        ((trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ x w))
      (chartAt H p).source := by
    intro v w
    exact ContMDiffOn.inner_bundle (b := fun x : M => x)
      (v := fun x : M => (trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ x v)
      (w := fun x : M => (trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ x w)
      (hsec v) (hsec w)
  have hmaps : ∀ u ∈ (extChartAt I p).target, (extChartAt I p).symm u ∈ (chartAt H p).source := by
    intro u hu
    have := (extChartAt I p).map_target hu
    rwa [extChartAt_source] at this
  -- composing with the inverse chart
  have hcomp : ∀ v w : E, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u => g.inner ((extChartAt I p).symm u)
        ((trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ ((extChartAt I p).symm u) v)
        ((trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ ((extChartAt I p).symm u) w))
      (extChartAt I p).target := by
    intro v w
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hinner v w).comp (contMDiffOn_extChartAt_symm p) hmaps
  -- the derivative of the inverse chart is the inverse trivialization
  have hD : ∀ u ∈ (extChartAt I p).target, chartDeriv (I := I) p u =
      (trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ ((extChartAt I p).symm u) := by
    intro u hu
    rw [TangentBundle.symmL_trivializationAt (hmaps u hu), (extChartAt I p).right_inv hu]
    rfl
  -- finite dimension: smoothness of all applications suffices
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  refine (hcomp v w).congr ?_
  intro u hu
  rw [chartMetric_apply, hD u hu]
  rfl

end ChartMetric
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
