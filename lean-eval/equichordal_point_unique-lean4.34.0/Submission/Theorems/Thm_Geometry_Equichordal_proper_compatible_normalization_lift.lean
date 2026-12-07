import Submission.P2M.Sol_34bccde95cc0475ca73ee286adc5a609
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_compatible_normalization_lift {M N X Z Y : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) ω Z]
    (f : M → Y) (g : N → Y)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → M × N)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π)
    (hfinite : ∀ p : M × N, (π ⁻¹' {p}).Finite)
    (hlocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn π W)
    (hsep : Function.Injective (pointedImageGerm π))
    (hrange : range π = {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)})
    (F : Z → M × N)
    (hF : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω F)
    (hFn : ∀ z, ¬ ∀ᶠ w in 𝓝 z, F w = F z)
    (hrel : ∀ z, f (F z).1 = g (F z).2) :
    ∃ r : Z → X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧ IsOpenMap r ∧ π ∘ r = F ∧
      (∀ z, pointedImageGerm π (r z) = pointedImageGerm F z) ∧
      (∀ k : Z → X, (∀ z, pointedImageGerm π (k z) = pointedImageGerm F z) → k = r) ∧
      ∀ k : Z → X, Continuous k → π ∘ k = F → k = r := by
  first
    | (revert M N X Z Y f g hfn hgn π hπ hproper hfinite hlocal hsep hrange F hF hFn hrel; exact @_root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution)
    | (revert M N X Z Y f g hfn hgn π hπ hproper hfinite hlocal hsep hrange F hF hFn hrel; exact no_implicit_lambda% _root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution)
    | (revert M N X Z Y f g hfn hgn π hπ hproper hfinite hlocal hsep hrange F hF hFn hrel; exact _root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution)
    | (apply _root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution <;> assumption)
    | exact _root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution
    | (intros; apply _root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution <;> assumption)
