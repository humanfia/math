import Submission.P2M.Sol_9659b3fe4b77436e858b57b6e96bfc25
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_compatible_normalization_homeomorph_lift {M N X Y : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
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
    (hrel : ∀ x, f (π x).1 = g (π x).2)
    (S : {p : M × N // f p.1 = g p.2} ≃ₜ {p : M × N // f p.1 = g p.2})
    (hS : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun x => (S ⟨π x, hrel x⟩).val))
    (hSi : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun x => (S.symm ⟨π x, hrel x⟩).val)) :
    ∃ e : X ≃ₜ X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧
      (∀ x, π (e x) = (S ⟨π x, hrel x⟩).val) ∧
      (∀ x, π (e.symm x) = (S.symm ⟨π x, hrel x⟩).val) ∧
      ∀ k : X → X, Continuous k →
        (∀ x, π (k x) = (S ⟨π x, hrel x⟩).val) → k = e := by
  first
    | (revert M N X Y f g hfn hgn π hπ hproper hfinite hlocal hsep hrange hrel S hS hSi; exact @_root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution)
    | (revert M N X Y f g hfn hgn π hπ hproper hfinite hlocal hsep hrange hrel S hS hSi; exact no_implicit_lambda% _root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution)
    | (revert M N X Y f g hfn hgn π hπ hproper hfinite hlocal hsep hrange hrel S hS hSi; exact _root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution)
    | (apply _root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution <;> assumption)
    | exact _root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution
    | (intros; apply _root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution <;> assumption)
