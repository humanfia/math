import Submission.P2M.Sol_b930359806884783b3859f056e06d929
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_reflected_compatible_normalization_reversal {M X Y : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : M → Y) (J : Y → Y) (hJ : Involutive J)
    (hfn : ∀ a, ¬ ∀ᶠ b in 𝓝 a, f b = f a)
    (π : X → M × M)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π) (hfinite : ∀ y, (π ⁻¹' {y}).Finite)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, InjOn π U)
    (hsep : Injective (pointedImageGerm π))
    (hrange : range π = {p : M × M | f p.1 = J (f p.2) ∧
      map f (𝓝 p.1) = map (J ∘ f) (𝓝 p.2)}) :
    ∃ R : X ≃ₜ X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R.symm ∧
      Involutive R ∧ (∀ x, π (R x) = (π x).swap) ∧
      ∀ k : X → X, Continuous k → (∀ x, π (k x) = (π x).swap) → k = R := by
  first
    | (revert M X Y f J hJ hfn π hπ hproper hfinite hlocal hsep hrange; exact @_root_.P2M_Sol_b930359806884783b3859f056e06d929.solution)
    | (revert M X Y f J hJ hfn π hπ hproper hfinite hlocal hsep hrange; exact no_implicit_lambda% _root_.P2M_Sol_b930359806884783b3859f056e06d929.solution)
    | (revert M X Y f J hJ hfn π hπ hproper hfinite hlocal hsep hrange; exact _root_.P2M_Sol_b930359806884783b3859f056e06d929.solution)
    | (apply _root_.P2M_Sol_b930359806884783b3859f056e06d929.solution <;> assumption)
    | exact _root_.P2M_Sol_b930359806884783b3859f056e06d929.solution
    | (intros; apply _root_.P2M_Sol_b930359806884783b3859f056e06d929.solution <;> assumption)
