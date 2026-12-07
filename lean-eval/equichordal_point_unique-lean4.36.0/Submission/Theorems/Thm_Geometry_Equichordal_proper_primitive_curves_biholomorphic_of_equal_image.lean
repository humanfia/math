import Submission.P2M.Sol_5bdc28f3622c4e9e87e6028009ca79d2
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_primitive_curves_biholomorphic_of_equal_image {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (f : X → M) (p : Y → M)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hproperF : IsProperMap f) (hproperP : IsProperMap p)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hpn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hfinj : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U)
    (hpinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn p V)
    (hsepF : Injective (pointedImageGerm f))
    (hsepP : Injective (pointedImageGerm p))
    (hrange : range f = range p) :
    ∃ e : X ≃ₜ Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧ p ∘ e = f ∧
      (∀ x, pointedImageGerm p (e x) = pointedImageGerm f x) ∧
      ∀ k : X → Y, Continuous k → p ∘ k = f → k = e := by
  first
    | (revert X Y M E f p hf hp hproperF hproperP hfn hpn hfinj hpinj hsepF hsepP hrange; exact @_root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution)
    | (revert X Y M E f p hf hp hproperF hproperP hfn hpn hfinj hpinj hsepF hsepP hrange; exact no_implicit_lambda% _root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution)
    | (revert X Y M E f p hf hp hproperF hproperP hfn hpn hfinj hpinj hsepF hsepP hrange; exact _root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution)
    | (apply _root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution <;> assumption)
    | exact _root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution
    | (intros; apply _root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution <;> assumption)
