import Submission.P2M.Context_2b3993754922487499dc2e908301ac57
import Submission.Theorems.Thm_Geometry_Equichordal_proper_primitive_curve_exists_unique_continuous_lift
                                                                                             

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_5bdc28f3622c4e9e87e6028009ca79d2.solution {X Y M E : Type*}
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
  obtain ⟨q, hq, _, hqf, hqg, _, hqu⟩ :=
    proper_primitive_curve_exists_unique_continuous_lift f p hf hp hproperP
      hfn hpn hpinj hsepP hrange.subset
  obtain ⟨r, hr, _, _, hrg, _, _⟩ :=
    proper_primitive_curve_exists_unique_continuous_lift p f hp hf hproperF
      hpn hfn hfinj hsepF hrange.symm.subset
  have hleft : LeftInverse r q := fun x => hsepF ((hrg (q x)).trans (hqg x))
  have hright : RightInverse r q := fun y => hsepP ((hqg (r y)).trans (hrg y))
  let e : X ≃ₜ Y := {
    toEquiv := { toFun := q, invFun := r, left_inv := hleft, right_inv := hright }
    continuous_toFun := hq.continuous
    continuous_invFun := hr.continuous }
  exact ⟨e, hq, hr, hqf, hqg, hqu⟩

