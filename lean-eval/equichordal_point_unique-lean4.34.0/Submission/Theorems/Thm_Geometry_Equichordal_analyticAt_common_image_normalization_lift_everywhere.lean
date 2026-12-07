import Submission.P2M.Sol_cb5dbd96fb7543afb83dab423d00b17b
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Set Filter Topology

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_common_image_normalization_lift_everywhere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → E) (x y : ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (hxy : f x = g y) (himage : Filter.map f (𝓝 x) = Filter.map g (𝓝 y))
    (U₀ V₀ : Set ℂ) (hU₀ : U₀ ∈ 𝓝 x) (hV₀ : V₀ ∈ 𝓝 y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      let d := m.gcd n
      let R : Set ℂ := {ζ | ζ ^ d = 1}
      R.Finite ∧ R.ncard = d ∧
        ∃ (U V : Set ℂ) (Ω : Set (R × ℂ)) (param : R × ℂ → ℂ × ℂ),
          IsOpen U ∧ x ∈ U ∧ U ⊆ U₀ ∧ IsOpen V ∧ y ∈ V ∧ V ⊆ V₀ ∧
          IsOpen Ω ∧
          (∀ ζ : R, (ζ, 0) ∈ Ω ∧ param (ζ, 0) = (x, y)) ∧
          (∀ ζ : R, AnalyticOnNhd ℂ (fun t : ℂ => param (ζ, t)) {t | (ζ, t) ∈ Ω}) ∧
          (∀ ζ : R, InjOn (fun t : ℂ => param (ζ, t)) {t | (ζ, t) ∈ Ω}) ∧
          (∀ ζ : R,
            analyticOrderAt (fun t : ℂ => (param (ζ, t)).1 - x) 0 = (n / d : ℕ) ∧
            analyticOrderAt (fun t : ℂ => (param (ζ, t)).2 - y) 0 = (m / d : ℕ)) ∧
          (∀ (q : ℂ → ℂ × ℂ) (a : ℂ), AnalyticAt ℂ q a → (q a).1 ∈ U → (q a).2 ∈ V →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃ (ζ : R) (t : ℂ → ℂ), AnalyticAt ℂ t a ∧ (ζ, t a) ∈ Ω ∧
              (∀ᶠ z in 𝓝 a, (ζ, t z) ∈ Ω ∧ q z = param (ζ, t z)) ∧
              ((¬ ∀ᶠ z in 𝓝 a, q z = (x, y)) →
                ∀ k : ℂ → R × ℂ, ContinuousAt k a → k a ∈ Ω →
                  (∀ᶠ z in 𝓝 a, q z = param (k z)) →
                    ∀ᶠ z in 𝓝 a, k z = (ζ, t z))) ∧
          let S : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2}
          ∃ hmap : MapsTo param Ω S,
            let N : Ω → S := hmap.restrict param Ω S
            IsProperMap N ∧ Function.Surjective N ∧
              (∀ p : S, (N ⁻¹' {p}).Finite ∧
                (N ⁻¹' {p}).ncard = if p.val = (x, y) then d else 1) := by
  first
    | (revert E f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀; exact @_root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution)
    | (revert E f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀; exact no_implicit_lambda% _root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution)
    | (revert E f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀; exact _root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution)
    | (apply _root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution <;> assumption)
    | exact _root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution
    | (intros; apply _root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution <;> assumption)
