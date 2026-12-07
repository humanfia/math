import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

/-- A first-derivative estimate using only compactness and local curves.
In the geometric application, the space is the orthonormal frame bundle,
and the curves have horizontal velocity at zero. -/
theorem compact_derivative_upper_bound
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f f₁ f₂ : K → ℝ) (a b r : ℝ) (hr : 0 < r)
    (hf : Continuous f) (hf₁ : Continuous f₁)
    (hcurve : ∀ x : K, ∃ c : ℝ → K, c 0 = x ∧
      HasDerivAt (fun t => f (c t)) (f₁ x) 0 ∧
      HasDerivAt (fun t => f₁ (c t)) (f₂ x) 0)
    (hbound : ∀ x, |f x| ≤ a) (hsecond : ∀ x, |f₂ x| ≤ b) :
    ∀ x, f₁ x ≤ b / r + 2 * r * a := by
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set K).Nonempty)
    (hf₁.sub (hf.const_mul r)).continuousOn
  obtain ⟨c, hc, hd, hd₁⟩ := hcurve z
  have hmax : IsLocalMax (fun t => f₁ (c t) - r * f (c t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f₁ (c t) - r * f (c t) ≤ f₁ (c 0) - r * f (c 0)
    rw [hc]
    exact hz (Set.mem_univ (c t))
  have hder : f₂ z - r * f₁ z = 0 :=
    (hd₁.sub (hd.const_mul r)).deriv.symm.trans hmax.deriv_eq_zero
  have hfirst : f₁ z ≤ b / r := (le_div_iff₀ hr).mpr (by
    have hb := (abs_le.mp (hsecond z)).2
    nlinarith)
  intro x
  have hfx := (abs_le.mp (hbound x)).2
  have hfz := (abs_le.mp (hbound z)).1
  have hmx := hz (Set.mem_univ x)
  change f₁ x - r * f x ≤ f₁ z - r * f z at hmx
  nlinarith

/-- Compact interpolation: a small amplitude and bounded second derivative
force a small first derivative, without any global curve existence theorem. -/
theorem compact_derivative_bound
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f f₁ f₂ : K → ℝ) (a b r : ℝ) (hr : 0 < r)
    (hf : Continuous f) (hf₁ : Continuous f₁)
    (hcurve : ∀ x : K, ∃ c : ℝ → K, c 0 = x ∧
      HasDerivAt (fun t => f (c t)) (f₁ x) 0 ∧
      HasDerivAt (fun t => f₁ (c t)) (f₂ x) 0)
    (hbound : ∀ x, |f x| ≤ a) (hsecond : ∀ x, |f₂ x| ≤ b) :
    ∀ x, |f₁ x| ≤ b / r + 2 * r * a := by
  have hu := compact_derivative_upper_bound f f₁ f₂ a b r hr hf hf₁ hcurve hbound hsecond
  have hl := compact_derivative_upper_bound (fun x => -f x) (fun x => -f₁ x)
    (fun x => -f₂ x) a b r hr hf.neg hf₁.neg (by
      intro x
      obtain ⟨c, hc, hd, hd₁⟩ := hcurve x
      exact ⟨c, hc, hd.neg, hd₁.neg⟩)
    (fun x => by simpa only [abs_neg] using hbound x)
    (fun x => by simpa only [abs_neg] using hsecond x)
  intro x
  exact abs_le.mpr ⟨by linarith [hl x], hu x⟩

/-- The modulus in compact interpolation depends only on the second-derivative bound. -/
theorem compact_derivative_small (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K],
      ∀ f f₁ f₂ : K → ℝ, Continuous f → Continuous f₁ →
      (∀ x : K, ∃ c : ℝ → K, c 0 = x ∧
        HasDerivAt (fun t => f (c t)) (f₁ x) 0 ∧
        HasDerivAt (fun t => f₁ (c t)) (f₂ x) 0) →
      (∀ x, |f x| ≤ a) → (∀ x, |f₂ x| ≤ b) → ∀ x, |f₁ x| ≤ δ := by
  let r := 2 * (b + 1) / δ
  have hr : 0 < r := div_pos (by positivity) hδ
  refine ⟨δ / (4 * r), by positivity, ?_⟩
  intro K _ _ _ f f₁ f₂ hf hf₁ hc ha hb₂ x
  have hh := compact_derivative_bound f f₁ f₂ (δ / (4 * r)) b r hr hf hf₁ hc ha hb₂ x
  have he : 2 * r * (δ / (4 * r)) = δ / 2 := by field_simp; ring
  have hbr : b / r ≤ δ / 2 := by
    apply (div_le_iff₀ hr).mpr
    have hrδ : r * δ = 2 * (b + 1) := by dsimp [r]; field_simp
    nlinarith
  rw [he] at hh
  linarith

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
