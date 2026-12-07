import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.CircleLift
import Submission.Obl.parabolic_basin_covering_of_jordan.ParabolicCoordinate

open Set Filter Topology Function

namespace Submission.Obl.parabolic_basin_covering_of_jordan

/-- A polynomial is locally injective at a noncritical point. -/
lemma polynomial_locally_injective {p : Polynomial ℂ} {w : ℂ}
    (hd : p.derivative.eval w ≠ 0) : ∃ s ∈ 𝓝 w, InjOn p.eval s := by
  have hinv := (p.hasStrictDerivAt w).eventually_left_inverse hd
  refine ⟨_, hinv, ?_⟩
  intro a ha b hb hab
  exact ha.symm.trans ((congrArg _ hab).trans hb)

/-- A simple parabolic fixed point is isolated among the fixed points. -/
lemma parabolic_isolated_fixed {p : Polynomial ℂ} {z : ℂ}
    (hfix : p.eval z = z) (hd : p.derivative.eval z = 1)
    (hd2 : p.derivative.derivative.eval z ≠ 0) :
    ∀ᶠ w in 𝓝 z, w ≠ z → p.eval w ≠ w := by
  obtain ⟨R, hRz, hR⟩ := parabolic_polynomial_factor hfix hd hd2
  filter_upwards [(R.continuous.tendsto z).eventually_ne hRz] with w hw hwz
  rw [hR w]
  exact fun he => mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hwz)) hw (add_eq_left.mp he)

/-- Start a nonstationary arc inside any neighborhood of an isolated fixed point. -/
lemma exists_nonstationary_arc {G : ℂ → ℂ} {γ : Circle → ℂ}
    (hγ : Continuous γ) (hi : Injective γ) {t₀ : ℝ}
    (hiso : ∀ᶠ w in 𝓝 (γ (Circle.exp t₀)), w ≠ γ (Circle.exp t₀) → G w ≠ w)
    {V : Set ℂ} (hV : V ∈ 𝓝 (γ (Circle.exp t₀))) :
    ∃ t₁ : ℝ, t₀ < t₁ ∧ MapsTo (γ ∘ Circle.exp) (Icc t₀ t₁) V ∧
      G (γ (Circle.exp t₁)) ≠ γ (Circle.exp t₁) := by
  let P : ℝ → ℂ := γ ∘ Circle.exp
  have hP : Continuous P := hγ.comp Circle.exp.continuous
  obtain ⟨s, hs, hsi⟩ := circle_exp_locally_injective t₀
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ s ∧ P t ∈ V ∧ (P t ≠ P t₀ → G (P t) ≠ P t) :=
    by
      filter_upwards [hs, hP.continuousAt.preimage_mem_nhds hV,
        (hP.tendsto t₀).eventually hiso] with t hts htV htn
      exact ⟨hts, htV, htn⟩
  obtain ⟨l, u, ht₀, hsub⟩ := hev.exists_Ioo_subset
  let t₁ : ℝ := (t₀ + u) / 2
  have ht₁ : t₀ < t₁ := by dsimp [t₁]; linarith [ht₀.2]
  have ht₁u : t₁ < u := by dsimp [t₁]; linarith [ht₀.2]
  have hmem : Icc t₀ t₁ ⊆ Ioo l u := fun t ht =>
    ⟨ht₀.1.trans_le ht.1, ht.2.trans_lt ht₁u⟩
  refine ⟨t₁, ht₁, fun t ht => (hsub (hmem ht)).2.1, ?_⟩
  apply (hsub ⟨ht₀.1.trans ht₁, ht₁u⟩).2.2
  intro he
  have he' : t₁ = t₀ := hsi (hsub ⟨ht₀.1.trans ht₁, ht₁u⟩).1 (hsub ht₀).1 (hi he)
  exact ht₁.ne he'.symm

end Submission.Obl.parabolic_basin_covering_of_jordan
