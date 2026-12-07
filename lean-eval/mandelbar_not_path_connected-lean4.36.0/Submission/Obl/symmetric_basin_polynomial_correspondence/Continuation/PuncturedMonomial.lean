import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PuncturedValence
import Submission.Obl.tantibar_return_no_laurent_semiconjugacy

open Set Filter Topology Function

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Uniform finite valence makes both ends of the punctured plane meromorphic. -/
theorem punctured_finite_valence_meromorphic_ends {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hne : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ f s ≠ f t) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ),
      (∀ x ∈ s, x ≠ 0 ∧ f x = y) → s.card ≤ N) :
    MeromorphicAt f 0 ∧ MeromorphicAt (fun w : ℂ => f w⁻¹) 0 := by
  have hfa : AnalyticOnNhd ℂ f ({0}ᶜ : Set ℂ) :=
    hf.analyticOnNhd isClosed_singleton.isOpen_compl
  have hconn : IsPreconnected ({0}ᶜ : Set ℂ) := by
    rw [← Complex.range_exp]
    exact isPreconnected_range Complex.continuous_exp
  have hfo : ∀ W : Set ℂ, W ⊆ {0}ᶜ → IsOpen W → IsOpen (f '' W) := by
    rcases hfa.is_constant_or_isOpen hconn with ⟨a, ha⟩ | ho
    · obtain ⟨s, t, hs, ht, hst⟩ := hne
      exact (hst (by rw [ha s hs, ha t ht])).elim
    · exact ho
  obtain ⟨a, ε, hε, he0, heInf⟩ := punctured_open_finite_valence_avoids_disk hfo hN
  have hd0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hfa w hw).differentiableAt
  refine ⟨meromorphicAt_of_eventually_avoids_disk hd0 hε he0, ?_⟩
  have hi : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  apply meromorphicAt_of_eventually_avoids_disk (f := fun w : ℂ => f w⁻¹) _ hε (hi.eventually heInf)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact ((hfa _ (inv_ne_zero hw)).differentiableAt).comp w (differentiableAt_inv hw)

/-- Meromorphicity at both ends makes a holomorphic function on the
punctured plane a Laurent polynomial. -/
theorem punctured_meromorphic_ends_laurent {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (h0 : MeromorphicAt f 0) (hInf : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∃ (H : Polynomial ℂ) (m : ℕ), ∀ w : ℂ, w ≠ 0 → f w = H.eval w / w ^ m := by
  obtain ⟨m, hm⟩ := h0
  let g : ℂ → ℂ := fun w => w ^ m * f w
  have hg : Differentiable ℂ g := by
    intro w
    by_cases hw : w = 0
    · subst w
      simpa only [g, sub_zero, smul_eq_mul] using hm.differentiableAt
    · exact ((differentiableAt_id.pow m).mul
        (hf.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds hw)))
  have hgm : MeromorphicAt (fun w : ℂ => g w⁻¹) 0 := by
    exact ((MeromorphicAt.id (0 : ℂ)).inv.pow m).fun_mul hInf
  obtain ⟨H, hH⟩ := entire_meromorphic_at_infinity_polynomial hg hgm
  refine ⟨H, m, fun w hw => ?_⟩
  rw [← hH w]
  dsimp only [g]
  field_simp

/-- A finite-valent holomorphic self-map of the punctured plane is a monomial. -/
theorem punctured_finite_valence_monomial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ)) (hf0 : ∀ w : ℂ, w ≠ 0 → f w ≠ 0)
    (hne : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ f s ≠ f t) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ),
      (∀ x ∈ s, x ≠ 0 ∧ f x = y) → s.card ≤ N) :
    ∃ (a : ℂ) (k : ℤ), a ≠ 0 ∧ k ≠ 0 ∧ ∀ w : ℂ, w ≠ 0 → f w = a * w ^ k := by
  obtain ⟨hm0, hmInf⟩ := punctured_finite_valence_meromorphic_ends hf hne hN
  obtain ⟨H, m, hH⟩ := punctured_meromorphic_ends_laurent hf hm0 hmInf
  have hHroot : ∀ w : ℂ, w ≠ 0 → H.eval w ≠ 0 := by
    intro w hw he
    apply hf0 w hw
    rw [hH w hw, he, zero_div]
  obtain ⟨a, j, ha, hmono⟩ :=
    Submission.Obl.tantibar_return_no_laurent_semiconjugacy.eq_C_mul_X_pow_of_no_nonzero_root H hHroot
  have hform (w : ℂ) (hw : w ≠ 0) : f w = a * w ^ ((j : ℤ) - (m : ℤ)) := by
    rw [hH w hw, hmono, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, zpow_sub₀ hw, zpow_natCast, zpow_natCast]
    ring
  refine ⟨a, (j : ℤ) - (m : ℤ), ha, ?_, hform⟩
  intro hk
  obtain ⟨s, t, hs, ht, hst⟩ := hne
  apply hst
  rw [hform s hs, hform t ht, hk]
  simp

/-- The fixed-point multiplier of a monomial is its integer exponent.
A finite-valent self-map of the punctured plane with multiplier one is
therefore the identity. -/
theorem punctured_finite_valence_eq_id_of_parabolic {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ)) (hf0 : ∀ w : ℂ, w ≠ 0 → f w ≠ 0)
    (hne : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ f s ≠ f t) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ),
      (∀ x ∈ s, x ≠ 0 ∧ f x = y) → s.card ≤ N)
    (hz : z ≠ 0) (hfix : f z = z) (hder : deriv f z = 1) :
    ∀ w : ℂ, w ≠ 0 → f w = w := by
  obtain ⟨a, k, ha, _, hform⟩ := punctured_finite_valence_monomial hf hf0 hne hN
  have he : f =ᶠ[𝓝 z] (fun w => a * w ^ k) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact hform w hw
  have hder' : deriv f z = a * ((k : ℂ) * z ^ (k - 1)) := by
    rw [he.deriv_eq]
    exact ((hasDerivAt_zpow k z (Or.inl hz)).const_mul a).deriv
  have hfix' : a * z ^ k = z := by rw [← hform z hz, hfix]
  have hmult : a * ((k : ℂ) * z ^ (k - 1)) = (k : ℂ) := by
    rw [zpow_sub₀ hz, zpow_one]
    calc a * ((k : ℂ) * (z ^ k / z)) = (k : ℂ) * (a * z ^ k) / z := by ring
      _ = (k : ℂ) := by rw [hfix']; field_simp
  have hkC : (k : ℂ) = 1 := by rw [← hmult, ← hder', hder]
  have hk : k = 1 := by exact_mod_cast hkC
  have ha1 : a = 1 := by
    rw [hk, zpow_one] at hfix'
    exact (mul_eq_right₀ hz).mp hfix'
  intro w hw
  rw [hform w hw, hk, ha1, zpow_one, one_mul]

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
