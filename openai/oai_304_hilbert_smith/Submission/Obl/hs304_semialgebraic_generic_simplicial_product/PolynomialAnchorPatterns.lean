import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.AnchorPatternTopology
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ProjectionTestsPullback

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

/-- A finite test set controls all anchor collisions and whole-band
selection after arbitrary preconnected continuous pullback. -/
def ControlsAnchorBandPatterns
    {ι I : Type} [Fintype ι] [Fintype I]
    (P : I → Polynomial (MvPolynomial ι ℝ)) (Q : Polynomial (MvPolynomial ι ℝ))
    (H : Finset (MvPolynomial ι ℝ)) : Prop :=
      ∀ {B A K : Type} [TopologicalSpace B] [PreconnectedSpace B]
        (u : B → (ι → ℝ)), Continuous u →
        (∀ p ∈ H, (∀ b, MvPolynomial.eval (u b) p = 0) ∨
          (∀ b, MvPolynomial.eval (u b) p ≠ 0)) →
        (a : A → C(B, ℝ)) →
        (∀ b, Q.map (MvPolynomial.eval (u b)) ≠ 0) →
        (∀ i b, Polynomial.eval₂ (MvPolynomial.eval (u b)) (a i b) Q = 0) →
        (S : K → Set (B × ℝ)) →
        (∀ k z w,
          (∀ i, (0 < Polynomial.eval₂ (MvPolynomial.eval (u z.1)) z.2 (P i) ↔
            0 < Polynomial.eval₂ (MvPolynomial.eval (u w.1)) w.2 (P i))) →
          (z ∈ S k ↔ w ∈ S k)) →
        (b₀ : B) →
        (∀ i j b c, a i b = a j b ↔ a i c = a j c) ∧
          ∀ k i j b c,
            b ∈ fullBandSupport (a i) (a j) (S k) ↔
              c ∈ fullBandSupport (a i) (a j) (S k)

/-- Finite polynomial zero tests control BOTH anchor collisions and entire
closed-band selection on every preconnected pullback cell. The anchor list
may have repetitions and need not list all roots of its annihilator. -/
theorem exists_finite_tests_anchor_collisions_and_band_support
    {ι I : Type} [Fintype ι] [Fintype I]
    (P : I → Polynomial (MvPolynomial ι ℝ)) (Q : Polynomial (MvPolynomial ι ℝ)) :
    ∃ H : Finset (MvPolynomial ι ℝ), ControlsAnchorBandPatterns P Q H := by
  let R : Option I → Polynomial (MvPolynomial ι ℝ) := fun i => i.elim Q P
  obtain ⟨H, hH⟩ := exists_finite_polynomial_family_root_tests_pullback R
  refine ⟨H, ?_⟩
  intro B A K _ _ u hu hstatus a hQ ha S hS b₀
  obtain ⟨n, r, J, hr, hzero⟩ := hH u hu hstatus
  have hQnotzero : ¬ ∀ b (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval (u b)) t Q = 0 := by
    intro hz
    apply hQ b₀
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_map, Polynomial.eval_zero] using hz b₀ t
  have hQroots : ∀ b (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval (u b)) t Q = 0 ↔
      ∃ j ∈ J none, t = r j b := (hzero none).resolve_left hQnotzero
  have hchoice (i : A) (b : B) : ∃ j, a i b = r j b := by
    obtain ⟨j, _, hj⟩ := (hQroots b (a i b)).mp (ha i b)
    exact ⟨j, hj⟩
  let g : Option I → B × ℝ → ℝ := fun i z =>
    Polynomial.eval₂ (MvPolynomial.eval (u z.1)) z.2 (R i)
  have hg (i : Option I) : Continuous (g i) :=
    (contDiff_polynomial_family (R i) 0).continuous.comp
      ((hu.comp continuous_fst).prodMk continuous_snd)
  exact anchor_collisions_and_band_support_constant_of_zero_sections n r hr g hg J hzero
    a hchoice S (fun k z w hz => hS k z w (fun i => hz (some i))) b₀

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
