import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section

set_option linter.unusedVariables false

/-!
# `Submission.analytic_graph_irreducible_invariant_curve`

Extraction of an irreducible invariant curve from an algebraic graph.

* The bivariate polynomials vanishing on the graph `{(w, e w) : w ∈ S}` of an analytic `e` form a
  prime ideal (`graphIdeal_isPrime`), because analytic functions on a connected open set form a
  domain. As `ℂ[X][Y]` is a UFD and `R` is a nonzero element of that ideal, it contains a prime
  `R₀`; its `Y`-degree is positive because `S` is infinite.
* `R₀(F(X), G(Y))` vanishes on the infinite part of the graph over `U`. An irreducible `R₀` of
  positive `Y`-degree divides every polynomial vanishing at infinitely many of its zeros with
  distinct `X`-coordinates (`dvd_of_infinite_common_zeros`: Gauss's lemma, then a Bézout identity
  in `ℂ(X)[Y]` with cleared denominators), which gives the invariance.
-/

namespace Submission.Obl.analytic_graph_irreducible_invariant_curve

open Polynomial Filter Topology

/-- The function `w ↦ p(w, e w)` is analytic wherever `e` is. -/
theorem analyticAt_evalEval {e : ℂ → ℂ} {w : ℂ} (he : AnalyticAt ℂ e w)
    (p : Polynomial (Polynomial ℂ)) : AnalyticAt ℂ (fun z => p.evalEval z (e z)) w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h1 : AnalyticAt ℂ (fun z => a.eval z) w := (Polynomial.differentiable a).analyticAt w
    have : (fun z => (monomial n a).evalEval z (e z)) = fun z => a.eval z * (e z) ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [this]
    exact h1.mul (he.pow n)

/-- Analytic functions on a connected open set form a domain. -/
theorem eqOn_zero_or_eqOn_zero_of_mul {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f S) (hg : AnalyticOnNhd ℂ g S)
    (hfg : ∀ w ∈ S, f w * g w = 0) : (∀ w ∈ S, f w = 0) ∨ (∀ w ∈ S, g w = 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨w₁, hw₁S, hw₁⟩, ⟨w₂, hw₂S, hw₂⟩⟩ := h
  have hev : ∀ᶠ z in 𝓝 w₁, f z ≠ 0 := (hf w₁ hw₁S).continuousAt.eventually_ne hw₁
  have hS : ∀ᶠ z in 𝓝 w₁, z ∈ S := hSo.mem_nhds hw₁S
  have hg0 : g =ᶠ[𝓝 w₁] 0 := by
    filter_upwards [hev, hS] with z hz hzS
    have := hfg z hzS
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hz
    · simpa using h
  exact hw₂ (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc hw₁S hg0 hw₂S)

/-- The ideal of bivariate polynomials vanishing on the graph of `e` over `S`. -/
def graphIdeal (S : Set ℂ) (e : ℂ → ℂ) : Ideal (Polynomial (Polynomial ℂ)) where
  carrier := {p | ∀ w ∈ S, p.evalEval w (e w) = 0}
  add_mem' := by
    intro a b ha hb w hw
    simp [ha w hw, hb w hw]
  zero_mem' := by
    intro w hw
    simp
  smul_mem' := by
    intro c p hp w hw
    simp [hp w hw]

theorem mem_graphIdeal {S : Set ℂ} {e : ℂ → ℂ} {p : Polynomial (Polynomial ℂ)} :
    p ∈ graphIdeal S e ↔ ∀ w ∈ S, p.evalEval w (e w) = 0 := Iff.rfl

/-- On a connected open set, the ideal of the graph of an analytic function is prime. -/
theorem graphIdeal_isPrime {S : Set ℂ} {e : ℂ → ℂ} (hSo : IsOpen S) (hSc : IsConnected S)
    (he : AnalyticOnNhd ℂ e S) : (graphIdeal S e).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨w, hw⟩ := hSc.nonempty
    have h1 : (1 : Polynomial (Polynomial ℂ)) ∈ graphIdeal S e := htop ▸ Submodule.mem_top
    have := h1 w hw
    simp at this
  · intro a b hab
    have hab' : ∀ w ∈ S, a.evalEval w (e w) * b.evalEval w (e w) = 0 := by
      intro w hw
      rw [← evalEval_mul]
      exact hab w hw
    exact eqOn_zero_or_eqOn_zero_of_mul hSo hSc.isPreconnected
      (fun w hw => analyticAt_evalEval (he w hw) a)
      (fun w hw => analyticAt_evalEval (he w hw) b) hab'

/-- An irreducible bivariate polynomial of positive `Y`-degree divides every polynomial that
vanishes at infinitely many of its zeros with distinct `X`-coordinates. -/
theorem dvd_of_infinite_common_zeros {R₀ H : Polynomial (Polynomial ℂ)} (hirr : Irreducible R₀)
    (hdeg : 0 < R₀.natDegree) {U : Set ℂ} (hU : U.Infinite) (v : ℂ → ℂ)
    (hR : ∀ w ∈ U, R₀.evalEval w (v w) = 0) (hH : ∀ w ∈ U, H.evalEval w (v w) = 0) :
    R₀ ∣ H := by
  have hprim : R₀.IsPrimitive := hirr.isPrimitive hdeg.ne'
  have hirrK : Irreducible (R₀.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).mp hirr
  rcases dvd_or_isCoprime _ (H.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) hirrK with h | h
  · exact hprim.dvd_of_fraction_map_dvd_fraction_map h
  · exfalso
    obtain ⟨a, b, hab⟩ := h
    obtain ⟨β, hβ, ha⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) a
    obtain ⟨γ, hγ, hb⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) b
    set a' := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) a
    set b' := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) b
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
    have key : C γ * a' * R₀ + C β * b' * H = C (β * γ) := by
      apply Polynomial.map_injective (algebraMap (Polynomial ℂ) (RatFunc ℂ))
        (IsFractionRing.injective _ _)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
      linear_combination (C (algebraMap _ (RatFunc ℂ) β) * C (algebraMap _ (RatFunc ℂ) γ)) * hab
    have hβγ : β * γ ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hβ) (nonZeroDivisors.ne_zero hγ)
    apply hβγ
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro w hw
    have := congrArg (evalEval w (v w)) key
    simp only [evalEval_add, evalEval_mul, hR w hw, hH w hw, mul_zero, add_zero,
      evalEval_C] at this
    exact this.symm

theorem main (F G : Polynomial ℂ) (S U : Set ℂ) (e : ℂ → ℂ) (R : Polynomial (Polynomial ℂ))
    (hSo : IsOpen S) (hSc : IsConnected S) (hUi : U.Infinite) (hUS : U ⊆ S)
    (hFU : ∀ w : ℂ, w ∈ U → F.eval w ∈ U) (he : AnalyticOnNhd ℂ e S)
    (hconj : ∀ w : ℂ, w ∈ U → e (F.eval w) = G.eval (e w))
    (hR0 : R ≠ 0) (hRS : ∀ w : ℂ, w ∈ S → R.evalEval w (e w) = 0) :
    ∃ R₀ : Polynomial (Polynomial ℂ), Irreducible R₀ ∧ 0 < R₀.natDegree ∧
      (∀ w : ℂ, w ∈ S → R₀.evalEval w (e w) = 0) ∧
      ∀ u v : ℂ, R₀.evalEval u v = 0 → R₀.evalEval (F.eval u) (G.eval v) = 0 := by
  have hprime := graphIdeal_isPrime hSo hSc he
  have hne : graphIdeal S e ≠ ⊥ := by
    intro hbot
    apply hR0
    have : R ∈ graphIdeal S e := hRS
    rw [hbot] at this
    exact (Submodule.mem_bot _).mp this
  obtain ⟨R₀, hR₀I, hR₀p⟩ := hprime.exists_mem_prime_of_ne_bot hne
  have hirr : Irreducible R₀ := hR₀p.irreducible
  have hSinf : S.Infinite := hUi.mono hUS
  have hdeg : 0 < R₀.natDegree := by
    by_contra hd
    have hd0 : R₀.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have h0 : R₀.coeff 0 = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply hSinf.mono
      intro w hw
      have := hR₀I w hw
      rw [hC, evalEval_C] at this
      exact this
    apply hR₀p.ne_zero
    rw [hC, h0, map_zero]
  refine ⟨R₀, hirr, hdeg, hR₀I, ?_⟩
  -- `H(X, Y) = R₀(F(X), G(Y))`
  set H : Polynomial (Polynomial ℂ) :=
    eval₂ ((C : Polynomial ℂ →+* Polynomial (Polynomial ℂ)).comp (compRingHom F)) (G.map C) R₀
    with hHdef
  have hHeval : ∀ u v : ℂ, H.evalEval u v = R₀.evalEval (F.eval u) (G.eval v) := by
    intro u v
    have h1 : (evalEvalRingHom u v).comp
        ((C : Polynomial ℂ →+* Polynomial (Polynomial ℂ)).comp (compRingHom F)) =
        evalRingHom (F.eval u) := by
      refine RingHom.ext fun r => ?_
      simp [eval_comp]
    rw [← coe_evalEvalRingHom, hHdef, hom_eval₂, h1, coe_evalEvalRingHom, evalEval_map_C,
      eval₂_evalRingHom]
  have hdvd : R₀ ∣ H := by
    refine dvd_of_infinite_common_zeros hirr hdeg hUi e (fun w hw => hR₀I w (hUS hw)) ?_
    intro w hw
    rw [hHeval, ← hconj w hw]
    exact hR₀I _ (hUS (hFU w hw))
  intro u v huv
  rw [← hHeval]
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, evalEval_mul, huv, zero_mul]

end Submission.Obl.analytic_graph_irreducible_invariant_curve

theorem Submission.analytic_graph_irreducible_invariant_curve : ∀ (F G : Polynomial ℂ) (S U : Set ℂ) (e : ℂ → ℂ) (R : Polynomial (Polynomial ℂ)), IsOpen S → IsConnected S → Set.Infinite U → U ⊆ S → (∀ w : ℂ, w ∈ U → Polynomial.eval w F ∈ U) → AnalyticOnNhd ℂ e S → (∀ w : ℂ, w ∈ U → e (Polynomial.eval w F) = Polynomial.eval (e w) G) → R ≠ 0 → (∀ w : ℂ, w ∈ S → Polynomial.evalEval w (e w) R = 0) → ∃ R₀ : Polynomial (Polynomial ℂ), Irreducible R₀ ∧ 0 < Polynomial.natDegree R₀ ∧ (∀ w : ℂ, w ∈ S → Polynomial.evalEval w (e w) R₀ = 0) ∧ ∀ u v : ℂ, Polynomial.evalEval u v R₀ = 0 → Polynomial.evalEval (Polynomial.eval u F) (Polynomial.eval v G) R₀ = 0 :=
  Submission.Obl.analytic_graph_irreducible_invariant_curve.main
