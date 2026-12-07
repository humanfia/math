import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial

/-- The polynomial alternative in the invariant-curve classification. -/
def PolynomialParametrization (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) : Prop :=
  ∃ P Q₁ Q₂ : Polynomial ℂ,
    0 < Q₁.natDegree ∧
    F.comp Q₁ = Q₁.comp P ∧
    G.comp Q₂ = Q₂.comp P ∧
    (∀ u v : ℂ, R.evalEval u v = 0 →
      ∃ t : ℂ, Q₁.eval t = u ∧ Q₂.eval t = v) ∧
    ∃ T : Finset ℂ, ∀ s t : ℂ, s ∉ T → t ∉ T →
      Q₁.eval s = Q₁.eval t → Q₂.eval s = Q₂.eval t → s = t

/-- The Laurent alternative, with the exact nonconstancy required by the frozen theorem. -/
def LaurentSemiconjugacy (F : Polynomial ℂ) : Prop :=
  ∃ (A : Polynomial ℂ) (m : ℕ) (a : ℂ) (k : ℤ),
    a ≠ 0 ∧ k ≠ 0 ∧
    (∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ A.eval s / s ^ m ≠ A.eval t / t ^ m) ∧
    ∀ t : ℂ, t ≠ 0 →
      F.eval (A.eval t / t ^ m) = A.eval (a * t ^ k) / (a * t ^ k) ^ m

/-- Invariance of a polynomial graph gives its semiconjugacy identity. -/
theorem graph_semiconjugacy (F G Q : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    (hgraph : ∀ u v : ℂ, R.evalEval u v = 0 ↔ Q.eval u = v)
    (hinv : ∀ u v : ℂ, R.evalEval u v = 0 →
      R.evalEval (F.eval u) (G.eval v) = 0) :
    G.comp Q = Q.comp F := by
  apply Polynomial.funext
  intro u
  simpa only [eval_comp] using
    ((hgraph (F.eval u) (G.eval (Q.eval u))).mp
      (hinv u (Q.eval u) ((hgraph u (Q.eval u)).mpr rfl))).symm

/-- A polynomial graph has the required everywhere-injective parametrization. -/
theorem polynomialParametrization_of_graph (F G Q : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    (hgraph : ∀ u v : ℂ, R.evalEval u v = 0 ↔ Q.eval u = v)
    (hinv : ∀ u v : ℂ, R.evalEval u v = 0 →
      R.evalEval (F.eval u) (G.eval v) = 0) :
    PolynomialParametrization F G R := by
  refine ⟨F, X, Q, by simp, by simp,
    graph_semiconjugacy F G Q R hgraph hinv, ?_, ∅, ?_⟩
  · intro u v huv
    exact ⟨u, by simp, (hgraph u v).mp huv⟩
  · intro s t _ _ hst _
    simpa using hst

/-- In particular, a monic equation of degree one in the second variable is a graph. -/
theorem polynomialParametrization_of_monic_degree_one (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (hmonic : R.Monic) (hdegree : R.natDegree = 1)
    (hinv : ∀ u v : ℂ, R.evalEval u v = 0 →
      R.evalEval (F.eval u) (G.eval v) = 0) :
    PolynomialParametrization F G R := by
  apply polynomialParametrization_of_graph F G (-(R.coeff 0)) R ?_ hinv
  intro u v
  conv_lhs => rw [hmonic.eq_X_add_C hdegree]
  simp only [evalEval_add, evalEval_X, evalEval_C, eval_neg]
  constructor <;> intro h <;> linear_combination -h

/-- Multiplying a curve equation by a unit does not change its zero set. -/
theorem evalEval_eq_zero_iff_of_associated
    {R S : Polynomial (Polynomial ℂ)} (h : Associated R S) (u v : ℂ) :
    R.evalEval u v = 0 ↔ S.evalEval u v = 0 :=
  (Associated.map (evalEvalRingHom u v) h).eq_zero_iff

/-- An irreducible equation involving only the second coordinate defines a horizontal line. -/
theorem horizontal_line_of_univariate_second (r : Polynomial ℂ)
    (hirr : Irreducible (r.map (C : ℂ →+* Polynomial ℂ))) (hdeg : 0 < r.natDegree) :
    ∃ v₀ : ℂ, ∀ u v : ℂ,
      (r.map (C : ℂ →+* Polynomial ℂ)).evalEval u v = 0 ↔ v = v₀ := by
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root r
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdeg))
  have hdiv : X - C (C v₀) ∣ r.map (C : ℂ →+* Polynomial ℂ) := by
    simpa only [Polynomial.map_sub, map_X, map_C] using
      Polynomial.map_dvd (C : ℂ →+* Polynomial ℂ) (dvd_iff_isRoot.mpr hv₀)
  have hass := (irreducible_X_sub_C (C v₀)).associated_of_dvd hirr hdiv
  refine ⟨v₀, fun u v => ?_⟩
  simpa only [evalEval_sub, evalEval_X, evalEval_CC, sub_eq_zero] using
    evalEval_eq_zero_iff_of_associated hass.symm u v

/-- The horizontal-line case of the classification, including its fixed-point condition. -/
theorem polynomialParametrization_of_univariate_second (F G r : Polynomial ℂ)
    (hirr : Irreducible (r.map (C : ℂ →+* Polynomial ℂ))) (hdeg : 0 < r.natDegree)
    (hinv : ∀ u v : ℂ,
      (r.map (C : ℂ →+* Polynomial ℂ)).evalEval u v = 0 →
      (r.map (C : ℂ →+* Polynomial ℂ)).evalEval (F.eval u) (G.eval v) = 0) :
    PolynomialParametrization F G (r.map (C : ℂ →+* Polynomial ℂ)) := by
  obtain ⟨v₀, hv₀⟩ := horizontal_line_of_univariate_second r hirr hdeg
  apply polynomialParametrization_of_graph F G (C v₀) _ ?_ hinv
  intro u v
  simpa only [eval_C, eq_comm] using hv₀ u v

/-- The numerical part of the Riemann--Hurwitz argument.
A nonempty totally invariant set contributes at least `(D - 1) * n`
to the ramification sum. The self-map formula then forces genus zero
and at most two points in that set. -/
theorem genus_zero_and_infinity_card_le_two (g n D r : ℕ)
    (hD : 2 ≤ D) (hn : 0 < n)
    (hRH : 2 * (g : ℤ) - 2 = (D : ℤ) * (2 * (g : ℤ) - 2) + r)
    (hram : ((D : ℤ) - 1) * n ≤ r) :
    g = 0 ∧ n ≤ 2 := by
  have hD' : (2 : ℤ) ≤ D := by exact_mod_cast hD
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hgn : (0 : ℤ) ≤ g := by positivity
  have hg : (g : ℤ) = 0 := by
    by_contra h
    have hg' : (1 : ℤ) ≤ g := by omega
    have hp : 0 ≤ ((D : ℤ) - 1) * (2 * (g : ℤ) - 2) :=
      mul_nonneg (by omega) (by omega)
    have hq : (D : ℤ) - 1 ≤ ((D : ℤ) - 1) * n := by nlinarith
    nlinarith [hRH]
  have hg0 : g = 0 := by exact_mod_cast hg
  refine ⟨hg0, ?_⟩
  subst g
  have hnle : (n : ℤ) ≤ 2 := by nlinarith
  exact_mod_cast hnle

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
