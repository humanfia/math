import Submission.Obl.k4_sign_projection
import Submission.Obl.k4_bounded_sign_choice.PolynomialFamily

/-!
Uniform complexity of sign projections, obtained by applying the accepted
qualitative projection theorem ONCE to its accepted universal coefficient
family. Actual coefficients and the accepted sign predicate are parameters,
not inputs to the choice of the output format bound.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open Set MvPolynomial

noncomputable section

def baseSpecialize {α : Type} (a : α → ℝ) (P : MvPolynomial (α ⊕ Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  eval₂ C (Sum.elim (fun i => C (a i)) X) P

theorem baseSpecialize_degree {α : Type} (a : α → ℝ)
    (P : MvPolynomial (α ⊕ Fin 3) ℝ) :
    (baseSpecialize a P).totalDegree ≤ P.totalDegree := by
  apply Submission.Obl.k4_bounded_sign_choice.totalDegree_eval₂_le
  rintro (i | i) <;> simp

theorem eval_baseSpecialize {α : Type} (a : α → ℝ)
    (P : MvPolynomial (α ⊕ Fin 3) ℝ) (x : Fin 3 → ℝ) :
    eval x (baseSpecialize a P) = eval (Sum.elim a x) P := by
  rw [baseSpecialize, eval_eval₂,
    show (eval x).comp C = RingHom.id ℝ by ext r; simp,
    eval₂_id]
  apply congrArg (fun z : α ⊕ Fin 3 → ℝ => eval z P)
  funext i
  rcases i with i | i <;> simp

/-- The number and degree of the projected sign tests are fixed BEFORE
every actual coefficient and every accepted input sign pattern. -/
theorem uniform_sign_projection (m d : ℕ) :
    ∃ n D : ℕ,
      ∀ (p : Fin m → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ)
        (B : Set (Fin m → SignType)),
      (∀ i, (p i).totalDegree ≤ d) →
      ∃ (q : Fin n → MvPolynomial (Fin 3) ℝ) (A : Set (Fin n → SignType)),
      (∀ i, (q i).totalDegree ≤ D) ∧
      ∀ s : EuclideanSpace ℝ (Fin 3),
        (fun i => SignType.sign (eval (fun j => s j) (q i))) ∈ A ↔
          ∃ y : EuclideanSpace ℝ (Fin 3),
            (fun i => SignType.sign (eval
              (Sum.elim (fun j => s j) (fun j => y j)) (p i))) ∈ B := by
  classical
  letI : Fintype (Submission.Obl.k4_bounded_sign_choice.Parameter m d) := Fintype.ofFinite _
  obtain ⟨n, q, A, hq⟩ := Submission.k4_sign_projection
    (Submission.Obl.k4_bounded_sign_choice.UniversalBase m d) (Fin 3)
    (Submission.Obl.k4_bounded_sign_choice.UniversalIndex m)
    (Submission.Obl.k4_bounded_sign_choice.universalPolynomials m d)
    (Submission.Obl.k4_bounded_sign_choice.universalAccepted m)
  let D := Finset.univ.sup (fun i : Fin n => (q i).totalDegree)
  refine ⟨n, D, ?_⟩
  intro p B hp
  let a := Submission.Obl.k4_bounded_sign_choice.parameterValue p hp B
  refine ⟨fun i => baseSpecialize a (q i), A, ?_, ?_⟩
  · intro i
    exact (baseSpecialize_degree _ _).trans
      (Finset.le_sup (f := fun j : Fin n => (q j).totalDegree) (Finset.mem_univ i))
  · intro s
    simp only [eval_baseSpecialize]
    rw [hq]
    have hu (y : Fin 3 → ℝ) :=
      Submission.Obl.k4_bounded_sign_choice.universal_relation_iff p hp B
        (fun j => s j) y
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨WithLp.toLp 2 y, (hu y).mp hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨fun j => y j, (hu (fun j => y j)).mpr hy⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
