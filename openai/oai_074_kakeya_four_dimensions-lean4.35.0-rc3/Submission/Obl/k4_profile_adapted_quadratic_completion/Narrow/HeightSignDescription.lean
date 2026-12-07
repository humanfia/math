import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.BoundedSignProjection
import Submission.Lib.K4PolynomialRemezThree.Comparison

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

/-- A polynomial height image of a fixed-complexity R3 sign region has a
UNIFORMLY bounded univariate sign description, before all coefficients. -/
theorem uniform_height_sign_description (m d D : ℕ) :
    ∃ n E : ℕ,
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (Q : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → Q.totalDegree ≤ D →
      ∃ (p : Fin n → Polynomial ℝ) (A : Set (Fin n → SignType)),
      (∀ i, (p i).natDegree ≤ E) ∧ ∀ c : ℝ,
        (fun i => SignType.sign ((p i).eval c)) ∈ A ↔
          ∃ z : EuclideanSpace ℝ (Fin 3),
            (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ∧ eval (fun j => z j) Q = c := by
  classical
  obtain ⟨n, E, hproj⟩ := uniform_sign_projection (m + 1) (max d (max D 1))
  refine ⟨n, E, ?_⟩
  intro P B Q hP hQ
  let tests : Fin (m + 1) → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    Fin.lastCases (rename Sum.inr Q - X (Sum.inl 0)) (fun i => rename Sum.inr (P i))
  let signs : Set (Fin (m + 1) → SignType) :=
    {σ | (fun i : Fin m => σ i.castSucc) ∈ B ∧ σ (Fin.last m) = 0}
  have htests (i : Fin (m + 1)) : (tests i).totalDegree ≤ max d (max D 1) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [tests, Fin.lastCases_last]
      apply (totalDegree_sub _ _).trans
      apply max_le
      · exact (totalDegree_rename_le _ _).trans
          (hQ.trans ((le_max_left D 1).trans (le_max_right _ _)))
      · simp
    · simp only [tests, Fin.lastCases_castSucc]
      exact (totalDegree_rename_le _ _).trans ((hP j).trans (le_max_left _ _))
  have heval (F : MvPolynomial (Fin 3) ℝ)
      (s y : EuclideanSpace ℝ (Fin 3)) :
      eval (Sum.elim (fun j => s j) (fun j => y j)) (rename Sum.inr F) =
        eval (fun j => y j) F := by
    rw [eval_rename]
    rfl
  have hrel (s y : EuclideanSpace ℝ (Fin 3)) :
      (fun i => SignType.sign
        (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i))) ∈ signs ↔
        (fun i => SignType.sign (eval (fun j => y j) (P i))) ∈ B ∧
          eval (fun j => y j) Q = s 0 := by
    change ((fun i : Fin m => SignType.sign
      (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i.castSucc))) ∈ B ∧
      SignType.sign (eval (Sum.elim (fun j => s j) (fun j => y j))
        (tests (Fin.last m))) = 0) ↔ _
    simp only [tests, Fin.lastCases_castSucc, Fin.lastCases_last, heval,
      eval_sub, eval_X, Sum.elim_inl, sign_eq_zero_iff, sub_eq_zero]
  obtain ⟨q, A, hq, hdesc⟩ := hproj tests signs htests
  have hslice (i : Fin n) :=
    Submission.Lib.K4PolynomialRemezThree.polynomial_coordinate_slices 3 E (q i) (hq i)
      (0 : Fin 3 → ℝ) 0
  choose p hp he using hslice
  refine ⟨p, A, hp, ?_⟩
  intro c
  have hcoords : Function.update (0 : Fin 3 → ℝ) 0 c = ![c, 0, 0] := by
    ext i
    fin_cases i <;> simp
  have h := hdesc (WithLp.toLp 2 ![c, 0, 0])
  have hv : (fun i => SignType.sign ((p i).eval c)) =
      (fun i => SignType.sign (eval (fun j => (WithLp.toLp 2 ![c, 0, 0] : EuclideanSpace ℝ (Fin 3)) j) (q i))) := by
    funext i
    rw [he i c, hcoords]
  rw [hv, h]
  exact exists_congr fun y => hrel _ y

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
