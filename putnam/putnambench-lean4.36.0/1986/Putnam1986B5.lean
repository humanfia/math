import Mathlib

open  Real Equiv Polynomial Filter Topology MvPolynomial

abbrev putnam_1986_b5_solution : Prop := False
-- False
/--
Let $f(x,y,z) = x^2+y^2+z^2+xyz$. Let $p(x,y,z), q(x,y,z)$, $r(x,y,z)$ be polynomials with real coefficients satisfying
\[
f(p(x,y,z), q(x,y,z), r(x,y,z)) = f(x,y,z).
\]
Prove or disprove the assertion that the sequence $p,q,r$ consists of some permutation of $\pm x, \pm y, \pm z$, where the number of minus signs is $0$ or $2$.
-/
theorem putnam_1986_b5
    (f : MvPolynomial (Fin 3) ℝ)
    (perms : Set (Set (MvPolynomial (Fin 3) ℝ)))
    (hf : f = (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 0) * (X 1) * (X 2))
    (hperms : perms = {{X 0, X 1, X 2}, {X 0, -X 1, -X 2}, {-X 0, X 1, -X 2}, {-X 0, -X 1, X 2}}) :
    putnam_1986_b5_solution ↔ (∀ pqr : Fin 3 → MvPolynomial (Fin 3) ℝ,
      (∀ xyz : Fin 3 → ℝ, MvPolynomial.eval (fun i ↦ MvPolynomial.eval xyz (pqr i)) f = MvPolynomial.eval xyz f) →
      ({pqr 0, pqr 1, pqr 2} ∈ perms)) := by
  subst f
  subst perms
  constructor
  · intro h
    exact False.elim h
  · intro h
    let pqr : Fin 3 → MvPolynomial (Fin 3) ℝ := ![X 0, X 1, -X 0 * X 1 - X 2]
    have hpqr_preserves :
        ∀ xyz : Fin 3 → ℝ,
          MvPolynomial.eval (fun i ↦ MvPolynomial.eval xyz (pqr i))
              ((X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 0) * (X 1) * (X 2)) =
            MvPolynomial.eval xyz
              ((X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 0) * (X 1) * (X 2)) := by
      intro xyz
      simp [pqr]
      ring
    have hpqr_mem := h pqr hpqr_preserves
    let bad : MvPolynomial (Fin 3) ℝ := -X 0 * X 1 - X 2
    have hbad_mem :
        bad ∈
          ({pqr 0, pqr 1, pqr 2} : Set (MvPolynomial (Fin 3) ℝ)) := by
      simp [pqr, bad]
    have hbad_ne_x0 : bad ≠ X 0 := by
      intro heq
      have hval := congrArg (fun P : MvPolynomial (Fin 3) ℝ => MvPolynomial.eval ![1, 0, 0] P) heq
      norm_num [bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
    have hbad_ne_x1 : bad ≠ X 1 := by
      intro heq
      have hval := congrArg (fun P : MvPolynomial (Fin 3) ℝ => MvPolynomial.eval ![0, 1, 0] P) heq
      norm_num [bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
    have hbad_ne_x2 : bad ≠ X 2 := by
      intro heq
      have hval := congrArg (fun P : MvPolynomial (Fin 3) ℝ => MvPolynomial.eval ![0, 0, 1] P) heq
      norm_num [bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
    have hbad_ne_neg_x0 : bad ≠ -X 0 := by
      intro heq
      have hval := congrArg (fun P : MvPolynomial (Fin 3) ℝ => MvPolynomial.eval ![1, 0, 0] P) heq
      norm_num [bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
    have hbad_ne_neg_x1 : bad ≠ -X 1 := by
      intro heq
      have hval := congrArg (fun P : MvPolynomial (Fin 3) ℝ => MvPolynomial.eval ![0, 1, 0] P) heq
      norm_num [bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
    have hbad_ne_neg_x2 : bad ≠ -X 2 := by
      intro heq
      have hval := congrArg (fun P : MvPolynomial (Fin 3) ℝ => MvPolynomial.eval ![1, 1, 0] P) heq
      norm_num [bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
    have hbad_not_signed :
        bad ∉ ({X 0, X 1, X 2, -X 0, -X 1, -X 2} :
          Set (MvPolynomial (Fin 3) ℝ)) := by
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, hbad_ne_x0, hbad_ne_x1,
        hbad_ne_x2, hbad_ne_neg_x0, hbad_ne_neg_x1, hbad_ne_neg_x2]
    have hbad_signed :
        bad ∈ ({X 0, X 1, X 2, -X 0, -X 1, -X 2} :
          Set (MvPolynomial (Fin 3) ℝ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpqr_mem
      rcases hpqr_mem with hset | hset | hset | hset
      all_goals
        rw [hset] at hbad_mem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbad_mem ⊢
        tauto
    exact hbad_not_signed hbad_signed
