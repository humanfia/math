import Mathlib

open Topology Filter Nat

abbrev putnam_1984_b3_solution : Prop := True
-- True
private lemma putnam_1984_b3_fin_add_one_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    i + (1 : Fin n) ≠ i := by
  intro h
  have hv : (i.val + 1) % n = i.val := by
    simpa [Fin.add_def] using congrArg Fin.val h
  rw [Nat.mod_eq_iff] at hv
  rcases hv with hzero | hpos
  · omega
  · rcases hpos with ⟨hi, k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
        rw [Nat.mul_succ] at hk
        omega

/--
Prove or disprove the following statement: If $F$ is a finite set with two or more elements, then there exists a binary operation $*$ on F such that for all $x,y,z$ in $F$,
\begin{enumerate}
\item[(i)] $x*z=y*z$ implies $x=y$ (right cancellation holds), and
\item[(ii)] $x*(y*z) \neq (x*y)*z$ (\emph{no} case of associativity holds).
\end{enumerate}
-/
theorem putnam_1984_b3
: (∀ (F : Type*) (_ : Fintype F), Fintype.card F ≥ 2 → (∃ mul : F → F → F, ∀ x y z : F, (mul x z = mul y z → x = y) ∧ (mul x (mul y z) ≠ mul (mul x y) z))) ↔ putnam_1984_b3_solution :=
by
  constructor
  · intro _
    trivial
  · intro _ F inst hcard
    letI := inst
    classical
    let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
    haveI : NeZero (Fintype.card F) := ⟨by omega⟩
    refine ⟨fun x _ => e.symm (e x + (1 : Fin (Fintype.card F))), ?_⟩
    intro x y z
    constructor
    · intro hxy
      apply e.injective
      have hfin : e x + (1 : Fin (Fintype.card F)) = e y + (1 : Fin (Fintype.card F)) := by
        simpa [e] using congrArg e hxy
      exact add_right_cancel hfin
    · intro hassoc
      have hfin : e x + (1 : Fin (Fintype.card F)) =
          (e x + (1 : Fin (Fintype.card F))) + (1 : Fin (Fintype.card F)) := by
        simpa [e] using congrArg e hassoc
      exact putnam_1984_b3_fin_add_one_ne_self hcard (e x + (1 : Fin (Fintype.card F))) hfin.symm
