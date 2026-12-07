import Mathlib

open Nat Topology Filter

/--
Define a sequence $\{u_n\}_{n=0}^\infty$ by $u_0=u_1=u_2=1$, and thereafter by the condition that $\det \begin{pmatrix}
u_n & u_{n+1} \\
u_{n+2} & u_{n+3}
\end{pmatrix} = n!$ for all $n \geq 0$. Show that $u_n$ is an integer for all $n$. (By convention, $0!=1$.)
-/
theorem putnam_2004_a3
(u : ℕ → ℝ)
(hubase : u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1)
(hudet : ∀ n : ℕ, Matrix.det (fun i j : Fin 2 => u (n + i * 2 + j)) = (n)!)
: ∀ n : ℕ, ∃ m : ℤ, u n = m :=
by
  have hdet :
      ∀ n : ℕ, u n * u (n + 3) - u (n + 1) * u (n + 2) = (n)! := by
    intro n
    have h := hudet n
    have e := Matrix.det_fin_two
      (fun i j : Fin 2 => u (n + i * 2 + j) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [e] at h
    simpa [add_assoc] using h
  have hstate :
      ∀ n : ℕ, u n * u (n + 1) = (n)! ∧ u (n + 2) = (n + 1 : ℝ) * u n := by
    intro n
    induction n with
    | zero =>
        rcases hubase with ⟨h0, h1, h2⟩
        constructor
        · simp [h0, h1]
        · simp [h0, h2]
    | succ n ih =>
        rcases ih with ⟨hp, hrec⟩
        constructor
        · have hp_succ : u (n + 1) * u (n + 2) = (Nat.succ n)! := by
            calc
              u (n + 1) * u (n + 2)
                  = u (n + 1) * ((n + 1 : ℝ) * u n) := by rw [hrec]
              _ = (n + 1 : ℝ) * (u n * u (n + 1)) := by ring
              _ = (n + 1 : ℝ) * (n)! := by rw [hp]
              _ = (Nat.succ n)! := by norm_num [Nat.factorial_succ]
          simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hp_succ
        · have hun : u n ≠ 0 := by
            have hfact_ne : ((n)! : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.factorial_ne_zero n)
            intro hzero
            have : ((n)! : ℝ) = 0 := by simpa [hzero] using hp.symm
            exact hfact_ne this
          have hmul :
              u n * (u (n + 3) - (n + 1 : ℝ) * u (n + 1)) = u n * u (n + 1) := by
            calc
              u n * (u (n + 3) - (n + 1 : ℝ) * u (n + 1))
                  = u n * u (n + 3) - u (n + 1) * ((n + 1 : ℝ) * u n) := by
                    ring
              _ = u n * u (n + 3) - u (n + 1) * u (n + 2) := by rw [hrec]
              _ = (n)! := hdet n
              _ = u n * u (n + 1) := hp.symm
          have hnext := mul_left_cancel₀ hun hmul
          have hrec_succ : u (n + 3) = ((n : ℝ) + 1 + 1) * u (n + 1) := by
            calc
              u (n + 3) = (n + 1 : ℝ) * u (n + 1) + u (n + 1) := by
                linarith
              _ = ((n : ℝ) + 1 + 1) * u (n + 1) := by ring
          simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hrec_succ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | n
      · exact ⟨1, by simp [hubase.1]⟩
      rcases n with _ | n
      · exact ⟨1, by simp [hubase.2.1]⟩
      · have hrec := (hstate n).2
        have hnlt : n < Nat.succ (Nat.succ n) := by omega
        rcases ih n hnlt with ⟨m, hm⟩
        refine ⟨((n + 1 : ℤ) * m), ?_⟩
        have hcalc : u (n + 2) = (((n + 1 : ℤ) * m : ℤ) : ℝ) := by
          calc
            u (n + 2) = (n + 1 : ℝ) * u n := hrec
            _ = (n + 1 : ℝ) * (m : ℝ) := by rw [hm]
            _ = (((n + 1 : ℤ) * m : ℤ) : ℝ) := by norm_num
        simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hcalc
