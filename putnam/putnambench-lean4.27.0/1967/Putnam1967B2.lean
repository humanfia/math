import Mathlib

open Nat Topology Filter

/--
Let $0 \leq p \leq 1$ and $0 \leq r \leq 1$ and consider the identities
\begin{enumerate}
\item[(a)] $(px+(1-p)y)^2=Ax^2+Bxy+Cy^2$,
\item[(b)] $(px+(1-p)y)(rx+(1-r)y)=\alpha x^2+\beta xy+\gamma y^2$.
\end{enumerate}
Show that (with respect to $p$ and $r$)
\begin{enumerate}
\item[(a)] $\max\{A,B,C\} \geq 4/9$,
\item[(b)] $\max\{\alpha,\beta,\gamma\} \geq 4/9$.
\end{enumerate}
-/
theorem putnam_1967_b2
(p r A B C α β γ : ℝ)
(prbound : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1)
(id1 : ∀ x y : ℝ, (p * x + (1 - p) * y) ^ 2 = A * x ^ 2 + B * x * y + C * y ^ 2)
(id2 : ∀ x y : ℝ, (p * x + (1 - p) * y) * (r * x + (1 - r) * y) = α * x ^ 2 + β * x * y + γ * y ^ 2)
: max (max A B) C ≥ 4 / 9 ∧ max (max α β) γ ≥ 4 / 9 :=
by
  constructor
  · have hA : A = p ^ 2 := by
      have h := id1 1 0
      norm_num at h
      nlinarith
    have hC : C = (1 - p) ^ 2 := by
      have h := id1 0 1
      norm_num at h
      nlinarith
    have hB : B = 2 * p * (1 - p) := by
      have h := id1 1 1
      rw [hA, hC] at h
      ring_nf at h ⊢
      nlinarith
    rw [hA, hB, hC]
    by_cases hp_low : p ≤ 1 / 3
    · have hCge : 4 / 9 ≤ (1 - p) ^ 2 := by
        have hprod : 0 ≤ (1 / 3 - p) * (5 / 3 - p) := by
          exact mul_nonneg (by nlinarith) (by nlinarith)
        nlinarith
      exact le_trans hCge (le_max_right (max (p ^ 2) (2 * p * (1 - p))) ((1 - p) ^ 2))
    · by_cases hp_high : 2 / 3 ≤ p
      · have hAge : 4 / 9 ≤ p ^ 2 := by
          have hprod : 0 ≤ (p - 2 / 3) * (p + 2 / 3) := by
            exact mul_nonneg (by nlinarith) (by nlinarith)
          nlinarith
        exact le_trans hAge
          (le_trans (le_max_left (p ^ 2) (2 * p * (1 - p)))
            (le_max_left (max (p ^ 2) (2 * p * (1 - p))) ((1 - p) ^ 2)))
      · have hBge : 4 / 9 ≤ 2 * p * (1 - p) := by
          have hprod : 0 ≤ (3 * p - 1) * (2 - 3 * p) := by
            exact mul_nonneg (by nlinarith) (by nlinarith)
          nlinarith
        exact le_trans hBge
          (le_trans (le_max_right (p ^ 2) (2 * p * (1 - p)))
            (le_max_left (max (p ^ 2) (2 * p * (1 - p))) ((1 - p) ^ 2)))
  · have hα : α = p * r := by
      have h := id2 1 0
      norm_num at h
      nlinarith
    have hγ : γ = (1 - p) * (1 - r) := by
      have h := id2 0 1
      norm_num at h
      nlinarith
    have hβ : β = p * (1 - r) + (1 - p) * r := by
      have h := id2 1 1
      rw [hα, hγ] at h
      ring_nf at h ⊢
      nlinarith
    rw [hα, hβ, hγ]
    by_cases ha : p * r ≥ 4 / 9
    · exact le_trans ha
        (le_trans (le_max_left (p * r) (p * (1 - r) + (1 - p) * r))
          (le_max_left (max (p * r) (p * (1 - r) + (1 - p) * r)) ((1 - p) * (1 - r))))
    · by_cases hg : (1 - p) * (1 - r) ≥ 4 / 9
      · exact le_trans hg
          (le_max_right (max (p * r) (p * (1 - r) + (1 - p) * r)) ((1 - p) * (1 - r)))
      · have hb : p * (1 - r) + (1 - p) * r ≥ 4 / 9 := by
          nlinarith [sq_nonneg (p - r)]
        exact le_trans hb
          (le_trans (le_max_right (p * r) (p * (1 - r) + (1 - p) * r))
            (le_max_left (max (p * r) (p * (1 - r) + (1 - p) * r)) ((1 - p) * (1 - r))))
