import Mathlib

open Nat Set

/--
Let $H$ be an $n \times n$ matrix all of whose entries are $\pm 1$ and whose rows are mutually orthogonal. Suppose $H$ has an $a \times b$ submatrix whose entries are all $1$. Show that $ab \leq n$.
-/
theorem putnam_2005_a4
(n : ℕ)
(H : Matrix (Fin n) (Fin n) ℝ)
(a b : ℕ)
(S : Matrix (Fin a) (Fin b) ℝ)
(npos : n ≥ 1)
(Hentries : ∀ i j : Fin n, H i j = 1 ∨ H i j = -1)
(Hortho : H.HasOrthogonalRows)
(hab : 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n)
(Ssub : ∃ (rri : Fin a → Fin n) (cri : Fin b → Fin n), rri.Injective ∧ cri.Injective ∧ S = H.submatrix rri cri)
(Sentries : ∀ (i : Fin a) (j : Fin b), S i j = 1)
: a * b ≤ n :=
by
  classical
  have _ := npos
  rcases Ssub with ⟨rri, cri, hrri, hcri, hS⟩
  subst S
  have hsub_entries : ∀ (i : Fin a) (j : Fin b), H (rri i) (cri j) = 1 := by
    intro i j
    simpa using Sentries i j
  let v : Fin n → ℝ := ∑ i : Fin a, H (rri i)
  have hrow_self : ∀ i : Fin a, H (rri i) ⬝ᵥ H (rri i) = (n : ℝ) := by
    intro i
    unfold dotProduct
    calc
      ∑ j : Fin n, H (rri i) j * H (rri i) j = ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        rcases Hentries (rri i) j with hij | hij <;> nlinarith
      _ = (n : ℝ) := by simp
  have hrow_dot :
      ∀ i k : Fin a, H (rri i) ⬝ᵥ H (rri k) = if i = k then (n : ℝ) else 0 := by
    intro i k
    by_cases hik : i = k
    · subst k
      simp [hrow_self]
    · have hrne : rri i ≠ rri k := by
        intro h
        exact hik (hrri h)
      have horth := Hortho hrne
      simp [hik, horth]
  have hvnorm : v ⬝ᵥ v = (a : ℝ) * (n : ℝ) := by
    calc
      v ⬝ᵥ v = ∑ i : Fin a, ∑ k : Fin a, H (rri i) ⬝ᵥ H (rri k) := by
        simp only [v]
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [dotProduct_sum]
      _ = ∑ i : Fin a, ∑ k : Fin a, if i = k then (n : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        refine Finset.sum_congr rfl ?_
        intro k _hk
        exact hrow_dot i k
      _ = (a : ℝ) * (n : ℝ) := by
        simp [mul_comm]
  have hv_on_cols : ∀ j : Fin b, v (cri j) = (a : ℝ) := by
    intro j
    simp [v, hsub_entries]
  have himage_sum :
      (∑ j ∈ Finset.univ.image cri, v j * v j) = (b : ℝ) * (a : ℝ) ^ 2 := by
    rw [Finset.sum_image]
    · simp [hv_on_cols, pow_two, mul_comm, mul_assoc]
    · intro x _hx y _hy hxy
      exact hcri hxy
  have himage_le :
      (∑ j ∈ Finset.univ.image cri, v j * v j) ≤ ∑ j : Fin n, v j * v j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j _hj
      simp
    · intro j _hj _hnot
      exact mul_self_nonneg (v j)
  have hlower : (b : ℝ) * (a : ℝ) ^ 2 ≤ v ⬝ᵥ v := by
    rw [dotProduct]
    simpa [himage_sum] using himage_le
  have hreal : (a : ℝ) * (b : ℝ) ≤ (n : ℝ) := by
    rw [hvnorm] at hlower
    have ha_pos : 0 < (a : ℝ) := by exact_mod_cast hab.1
    nlinarith
  exact_mod_cast hreal
