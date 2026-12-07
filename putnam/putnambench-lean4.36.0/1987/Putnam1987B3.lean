import Mathlib

open MvPolynomial Real Nat

/--
Let $F$ be a field in which $1+1 \neq 0$. Show that the set of solutions to the equation $x^2+y^2=1$ with $x$ and $y$ in $F$ is given by $(x,y)=(1,0)$ and $(x,y)=\left(\frac{r^2-1}{r^2+1},\frac{2r}{r^2+1}\right)$, where $r$ runs through the elements of $F$ such that $r^2 \neq -1$.
-/
theorem putnam_1987_b3
(F : Type*) [Field F]
(hF : (1 : F) + 1 ≠ 0)
: {(x, y) : F × F | x ^ 2 + y ^ 2 = 1} = {(1, 0)} ∪ {((r ^ 2 - 1) / (r ^ 2 + 1), (2 * r) / (r ^ 2 + 1)) | r ∈ {r' : F | r' ^ 2 ≠ -1}} :=
by
  ext p
  constructor
  · intro hp
    rcases p with ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    by_cases hx : x = 1
    · left
      subst x
      have hy2 : y ^ 2 = 0 := by
        simpa using hp
      have hy : y = 0 := eq_zero_of_pow_eq_zero hy2
      subst y
      rfl
    · right
      have htwo : (2 : F) ≠ 0 := by
        norm_num at hF
        exact hF
      have h1x : (1 : F) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have hy2 : y ^ 2 = 1 - x ^ 2 := by
        linear_combination hp
      have hsum : y ^ 2 + (1 - x) ^ 2 = (1 - x) * (2 : F) := by
        rw [hy2]
        ring
      have hsum_ne : y ^ 2 + (1 - x) ^ 2 ≠ 0 := by
        rw [hsum]
        exact mul_ne_zero h1x htwo
      have hden : (y / (1 - x)) ^ 2 + 1 = (2 : F) / (1 - x) := by
        field_simp [h1x]
        exact hsum
      have hden_ne : (y / (1 - x)) ^ 2 + 1 ≠ 0 := by
        rw [hden]
        exact div_ne_zero htwo h1x
      refine ⟨y / (1 - x), ?_, ?_⟩
      · intro hr
        have hz : (y / (1 - x)) ^ 2 + 1 = 0 := by
          rw [hr]
          ring
        exact hden_ne hz
      · ext <;> simp
        · field_simp [h1x, hden_ne, hsum_ne]
          rw [hy2]
          ring
        · field_simp [h1x, hden_ne, hsum_ne]
          rw [hsum]
          ring
  · intro hp
    rcases p with ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with hxy | hparam
    · rcases hxy with ⟨rfl, rfl⟩
      norm_num
    · rcases hparam with ⟨r, hr, hxy⟩
      rcases hxy with ⟨rfl, rfl⟩
      have hden : r ^ 2 + 1 ≠ 0 := by
        intro hzero
        exact hr (by simpa using eq_neg_of_add_eq_zero_left hzero)
      field_simp [hden]
      ring
