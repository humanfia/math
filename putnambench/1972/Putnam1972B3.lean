import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

/--
Let $A$ and $B$ be two elements in a group such that $ABA = BA^2B$, $A^3 = 1$, and $B^{2n-1} = 1$ for some positive integer $n$. Prove that $B = 1$.
-/
theorem putnam_1972_b3
(G : Type*) [Group G]
(A B : G)
(hab : A * B * A = B * A^2 * B ∧ A^3 = 1 ∧ (∃ n : ℤ, n > 0 ∧ B^(2*n - 1) = 1))
: B = 1 :=
by
  rcases hab with ⟨hrel, hA3, hodd⟩
  rcases hodd with ⟨n, _hnpos, hBpow⟩
  have hA2 : A^2 = A⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc
      A^2 * A = A^3 := by group
      _ = 1 := hA3
  have hconj1 : B⁻¹ * A * B = A⁻¹ * B * A⁻¹ := by
    calc
      B⁻¹ * A * B = B⁻¹ * (A * B * A) * A⁻¹ := by group
      _ = B⁻¹ * (B * A^2 * B) * A⁻¹ := by rw [hrel]
      _ = A^2 * B * A⁻¹ := by group
      _ = A⁻¹ * B * A⁻¹ := by rw [hA2]
  have hconj2 : B * A * B⁻¹ = A⁻¹ * B * A⁻¹ := by
    calc
      B * A * B⁻¹ = A⁻¹ * (A * B * A) * B⁻¹ := by group
      _ = A⁻¹ * (B * A^2 * B) * B⁻¹ := by rw [hrel]
      _ = A⁻¹ * B * A^2 := by group
      _ = A⁻¹ * B * A⁻¹ := by rw [hA2]
  have hconj : B⁻¹ * A * B = B * A * B⁻¹ := by
    rw [hconj1, hconj2]
  have hB2A : A * B^2 = B^2 * A := by
    calc
      A * B^2 = B * (B⁻¹ * A * B) * B := by simp [pow_two]; group
      _ = B * (B * A * B⁻¹) * B := by rw [hconj]
      _ = B^2 * A := by simp [pow_two]; group
  have hB_as_pow : B = (B^2)^n := by
    calc
      B = B ^ (2*n - 1) * B := by rw [hBpow]; simp
      _ = (B^2)^n := by group
  have hcommB2 : Commute (B^2) A := (commute_iff_eq (B^2) A).2 hB2A.symm
  have hcommBA : Commute B A := by
    rw [hB_as_pow]
    exact hcommB2.zpow_left n
  have hcommA2B : Commute (A^2) B := hcommBA.symm.pow_left 2
  have hleft : A * B * A = A^2 * B := by
    calc
      A * B * A = A * (B * A) := by group
      _ = A * (A * B) := by rw [hcommBA.eq]
      _ = A^2 * B := by simp [pow_two]; group
  have hright : B * A^2 * B = A^2 * B^2 := by
    calc
      B * A^2 * B = A^2 * B * B := by rw [← hcommA2B.eq]
      _ = A^2 * B^2 := by simp [pow_two]; group
  have hB_eq_B2 : B = B^2 := by
    apply mul_left_cancel (a := A^2)
    calc
      A^2 * B = A * B * A := hleft.symm
      _ = B * A^2 * B := hrel
      _ = A^2 * B^2 := hright
  have hB_eq_mul : B = B * B := by simpa [pow_two] using hB_eq_B2
  have hOne_eq_B : (1 : G) = B := by
    apply mul_left_cancel (a := B)
    calc
      B * 1 = B := by simp
      _ = B * B := hB_eq_mul
  exact hOne_eq_B.symm
