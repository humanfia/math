import Submission.Obl.hs304_factorial_rank_one_colimit.Cocone

namespace Submission.Obl.hs304_factorial_rank_one_colimit

variable {M : Type} [AddCommGroup M] [Module ℤ M]

/-- The rational coordinate on the `k`-th stage of the factorial system. -/
def factorialCocone (e : M ≃ₗ[ℤ] ℤ) (k : ℕ) : M →ₗ[ℤ] ℚ where
  toFun x := (e x : ℚ) / ((k + 1).factorial : ℚ)
  map_add' x y := by simp [add_div]
  map_smul' c x := by simp [mul_div_assoc]

lemma factorialCocone_injective (e : M ≃ₗ[ℤ] ℤ) (k : ℕ) :
    Function.Injective (factorialCocone e k) := by
  intro x y h
  apply e.injective
  have hn : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq : (e x : ℚ) = (e y : ℚ) := (div_left_inj' hn).mp h
  exact_mod_cast heq

lemma factorialCocone_compatible (e : M ≃ₗ[ℤ] ℤ) (a : ℕ → M →ₗ[ℤ] M)
    (ha : ∀ k x, e (a k x) = ((k + 2 : ℕ) : ℤ) * e x) :
    ∀ k, (factorialCocone e (k + 1)).comp (a k) = factorialCocone e k := by
  intro k
  ext x
  change (e (a k x) : ℚ) / ((k + 1 + 1).factorial : ℚ) =
    (e x : ℚ) / ((k + 1).factorial : ℚ)
  rw [ha, Nat.factorial_succ]
  push_cast
  have hk : (k : ℚ) + 2 ≠ 0 := by positivity
  have hf : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

lemma factorialCocone_cover (e : M ≃ₗ[ℤ] ℤ) (q : ℚ) :
    ∃ k x, factorialCocone e k x = q := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (Nat.le_succ q.den)
  refine ⟨q.den, e.symm (q.num * (c : ℤ)), ?_⟩
  change (e (e.symm (q.num * (c : ℤ))) : ℚ) / ((q.den + 1).factorial : ℚ) = q
  rw [e.apply_symm_apply, hc]
  push_cast
  have hc0 : (c : ℚ) ≠ 0 := by
    have : c ≠ 0 := by
      intro hz
      apply Nat.factorial_ne_zero (q.den + 1)
      rw [hc, hz, mul_zero]
    exact Nat.cast_ne_zero.mpr this
  rw [mul_div_mul_right _ _ hc0]
  exact q.num_div_den

lemma factorial_colimit_equiv {N : Type} [AddCommGroup N] [Module ℤ N]
    (a : ℕ → M →ₗ[ℤ] M) (j : ℕ → M →ₗ[ℤ] N)
    (hj : ∀ k, (j (k + 1)).comp (a k) = j k)
    (hN : ∀ (P : Type) [AddCommGroup P] [Module ℤ P] (g : ℕ → M →ₗ[ℤ] P),
      (∀ k, (g (k + 1)).comp (a k) = g k) →
        ∃! L : N →ₗ[ℤ] P, ∀ k, L.comp (j k) = g k)
    (e : M ≃ₗ[ℤ] ℤ) (ha : ∀ k x, e (a k x) = ((k + 2 : ℕ) : ℤ) * e x) :
    ∃ E : N ≃ₗ[ℤ] ℚ, ∀ x, E (j 0 x) = (e x : ℚ) := by
  obtain ⟨E, hE⟩ := equiv_of_injective_cover a j hj hN (factorialCocone e)
    (factorialCocone_compatible e a ha) (factorialCocone_injective e) (factorialCocone_cover e)
  refine ⟨E, ?_⟩
  intro x
  simpa [factorialCocone] using LinearMap.congr_fun (hE 0) x

end Submission.Obl.hs304_factorial_rank_one_colimit
