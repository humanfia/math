import Submission.Lib.FiniteProjectiveLineFiber.FiniteOverlap
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PencilSections
open Polynomial
open scoped Polynomial
noncomputable section
variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
variable [Algebra R A] [Algebra R B] [Algebra R D]
/-- Every sufficiently large power of a prescribed principal part can be corrected
by lower powers and a section of the first chart so as to extend to the second chart. -/
theorem pole_sections_eventually (f : A →ₐ[R] D) (g : B →ₐ[R] D)
    [IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range))]
    (x : D) : ∃ k : ℕ, ∀ n ≥ k, ∃ (p : R[X]) (a : A) (b : B),
      p.degree < n ∧ x ^ n - aeval x p = f a + g b := by
  let Q := (f.toLinearMap.range ⊔ g.toLinearMap.range).mkQ
  let eval := Q.comp (aeval (R := R) x).toLinearMap
  let L : ℕ →o Submodule R _ :=
    ⟨fun n ↦ (degreeLT R n).map eval, fun _ _ h ↦
      Submodule.map_mono (fun z hz ↦ mem_degreeLT.mpr ((mem_degreeLT.mp hz).trans_le (WithBot.coe_le_coe.mpr h)))⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance L
  refine ⟨k+1, fun n hn ↦ ?_⟩
  have hmem : eval (X ^ n) ∈ L (n + 1) :=
    Submodule.mem_map.mpr ⟨_, mem_degreeLT.mpr ((degree_X_pow_le _).trans_lt (by exact_mod_cast Nat.lt_succ_self n)), rfl⟩
  rw [← hk (n + 1) (by omega)] at hmem
  obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp hmem
  have he' : Q (x ^ n - aeval x p) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa [eval] using he.symm
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ :=
    Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp he')
  exact ⟨p, a, b, (mem_degreeLT.mp hp).trans (by exact_mod_cast Nat.lt_of_succ_le hn), hab.symm⟩
private theorem clear_lower_terms (f : A →ₐ[R] D) {x : D} {t e : A} (h : x * f t = f e)
    (p : R[X]) {n : ℕ} (hp : p.degree < n) :
    ∃ z : A, (aeval x p) * (f t) ^ n = f (t * z) := by
  by_cases h0 : p = 0
  · exact ⟨0, by simp [h0]⟩
  have hdeg := (natDegree_lt_iff_degree_lt h0).mpr hp
  let z := ∑ i ∈ Finset.range n, algebraMap R A (p.coeff i) * e ^ i * t ^ (n - i - 1)
  refine ⟨z, ?_⟩
  rw [aeval_eq_sum_range' hdeg, Finset.sum_mul, map_mul]
  simp only [z, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he (k : ℕ) : x ^ k * f t ^ k = f e ^ k := by rw [← mul_pow, h]
  simp only [map_mul, map_pow, f.commutes, Algebra.smul_def]
  calc algebraMap R D (p.coeff i) * x ^ i * f t ^ n =
      algebraMap R D (p.coeff i) * (x ^ i * f t ^ i) * (f t ^ (n - i - 1) * f t) := by
        nth_rw 1 [show n = i + ((n-i-1) + 1) by omega, pow_add, pow_succ]
        ring
    _ = _ := by rw [he]; ring
/-- The extended section has a numerator congruent to the prescribed leading
coefficient modulo the local parameter. Its expression as a polynomial in
the simple principal part also gives regularity away from the poles of that part. -/
theorem pole_data_eventually (f : A →ₐ[R] D) (g : B →ₐ[R] D)
    [IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range))]
    (t e : A) (x : D) (hx : x * f t = f e) :
    ∃ k : ℕ, ∀ n ≥ k, ∃ (p : R[X]) (a z : A) (b : B),
      g b = x ^ n - aeval x p - f a ∧ g b * (f t) ^ n = f (e ^ n + t * z) := by
  obtain ⟨k,hk⟩ := pole_sections_eventually f g x
  refine ⟨k+1, fun n hnk ↦ ?_⟩
  obtain ⟨p,a,b,hp,hab⟩ := hk n (by omega)
  have hn : 0 < n := by omega
  obtain ⟨z,hz⟩ := clear_lower_terms f hx p hp
  have hh : g b = x ^ n - aeval x p - f a := by rw [hab]; abel
  refine ⟨p,a,-z-a*t^(n-1),b,hh,?_⟩
  rw [hh, sub_mul, sub_mul, ← mul_pow, hx, hz]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  have he : f t ^ n = f t ^ (n-1) * f t := by
    nth_rw 1 [show n = (n-1)+1 by omega, pow_succ]
  rw [he]
  ring
end
end PencilSections
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
