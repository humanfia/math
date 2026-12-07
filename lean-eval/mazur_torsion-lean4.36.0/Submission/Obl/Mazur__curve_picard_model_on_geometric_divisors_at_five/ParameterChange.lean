import Mathlib
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace ParameterChange
open Polynomial
open scoped Polynomial
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsDomain R]
abbrev monomialChange (n : ℕ) : R[X][X] →+* R[X][X] :=
  eval₂RingHom (Polynomial.mapRingHom (C : R →+* R[X])) (X ^ n - C X)
theorem eventually_monic (p : R[X][X]) (hp : p.Monic) : ∃ k : ℕ, ∀ n ≥ k, (monomialChange n p).Monic := by
  let D := p.natDegree
  let B := (Finset.range D).sup fun i ↦ (p.coeff i).natDegree
  refine ⟨B + 1,fun n hn ↦ ?_⟩
  have hn' : 0 < n := by omega
  let S : R[X][X] := X ^ n - C X
  let W (i : ℕ) : R[X][X] := (p.coeff i).map C * S^i
  have he : monomialChange n p = S^D + ∑ i ∈ Finset.range D,W i := by
    calc _ = monomialChange n (X^D + ∑ i ∈ Finset.range D, C (p.coeff i) * X^i) := congrArg _ hp.as_sum
         _ = _ := by simp [monomialChange,S,W,Polynomial.eval₂RingHom,eval₂_finsetSum]
  rw [he]
  have hS : S.Monic := monic_X_pow_sub_C _ hn'.ne'
  apply (hS.pow D).add_of_left
  apply (degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr ((hS.pow D).ne_zero)))).mpr
  intro i hi
  apply degree_lt_degree
  have hcoef : (p.coeff i).natDegree < n := lt_of_le_of_lt (Finset.le_sup (f := fun i ↦ (p.coeff i).natDegree) hi) (by omega : B < n)
  have hdeg : S.natDegree = n := natDegree_X_pow_sub_C _
  calc (W i).natDegree ≤ ((p.coeff i).map (C : R →+* R[X])).natDegree + (S^i).natDegree := natDegree_mul_le
       _ ≤ (p.coeff i).natDegree + i*n := by rw [natDegree_pow,hdeg]; exact Nat.add_le_add_right natDegree_map_le _
       _ < (i+1)*n := by rw [Nat.add_mul,one_mul]; omega
       _ ≤ D*n := Nat.mul_le_mul_right _ (Finset.mem_range.mp hi)
       _ = (S^D).natDegree := by rw [natDegree_pow,hdeg]
variable {M : Type u} [CommRing M] [Algebra R M]
omit [IsDomain R] in
theorem finite_of_coordinate_integral (t u : M) (ht : (aeval (R := R) t).toRingHom.Finite)
    (hu : let := (aeval (R := R) u).toRingHom.toAlgebra; IsIntegral R[X] t) :
    (aeval (R := R) u).toRingHom.Finite := by
  let α := (aeval (R := R) u).toRingHom
  let := α.toAlgebra
  have : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := M)
    fun r ↦ ((aeval u).commutes r).symm
  let D := Algebra.adjoin R[X] ({t} : Set M)
  let z : D := ⟨t,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have : Module.Finite R[X] D := Algebra.finite_adjoin_simple_of_isIntegral hu
  let σ : R[X] →+* D := eval₂RingHom ((algebraMap R[X] D).comp C) z
  have hσ : D.val.toRingHom.comp σ = (aeval (R := R) t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      change ((eval₂ ((algebraMap R[X] D).comp C) z (C r) : D) : M) = aeval t (C r)
      rw [eval₂_C,aeval_C]
      exact (IsScalarTower.algebraMap_apply R R[X] M r).symm
    · simp [σ,z]
  have hD : (algebraMap D M).Finite := RingHom.Finite.of_comp_finite (f := σ) (hσ ▸ ht)
  have : Module.Finite D M := RingHom.finite_algebraMap.mp hD
  exact RingHom.finite_algebraMap.mpr (Module.Finite.trans D M)
omit [IsDomain R] in
theorem change_eval (t g : M) (n : ℕ) (p : R[X][X]) :
    eval₂ (aeval (R := R) (t^n-g)).toRingHom t (monomialChange n p) =
    eval₂ (aeval (R := R) t).toRingHom g p := by
  let u := t^n - g
  let e := eval₂RingHom (aeval (R := R) u).toRingHom t
  have he : e.comp (Polynomial.mapRingHom (C : R →+* R[X])) = (aeval t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [e]
    · simp [e]
  change e (eval₂ _ (X^n-C X) p) = _
  rw [p.hom_eval₂,he]
  congr 1
  simp [e,u]
/-- If t is a finite parameter and g is any function, every sufficiently high
power of t minus g is again a finite parameter. -/
theorem eventually_finite (t g : M) (h : (aeval (R := R) t).toRingHom.Finite) :
    ∃ k : ℕ, ∀ n ≥ k, (aeval (R := R) (t^n - g)).toRingHom.Finite := by
  obtain ⟨p,hp,hg⟩ : ∃ p : R[X][X], p.Monic ∧ eval₂ (aeval (R := R) t).toRingHom g p = 0 := by
    let := (aeval (R := R) t).toRingHom.toAlgebra
    have : Module.Finite R[X] M := h
    exact Algebra.IsIntegral.isIntegral g
  obtain ⟨k,hk⟩ := eventually_monic p hp
  refine ⟨k,fun n hn ↦ finite_of_coordinate_integral t _ h ?_⟩
  exact ⟨monomialChange n p,hk n hn,(change_eval t g n p).trans hg⟩
end
end ParameterChange
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
