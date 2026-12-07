import Mathlib
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
namespace Conductor35
open Polynomial NumberField Module
open scoped Matrix nonZeroDivisors
noncomputable section
def polynomial (R : Type*) [CommRing R] : R[X] := X^3+2*X-2
theorem monic (R : Type*) [CommRing R] [Nontrivial R] : (polynomial R).Monic := by
  unfold polynomial
  monicity!
theorem degree (R : Type*) [CommRing R] [Nontrivial R] : (polynomial R).natDegree = 3 := by
  unfold polynomial
  compute_degree!
private theorem poly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (polynomial R).map f = polynomial S := by simp [polynomial]
theorem irreducible : Irreducible (polynomial ℚ) := by
  rw [← poly_map (algebraMap ℤ ℚ), ← (monic ℤ).irreducible_iff_irreducible_map_fraction_map]
  apply (monic ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) (polynomial ℤ)
  rw [poly_map]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree]; decide
  · intro x
    simp only [IsRoot.def, polynomial, eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_ofNat]
    revert x
    decide
scoped instance : Fact (Irreducible (polynomial ℚ)) := ⟨irreducible⟩
abbrev L := AdjoinRoot (polynomial ℚ)
def theta : L := AdjoinRoot.root _
def basis : Basis (Fin 3) ℚ L :=
  (AdjoinRoot.powerBasis (monic ℚ).ne_zero).basis.reindex (finCongr (degree ℚ))
private theorem basis_apply (i : Fin 3) : basis i = theta^(i : ℕ) := by
  simp only [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl
theorem dim : finrank ℚ L = 3 := by simp [finrank_eq_card_basis basis]
scoped instance : NumberField L where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis basis
theorem theta_cubic : theta^3+2*theta-2=0 := by
  calc
    _ = aeval theta (polynomial ℚ) := by simp only [polynomial,map_add,map_pow,map_sub,map_mul,map_ofNat,aeval_X]
    _ = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
def primeTwo : 𝓞 L := ⟨theta, polynomial ℤ, monic ℤ, by simpa [polynomial] using theta_cubic⟩
theorem primeTwo_cubic : primeTwo^3+2*primeTwo-2=0 := Subtype.ext theta_cubic
private def companion : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,2; 1,0,-2; 0,1,0]
private theorem left_theta : Algebra.leftMulMatrix basis theta = companion := by
  have h0 : theta * basis 0 = basis 1 := by norm_num [basis_apply]
  have h1 : theta * basis 1 = basis 2 := by norm_num [basis_apply]; ring
  have h2 : theta * basis 2 = (2 : ℚ) • basis 0 - (2 : ℚ) • basis 1 := by
    norm_num [basis_apply, Algebra.smul_def]
    linear_combination theta_cubic
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j <;> fin_cases i <;> norm_num [h0,h1,h2,companion,Finsupp.single_apply]
theorem norm_theta : Algebra.norm ℚ theta = 2 := by
  rw [Algebra.norm_eq_matrix_det basis,left_theta]
  norm_num [Matrix.det_fin_three,companion]
theorem sigma_eq : (theta^2+2)^2 = 2*theta^2+2*theta+4 := by
  linear_combination theta*theta_cubic
theorem norm_shift (a b : ℚ) : Algebra.norm ℚ
    (algebraMap ℚ L a + algebraMap ℚ L b*(theta^2+2)^2) =
    a^3+4*a^2*b-16*a*b^2+16*b^3 := by
  have hs : Algebra.leftMulMatrix basis ((theta^2+2)^2) =
      !![4,4,4;2,0,0;2,2,0] := by
    rw [sigma_eq]
    simp only [map_add,map_mul,map_pow,map_ofNat,left_theta]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [companion,Fin.sum_univ_three,
      Matrix.mul_apply,Matrix.one_apply,Matrix.ofNat_apply,pow_two]
  rw [Algebra.norm_eq_matrix_det basis,map_add,map_mul,AlgHom.commutes,AlgHom.commutes,hs]
  simp [Matrix.det_fin_three,Algebra.algebraMap_eq_smul_one]
  ring
private theorem discr_powers : Algebra.discr ℚ (fun i : Fin 3 ↦ theta^(i : ℕ)) = -140 := by
  have ht : Algebra.traceMatrix ℚ (fun i : Fin 3 ↦ theta^(i : ℕ)) =
      !![3,0,-4;0,-4,6;-4,6,8] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,← pow_add,
      Algebra.trace_eq_matrix_trace basis,map_pow,left_theta]
    fin_cases i <;> fin_cases j <;> norm_num [companion,Matrix.trace,Matrix.diag,
      Fin.sum_univ_three,pow_succ,Matrix.mul_apply]
  rw [Algebra.discr_def,ht]
  norm_num [Matrix.det_fin_three]
private theorem discr_index : ∃ d : ℤ, -140 = d^2*NumberField.discr L := by
  let B := finBasisOfFinrankEq ℤ (𝓞 L) ((RingOfIntegers.rank L).trans dim)
  let v : Fin 3 → 𝓞 L := fun i ↦ primeTwo^(i : ℕ)
  refine ⟨(B.toMatrix v).det, ?_⟩
  have ht : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i : Fin 3 ↦ theta^(i : ℕ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    exact (Algebra.trace_localization ℤ ℤ⁰ (Sₘ := L) (v i * v j)).symm
  have hd : Algebra.discr ℤ v = -140 := by
    apply (Int.cast_injective (α := ℚ))
    change (algebraMap ℤ ℚ) (Algebra.traceMatrix ℤ v).det = _
    rw [RingHom.map_det,ht,← Algebra.discr_def,discr_powers]
    norm_num
  rw [← hd,← NumberField.discr_eq_discr L B]
  simpa only [Basis.toMatrix_map_vecMul] using Algebra.discr_of_matrix_vecMul B (B.toMatrix v)
theorem discr_bounds : -140 ≤ NumberField.discr L ∧ NumberField.discr L < 0 := by
  obtain ⟨d,hd⟩ := discr_index
  have hn : NumberField.discr L < 0 := by
    by_contra! hh
    linarith [mul_nonneg (sq_nonneg d) hh]
  have hd' : d^2 ≥ 1 := by
    have h : d ≠ 0 := by rintro rfl; simp at hd
    have := sq_pos_of_ne_zero h
    omega
  exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd') hn.le],hn⟩
open NumberField.InfinitePlace
theorem complex_places : nrComplexPlaces L = 1 := by
  have h := card_add_two_mul_card_eq_rank L
  rw [dim] at h
  have hs := sign_discr L
  rw [Int.sign_eq_neg_one_of_neg discr_bounds.2] at hs
  by_contra hn
  have h0 : nrComplexPlaces L = 0 := by omega
  norm_num [h0] at hs
theorem norm_primeTwo : (Ideal.span {primeTwo}).absNorm = 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hn : Algebra.norm ℤ primeTwo = 2 := by
    apply Int.cast_injective (α := ℚ)
    exact (Algebra.norm_localization ℤ ℤ⁰ (Sₘ := L) primeTwo).symm.trans norm_theta
  rw [hn]; decide
/-- Reduction to the prime field when the ideal has prime absolute norm. -/
noncomputable def reducePrime (I : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime) (h : I.absNorm = p) :
    (𝓞 L ⧸ I) ≃+* ZMod p := by
  have hc : Nat.card (𝓞 L ⧸ I) = p := (Ideal.absNorm_eq_natCard I).symm.trans h
  have := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero : Nat.card (𝓞 L ⧸ I) ≠ 0)
  letI := Fintype.ofFinite (𝓞 L ⧸ I)
  exact (ZMod.ringEquivOfPrime _ hp (Nat.card_eq_fintype_card.symm.trans hc)).symm
/-- Minkowski's bound is less than four. The ideal above two is generated by θ,
and there is no ideal of norm three because θ³+2θ−2 has no root modulo three. -/
scoped instance : IsPrincipalIdealRing (𝓞 L) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro J hJ
  let I : Ideal (𝓞 L) := J
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors J
  rw [dim,complex_places] at hJ
  norm_num [Nat.factorial_succ] at hJ
  have hdisc : |(NumberField.discr L : ℝ)| < 12^2 := by
    rw [abs_of_neg (by exact_mod_cast discr_bounds.2)]
    have hb : (-140:ℝ) ≤ NumberField.discr L := by exact_mod_cast discr_bounds.1
    linarith
  have hroot := (Real.sqrt_lt' (by norm_num : (0:ℝ)<12)).mpr hdisc
  have hbound : (I.absNorm : ℝ) < 4 := by
    apply lt_of_le_of_lt hJ
    have hp := Real.pi_gt_three
    field_simp
    nlinarith
  have hsmall : I.absNorm < 4 := by exact_mod_cast hbound
  change 0 < I.absNorm at hpos
  change Submodule.IsPrincipal I
  rcases (show I.absNorm = 1 ∨ I.absNorm = 2 ∨ I.absNorm = 3 by omega) with h | h | h
  · rw [Ideal.absNorm_eq_one_iff.mp h]
    exact ⟨1, by simp⟩
  · let e := reducePrime I (by decide : Nat.Prime 2) h
    let f := e.toRingHom.comp (Ideal.Quotient.mk I)
    have hθ := congrArg f primeTwo_cubic
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at hθ
    have h0 : f primeTwo = 0 := by
      have htest : ∀ x : ZMod 2, x^3+2*x-2=0 → x=0 := by decide
      exact htest _ hθ
    have hmem : primeTwo ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h0.trans (map_zero e).symm))
    obtain ⟨J',hJ'⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hmem)
    have hN := congrArg Ideal.absNorm hJ'
    rw [norm_primeTwo,map_mul,h] at hN
    have h1 : J'.absNorm = 1 := by omega
    rw [Ideal.absNorm_eq_one_iff.mp h1,Ideal.mul_top] at hJ'
    exact ⟨primeTwo,hJ'.symm⟩
  · let f := (reducePrime I (by decide : Nat.Prime 3) h).toRingHom.comp (Ideal.Quotient.mk I)
    have he := congrArg f primeTwo_cubic
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at he
    exact False.elim ((show ∀ x : ZMod 3, x^3+2*x-2 ≠ 0 by decide) _ he)
end
end Conductor35
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
