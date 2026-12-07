import Mathlib
namespace Submission.Obl.Mazur__x1_eleven_rational_ordinates
open Polynomial NumberField Module
open scoped Matrix
noncomputable section
def F (R : Type*) [CommRing R] : R[X] := X ^ 3 + 2 * X ^ 2 - 2
theorem F_monic (R : Type*) [CommRing R] [Nontrivial R] : (F R).Monic := by
  unfold F
  monicity <;> norm_num
theorem F_degree (R : Type*) [CommRing R] [Nontrivial R] : (F R).natDegree = 3 := by
  unfold F
  compute_degree!
theorem F_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (F R).map f = F S := by norm_num [F]
theorem F_irreducible : Irreducible (F ℚ) := by
  rw [← F_map (algebraMap ℤ ℚ), ← (F_monic ℤ).irreducible_iff_irreducible_map_fraction_map]
  apply (F_monic ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) (F ℤ)
  rw [F_map]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [F_degree]; decide
  · intro x
    simp only [IsRoot.def, F, eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_ofNat]
    fin_cases x <;> decide
scoped instance : Fact (Irreducible (F ℚ)) := ⟨F_irreducible⟩
abbrev K := AdjoinRoot (F ℚ)
def rho : K := AdjoinRoot.root (F ℚ)
def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis (F_monic ℚ).ne_zero
def basisK : Basis (Fin 3) ℚ K :=
  pb.basis.reindex (finCongr (F_degree ℚ))
theorem basisK_apply (i : Fin 3) : basisK i = rho ^ (i : ℕ) := by
  simp only [basisK, Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
theorem finrank_K : finrank ℚ K = 3 := by simp [finrank_eq_card_basis basisK]
scoped instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis basisK
theorem rho_relation : rho ^ 3 + 2 * rho ^ 2 - 2 = 0 := by
  calc
    _ = aeval rho (F ℚ) := by simp only [F, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X]
    _ = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
theorem rho_integral : IsIntegral ℤ rho := by
  refine ⟨F ℤ, F_monic ℤ, ?_⟩
  simpa [F] using rho_relation
def pi : 𝓞 K := ⟨rho, rho_integral⟩
theorem pi_relation : pi ^ 3 + 2 * pi ^ 2 - 2 = 0 := by
  apply Subtype.ext
  exact rho_relation
def rhoMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,2; 1,0,0; 0,1,-2]
theorem leftMul_rho : Algebra.leftMulMatrix basisK rho = rhoMatrix := by
  classical
  have h0 : rho * basisK 0 = basisK 1 := by norm_num [basisK_apply]
  have h1 : rho * basisK 1 = basisK 2 := by norm_num [basisK_apply]; ring
  have h2 : rho * basisK 2 = (2 : ℚ) • basisK 0 - (2 : ℚ) • basisK 2 := by
    norm_num [basisK_apply, Algebra.smul_def]
    linear_combination rho_relation
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j <;> fin_cases i <;> norm_num [Fin.isValue, h0, h1, h2, rhoMatrix, Finsupp.single_apply]
theorem norm_linear (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * rho) =
      a^3 - 2*a^2*b + 2*b^3 := by
  rw [Algebra.norm_eq_matrix_det basisK, map_add, map_mul, AlgHom.commutes,
    AlgHom.commutes, leftMul_rho, Matrix.det_fin_three]
  simp [Algebra.algebraMap_eq_smul_one, rhoMatrix]
  ring
theorem discr_powers : Algebra.discr ℚ (fun i : Fin 3 ↦ rho ^ (i : ℕ)) = -44 := by
  have hM : Algebra.traceMatrix ℚ (fun i : Fin 3 ↦ rho ^ (i : ℕ)) =
      !![3,-2,4; -2,4,-2; 4,-2,0] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add,
      Algebra.trace_eq_matrix_trace basisK, map_pow, leftMul_rho]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.isValue, rhoMatrix, Matrix.trace,
      Matrix.diag, Fin.sum_univ_three, pow_succ, Matrix.mul_apply]
  rw [Algebra.discr_def, hM]
  norm_num [Matrix.det_fin_three]
open scoped nonZeroDivisors
open NumberField.InfinitePlace
private def integralB : Basis (Fin 3) ℤ (𝓞 K) :=
  finBasisOfFinrankEq _ _ ((RingOfIntegers.rank K).trans finrank_K)
private def powers : Fin 3 → 𝓞 K := fun i ↦ pi ^ (i : ℕ)
private def indexDet : ℤ := (integralB.toMatrix powers).det
private theorem discr_index : -44 = indexDet ^ 2 * NumberField.discr K := by
  have ht : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ powers) =
      Algebra.traceMatrix ℚ (fun i : Fin 3 ↦ rho ^ (i : ℕ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    exact (Algebra.trace_localization ℤ ℤ⁰ (Sₘ := K) (powers i * powers j)).symm
  have hd : Algebra.discr ℤ powers = -44 := by
    apply (Int.cast_injective (α := ℚ))
    change (algebraMap ℤ ℚ) (Algebra.traceMatrix ℤ powers).det = _
    rw [RingHom.map_det, ht, ← Algebra.discr_def, discr_powers]
    norm_num
  rw [← hd, ← NumberField.discr_eq_discr K integralB]
  simpa only [indexDet, Basis.toMatrix_map_vecMul] using
    (Algebra.discr_of_matrix_vecMul integralB (integralB.toMatrix powers))
private theorem discr_neg : NumberField.discr K < 0 := by
  by_contra! h
  linarith [discr_index, mul_nonneg (sq_nonneg indexDet) h]
theorem complexPlaces_K : nrComplexPlaces K = 1 := by
  have hdeg := card_add_two_mul_card_eq_rank K
  rw [finrank_K] at hdeg
  have hs := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg discr_neg] at hs
  by_contra hn
  have hz : nrComplexPlaces K = 0 := by omega
  norm_num [hz] at hs
private theorem discr_lt_neg_eleven : NumberField.discr K < -11 := by
  have hl := NumberField.abs_discr_ge' K
  rw [finrank_K, complexPlaces_K, Nat.factorial_succ, Nat.factorial_succ] at hl
  norm_num [abs_of_neg discr_neg] at hl
  have hp : 0 < Real.pi := Real.pi_pos
  by_contra! h
  have hr : (NumberField.discr K : ℝ) ≥ -11 := by exact_mod_cast h
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hs : (3:ℝ)^2 < Real.pi^2 := by gcongr
  field_simp at hl
  nlinarith
private theorem index_unit : IsUnit indexDet := by
  rw [Int.isUnit_iff]
  have h := discr_index
  have hl := discr_lt_neg_eleven
  have hn : indexDet ≠ 0 := by rintro hz; simp [hz] at h
  by_contra! hu
  have hsq : 4 ≤ indexDet ^ 2 := by
    rcases (show indexDet ≤ -2 ∨ 2 ≤ indexDet by omega) with h | h <;> nlinarith
  nlinarith [mul_nonneg (show 0 ≤ indexDet^2 - 4 by omega) (show 0 ≤ -NumberField.discr K by omega)]
theorem discr_K : NumberField.discr K = -44 := by
  have h := discr_index
  rcases Int.isUnit_iff.mp index_unit with hd | hd <;> simpa [hd] using h.symm
scoped instance : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [finrank_K, complexPlaces_K, discr_K]
  norm_num
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
private def basisO : Basis (Fin 3) ℤ (𝓞 K) :=
  integralB.map ((integralB.toMatrix powers).toLinearEquiv integralB index_unit)
private theorem basisO_apply (i : Fin 3) : basisO i = powers i := by
  change (integralB.toMatrix powers).toLin integralB integralB (integralB i) = powers i
  rw [Basis.toMatrix_eq_toMatrix_constr,
    Matrix.toLin_toMatrix, Basis.constr_basis]
theorem integral_coordinates (x : 𝓞 K) :
    ∃ a b c : ℤ, x = a + b * pi + c * pi^2 := by
  have h := basisO.sum_repr x
  simp only [Fin.sum_univ_three, basisO_apply, powers] at h
  exact ⟨_, _, _, by simpa [zsmul_eq_mul] using h.symm⟩
end
end Submission.Obl.Mazur__x1_eleven_rational_ordinates
