import Mathlib
namespace Submission.Obl.Mazur__x1_13_rational_abscissas.DescentField
noncomputable section
open Polynomial NumberField Module
open scoped Matrix nonZeroDivisors
/-- A generator whose integral power basis has discriminant −10816.
Its square is a root of the sextic of the curve. -/
def H (R : Type*) [CommRing R] : R[X] := X^6+2*X^5+3*X^4+4*X^3+4*X^2+2*X+1
theorem H_monic (R : Type*) [CommRing R] [Nontrivial R] : (H R).Monic := by
  unfold H; monicity <;> norm_num
theorem H_degree (R : Type*) [CommRing R] [Nontrivial R] : (H R).natDegree = 6 := by
  unfold H; compute_degree!
private theorem coprime_frobenius (d : ℕ) (h₁ : 1 ≤ d) (h₃ : d ≤ 3) :
    IsCoprime (H (ZMod 3)) (X^(3^d)-X) := by
  interval_cases d
  · refine ⟨1+2*X+2*X^2, 1+X+2*X^2+2*X^3+X^5, ?_⟩
    unfold H; ring_nf; reduce_mod_char
  · refine ⟨1+X+X^3+X^4+2*X^6+2*X^8, X^3+2*X^4+X^5, ?_⟩
    unfold H; ring_nf; reduce_mod_char
  · refine ⟨1+2*X^2+X^3+2*X^4+X^5+2*X^6+X^7+X^9+2*X^10+2*X^11+X^12+2*X^13+
        X^15+2*X^16+X^18+X^22+2*X^23+X^26, 2+X^4+2*X^5, ?_⟩
    unfold H; ring_nf; reduce_mod_char
theorem H_irreducible : Irreducible (H ℚ) := by
  have hmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (H R).map f = H S := by
    simp [H]
  rw [← hmap (algebraMap ℤ ℚ), ← (H_monic ℤ).irreducible_iff_irreducible_map_fraction_map]
  apply (H_monic ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) (H ℤ)
  rw [hmap]
  apply ((H_monic _).irreducible_iff_degree_lt (by
    intro h; simpa [h] using H_degree (ZMod 3))).2
  intro q hq hdiv
  by_contra hn
  have hpos := degree_pos_of_not_isUnit_of_dvd_monic (H_monic _) hn hdiv
  obtain ⟨r,hir,hr⟩ := exists_irreducible_of_natDegree_pos (natDegree_pos_iff_degree_pos.mpr hpos)
  have hdeg := natDegree_le_of_dvd hr (ne_zero_of_degree_gt hpos)
  rw [← natDegree_le_iff_degree_le, H_degree] at hq
  have hrc := coprime_frobenius r.natDegree hir.natDegree_pos (by omega)
  apply hir.not_isUnit (hrc.isUnit_of_dvd' (hr.trans hdiv) ?_)
  simpa only [Nat.card_zmod] using hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
scoped instance : Fact (Irreducible (H ℚ)) := ⟨H_irreducible⟩
abbrev K := AdjoinRoot (H ℚ)
def t : K := AdjoinRoot.root (H ℚ)
def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis (H_monic ℚ).ne_zero
def basisK : Basis (Fin 6) ℚ K := pb.basis.reindex (finCongr (H_degree ℚ))
theorem basisK_apply (i : Fin 6) : basisK i = t ^ (i : ℕ) := by
  simp only [basisK, Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
theorem finrank_K : finrank ℚ K = 6 := by simp [finrank_eq_card_basis basisK]
scoped instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis basisK
theorem t_relation : t^6 + 2*t^5 + 3*t^4 + 4*t^3 + 4*t^2 + 2*t + 1 = 0 := by
  have h : aeval t (H ℚ) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] using h
def tInt : 𝓞 K := ⟨t, H ℤ, H_monic ℤ, by simpa [H] using t_relation⟩
private def derivAt := 6*t^5+10*t^4+12*t^3+12*t^2+8*t+2
private def derivMatrix : Matrix (Fin 6) (Fin 6) ℚ :=
  !![2, -6, 2, 2, 2, -2; 8, -10, -2, 6, 6, -2; 12, -16, -2, 6, 14, -2;
     12, -12, -8, 6, 14, 6; 10, -6, -6, -2, 12, 8; 6, -2, -2, -2, 2, 8]
private theorem leftMul_deriv : Algebra.leftMulMatrix basisK derivAt = derivMatrix := by
  classical
  have hcol (j : Fin 6) : derivAt * basisK j = ∑ i : Fin 6, derivMatrix i j • basisK i := by
    fin_cases j <;>
      norm_num [derivAt, derivMatrix, basisK_apply, Fin.sum_univ_succ, Algebra.smul_def]
    · ring
    · linear_combination 6*t_relation
    · linear_combination (6*t-2)*t_relation
    · linear_combination (6*t^2-2*t-2)*t_relation
    · linear_combination (6*t^3-2*t^2-2*t-2)*t_relation
    · linear_combination (6*t^4-2*t^3-2*t^2-2*t+2)*t_relation
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hcol]
  simp [Finsupp.single_apply]
private def expandDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n+1, M => ∑ j : Fin (n+1), (-1)^(j:ℕ) * M 0 j * expandDet n (M.submatrix Fin.succ j.succAbove)
private theorem det_eq_expand (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : M.det = expandDet n M := by
  induction n with
  | zero => simp [expandDet]
  | succ n ih => rw [Matrix.det_succ_row_zero]; simp only [expandDet, ih]
private theorem norm_deriv : Algebra.norm ℚ derivAt = 10816 := by
  rw [Algebra.norm_eq_matrix_det basisK, leftMul_deriv]
  rw [det_eq_expand]
  decide +kernel
theorem discr_powers : Algebra.discr ℚ (fun i : Fin 6 ↦ t^(i:ℕ)) = -10816 := by
  have heval : aeval pb.gen (minpoly ℚ pb.gen).derivative = derivAt := by
    rw [show minpoly ℚ pb.gen = H ℚ from AdjoinRoot.minpoly_powerBasis_gen_of_monic (H_monic ℚ)]
    change aeval t (H ℚ).derivative = _
    norm_num [H,derivAt,derivative_mul,derivative_pow, map_ofNat]
    ring
  calc
    _ = Algebra.discr ℚ basisK := by
      rw [show (fun i : Fin 6 ↦ t^(i:ℕ)) = basisK from funext (fun i => (basisK_apply i).symm)]
    _ = Algebra.discr ℚ pb.basis := by rw [basisK, Basis.coe_reindex, Algebra.discr_reindex]
    _ = _ := by rw [Algebra.discr_powerBasis_eq_norm,finrank_K,heval,norm_deriv]; norm_num
open NumberField.InfinitePlace
scoped instance : IsTotallyComplex K where
  isComplex w := by
    apply not_isReal_iff_isComplex.mp
    intro hw
    let σ := embedding_of_isReal hw
    have ht : (σ t ^ 3 + σ t ^ 2 + σ t + 1)^2 + (σ t)^2 = 0 := by
      have ht : (t^3+t^2+t+1)^2 + t^2 = 0 := by linear_combination t_relation
      simpa using congrArg σ ht
    have hz : σ t = 0 := by nlinarith only [ht,sq_nonneg (σ t),sq_nonneg (σ t^3+σ t^2+σ t+1)]
    norm_num [hz] at ht
theorem complex_places : nrComplexPlaces K = 3 := by
  have h := IsTotallyComplex.finrank K
  rw [finrank_K] at h
  omega
private def intBasis : Basis (Fin 6) ℤ (𝓞 K) :=
  finBasisOfFinrankEq _ _ ((RingOfIntegers.rank K).trans finrank_K)
private def powers : Fin 6 → 𝓞 K := fun i ↦ tInt ^ (i : ℕ)
private def indexDet := (intBasis.toMatrix powers).det
private theorem discr_index : -10816 = indexDet^2 * NumberField.discr K := by
  have htrace : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ powers) =
      Algebra.traceMatrix ℚ (fun i : Fin 6 ↦ t^(i:ℕ)) := by
    ext i j
    exact (Algebra.trace_localization ℤ ℤ⁰ (Sₘ := K) (powers i * powers j)).symm
  have he : Algebra.discr ℤ powers = -10816 := by
    apply Int.cast_injective (α := ℚ)
    change (algebraMap ℤ ℚ) (Algebra.traceMatrix ℤ powers).det = _
    rw [RingHom.map_det,htrace,← Algebra.discr_def,discr_powers]
    norm_num
  rw [← he, ← NumberField.discr_eq_discr K intBasis]
  simpa only [indexDet,Basis.toMatrix_map_vecMul] using
    Algebra.discr_of_matrix_vecMul intBasis (intBasis.toMatrix powers)
theorem abs_discr_le : |NumberField.discr K| ≤ 10816 := by
  apply Int.le_of_dvd (by decide)
  have he := congrArg abs discr_index
  rw [abs_mul] at he
  exact ⟨|indexDet^2|, by simpa [mul_comm] using he⟩
theorem tInt_relation : tInt^6+2*tInt^5+3*tInt^4+4*tInt^3+4*tInt^2+2*tInt+1 = 0 := by
  apply Subtype.ext
  exact t_relation
private theorem exclude_small_norm (I : Ideal (𝓞 K)) (p : ℕ) (hp : p = 2 ∨ p = 3) :
    I.absNorm ≠ p := by
  classical
  intro h
  have hc : Nat.card ((𝓞 K) ⧸ I) = p := (Ideal.absNorm_eq_natCard I).symm.trans h
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hc.trans_ne hprime.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let e := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) hprime
    (Fintype.card_eq_nat_card.trans hc)).symm
  let φ := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hv : (φ tInt)^6+2*(φ tInt)^5+3*(φ tInt)^4+4*(φ tInt)^3+
      4*(φ tInt)^2+2*(φ tInt)+1 = 0 := by simpa only [map_add,map_mul,map_pow,map_ofNat,map_one,map_zero] using congrArg φ tInt_relation
  generalize φ tInt = z at hv
  rcases hp with rfl | rfl <;> fin_cases z <;> revert hv <;> decide
/-- The Minkowski bound is less than four, and the defining polynomial has
no root in either residue field of order two or three. -/
theorem principal : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  rw [finrank_K,complex_places] at hI
  have hs : Real.sqrt |(NumberField.discr K : ℝ)| ≤ 104 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    exact_mod_cast (show |NumberField.discr K| ≤ 104^2 from abs_discr_le)
  have hπ : 4/Real.pi ≤ (4/3 : ℝ) := by gcongr; exact Real.pi_gt_three.le
  have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < 4 := by
    apply lt_of_le_of_lt hI
    calc
      _ ≤ (4/3:ℝ)^3 * ((↑(Nat.factorial 6)/6^6 : ℝ) * 104) := by gcongr; norm_num
      _ < 4 := by norm_num [Nat.factorial]
  have hnat : (I : Ideal (𝓞 K)).absNorm < 4 := by exact_mod_cast hlt
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
  have heq : (I : Ideal (𝓞 K)).absNorm = 1 := by
    have h₂ := exclude_small_norm I 2 (Or.inl rfl)
    have h₃ := exclude_small_norm I 3 (Or.inr rfl)
    omega
  rw [Ideal.absNorm_eq_one_iff.mp heq]
  infer_instance
/-- The Gaussian subfield contributes a factor 4³ to the discriminant. -/
theorem sixty_four_dvd_discr : 64 ∣ (NumberField.discr K).natAbs := by
  let i := (t^3+t^2+t+1)/t
  have ht : t ≠ 0 := by intro ht; simpa [ht] using t_relation
  have hi : i^2 = -1 := by
    dsimp [i]; field_simp; linear_combination t_relation
  have hprim : IsPrimitiveRoot i 4 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide)
    · rw [show 4 = 2*2 by decide,pow_mul,hi]; norm_num
    · intro n hn hn'
      interval_cases n
      · intro h; rw [pow_one] at h; norm_num [h] at hi
      · rw [hi]; norm_num
      · rw [pow_succ,hi,neg_one_mul]
        intro h
        have : i = -1 := by linear_combination -h
        norm_num [this] at hi
  let F := IntermediateField.adjoin ℚ {i}
  have : IsCyclotomicExtension {4} ℚ F := hprim.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsCyclotomicExtension {2^(1+1)} ℚ F := this
  have hd : NumberField.discr F = -4 := by
    simpa using IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 F
  have hdeg : finrank ℚ F = 2 := (IsCyclotomicExtension.Rat.finrank 4 F).trans (by decide)
  have he := Module.finrank_mul_finrank ℚ F K
  rw [hdeg,finrank_K] at he
  have hrel : finrank F K = 3 := by omega
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K),
    hd,hrel]
  exact dvd_mul_left _ _
private theorem index_unit : IsUnit indexDet := by
  obtain ⟨k,hk⟩ := sixty_four_dvd_discr
  have h := congrArg Int.natAbs discr_index
  rw [Int.natAbs_mul,Int.natAbs_pow,hk] at h
  change 10816 = indexDet.natAbs^2*(64*k) at h
  have he : indexDet.natAbs^2*k = 169 := by linarith only [h]
  have hlow := NumberField.abs_discr_ge' K
  rw [finrank_K,complex_places,Int.cast_abs] at hlow
  have hlow' : (64:ℝ) < |(NumberField.discr K : ℝ)| := by
    apply lt_of_lt_of_le _ hlow
    have hp : (4/Real.pi)^6 < (2:ℝ)^6 := by
      gcongr
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    norm_num [Nat.factorial] at hp ⊢
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hp]
  have hlowZ : (64:ℤ) < (NumberField.discr K).natAbs := by
    rw [Int.natCast_natAbs]
    exact_mod_cast hlow'
  have hlowN : (64:ℕ) < (NumberField.discr K).natAbs := by exact_mod_cast hlowZ
  rw [hk] at hlowN
  have h2 : 2 ≤ k := by omega
  have hs : indexDet.natAbs < 13 := by
    by_contra! hg
    have : 13^2*2 ≤ indexDet.natAbs^2*k := by gcongr
    omega
  have hdvd : indexDet.natAbs ∣ 169 := ⟨indexDet.natAbs*k,by linarith only [he]⟩
  have hone : indexDet.natAbs = 1 := by
    generalize indexDet.natAbs = n at hs hdvd ⊢
    interval_cases n <;> first | rfl | norm_num at hdvd
  exact Int.isUnit_iff_natAbs_eq.mpr hone
/-- The powers through degree five of the chosen root are an integral basis. -/
def integralPowerBasis : PowerBasis ℤ (𝓞 K) where
  gen := tInt
  dim := 6
  basis := intBasis.map ((intBasis.toMatrix powers).toLinearEquiv intBasis index_unit)
  basis_eq_pow i := by
    change (intBasis.toMatrix powers).toLin intBasis intBasis (intBasis i) = powers i
    rw [Basis.toMatrix_eq_toMatrix_constr,Matrix.toLin_toMatrix,Basis.constr_basis]
theorem minpoly_integral_generator : minpoly ℤ integralPowerBasis.gen = H ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K integralPowerBasis.isIntegral_gen]
  change minpoly ℚ pb.gen = _
  rw [show minpoly ℚ pb.gen = H ℚ from AdjoinRoot.minpoly_powerBasis_gen_of_monic (H_monic ℚ)]
  simp [H]
end
end Submission.Obl.Mazur__x1_13_rational_abscissas.DescentField
