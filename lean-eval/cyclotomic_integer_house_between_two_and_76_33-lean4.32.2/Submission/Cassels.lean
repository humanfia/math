import Submission.CyclotomicRepresentation
import Submission.OrbitMoments
import Mathlib.Analysis.Fourier.ZMod

namespace Submission.Cassels

open NumberField
open scoped ZMod
open AddChar ZMod

lemma phaseExponent_coprime {p m : ℕ} (hpm : p ∣ m) (k : ℕ) :
    Nat.Coprime (1 + k * m) (p * m) := by
  obtain ⟨t, rfl⟩ := hpm
  have hp : Nat.Coprime (1 + k * (p * t)) p := by
    rw [show 1 + k * (p * t) = 1 + p * (k * t) by ring]
    exact (Nat.coprime_add_mul_left_left 1 p (k * t)).2 (Nat.coprime_one_left p)
  have hm : Nat.Coprime (1 + k * (p * t)) (p * t) :=
    (Nat.coprime_add_mul_right_left 1 (p * t) k).2 (Nat.coprime_one_left (p * t))
  exact hp.mul_right hm

/-- An automorphism which fixes `ζ ^ p` and rotates the residue classes modulo `p`. -/
noncomputable def phaseAut
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) (k : ℕ) : K ≃ₐ[ℚ] K :=
  IsCyclotomicExtension.fromZetaAut
    ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow_of_coprime
      (1 + k * m) (phaseExponent_coprime hpm k))
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p * m)))

lemma phaseAut_zeta
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) (k : ℕ) :
    phaseAut p m hpm k (IsCyclotomicExtension.zeta (p * m) ℚ K) =
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ (1 + k * m) := by
  exact IsCyclotomicExtension.fromZetaAut_spec _ _

lemma phaseAut_zeta_pow_p
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) (k : ℕ) :
    phaseAut p m hpm k (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) =
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ p := by
  rw [map_pow, phaseAut_zeta, ← pow_mul,
    show (1 + k * m) * p = p + (p * m) * k by ring, pow_add, pow_mul,
    (IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow_eq_one, one_pow, mul_one]

lemma phaseAut_eval₂_zeta_pow_p
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) (k : ℕ) (f : Polynomial ℤ) :
    phaseAut p m hpm k
        (f.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) =
      f.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) := by
  change (phaseAut p m hpm k).toRingHom
      (f.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) = _
  rw [Polynomial.hom_eval₂]
  have hfix := phaseAut_zeta_pow_p (K := K) p m hpm k
  change (phaseAut p m hpm k).toRingHom
      (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = _ at hfix
  rw [hfix]
  congr 1
  ext z
  simp

lemma sum_range_eq_sum_zmod {p : ℕ} [NeZero p]
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ r ∈ Finset.range p, f r = ∑ r : ZMod p, f r.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
      rw [← Fin.sum_univ_eq_sum_range]
      change (∑ i : Fin (p + 1), f i.val) = ∑ i : Fin (p + 1), f i.val
      rfl

lemma phaseAut_residue_summand
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) (k r : ℕ) (f : Polynomial ℤ) :
    phaseAut p m hpm k
        (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) =
      (IsCyclotomicExtension.zeta (p * m) ℚ K ^ m) ^ (k * r) *
        (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) := by
  rw [map_mul, map_pow, phaseAut_zeta, phaseAut_eval₂_zeta_pow_p, ← pow_mul,
    show (1 + k * m) * r = r + m * (k * r) by ring, pow_add, pow_mul]
  ring

noncomputable def phaseRoot
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (ι : K →+* ℂ) : ℂ :=
  ι (IsCyclotomicExtension.zeta (p * m) ℚ K ^ m)

lemma phaseRoot_isPrimitive
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (ι : K →+* ℂ) : IsPrimitiveRoot (phaseRoot p m ι) p := by
  apply ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow
    (NeZero.pos (p * m)) (Nat.mul_comm p m)).map_of_injective
  exact ι.injective

noncomputable def residueCoeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (ι : K →+* ℂ) (r : ZMod p) : ℂ :=
  ι (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
    (CyclotomicRepresentation.residuePart p r.val f).eval₂ (algebraMap ℤ K)
      (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p))

noncomputable def residueBlock
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r : ZMod p) : K :=
  (CyclotomicRepresentation.residuePart p r.val f).eval₂ (algebraMap ℤ K)
    (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)

lemma normSq_residueCoeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (ι : K →+* ℂ) (r : ZMod p) :
    Complex.normSq (residueCoeff p m f ι r) =
      Complex.normSq (ι (residueBlock p m f r)) := by
  have hpow : (ι (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val)) ^ (p * m) = 1 := by
    rw [← map_pow, ← pow_mul, show r.val * (p * m) = (p * m) * r.val by ring,
      pow_mul, (IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow_eq_one, one_pow, map_one]
  have hnorm : ‖ι (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne (p * m))
  rw [residueCoeff, residueBlock, map_mul, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq, hnorm]
  norm_num

lemma phase_character_apply (p : ℕ) [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (k r : ZMod p) :
    ω ^ ((-k).val * r.val) =
      AddChar.zmodChar p hω.pow_eq_one (-(r * k)) := by
  rw [← AddChar.zmodChar_apply' hω.pow_eq_one]
  congr 1
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

lemma embedding_phaseAut_eq_fourier
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) (k : ZMod p) :
    ι (phaseAut p m hpm (-k).val β) =
      ∑ r : ZMod p,
        AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one (-(r * k)) *
          residueCoeff p m f ι r := by
  rw [← hβ, map_sum, map_sum]
  simp_rw [phaseAut_residue_summand]
  rw [sum_range_eq_sum_zmod]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_pow]
  change phaseRoot p m ι ^ ((-k).val * r.val) * residueCoeff p m f ι r =
    _ * residueCoeff p m f ι r
  rw [phase_character_apply p (phaseRoot_isPrimitive p m ι) k r]

theorem sum_normSq_dft {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, Complex.normSq (𝓕 Φ k) =
      N * ∑ j : ZMod N, Complex.normSq (Φ j) := by
  classical
  have hstar (a : ZMod N) :
      (starRingEnd ℂ) (ZMod.stdAddChar (-a)) = ZMod.stdAddChar a := by
    simp only [ZMod.stdAddChar_apply]
    rw [← Circle.coe_inv_eq_conj, map_neg_eq_inv]
    simp
  have hsum (t : ZMod N) :
      ∑ k : ZMod N, ZMod.stdAddChar (t * k) = if t = 0 then N else 0 := by
    split_ifs with ht
    · simp [ht]
    · simpa [mulShift_apply, mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
  have hsum' (t : ZMod N) :
      ∑ k : ZMod N, ZMod.stdAddChar (k * t) = if t = 0 then N else 0 := by
    simpa [mul_comm] using hsum t
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, ZMod.dft_apply, map_sum, map_mul,
    smul_eq_mul, hstar]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ k : ZMod N, ∑ j : ZMod N, ∑ i : ZMod N,
        ZMod.stdAddChar (j * k) * (starRingEnd ℂ) (Φ j) *
          (ZMod.stdAddChar (-(i * k)) * Φ i) =
        ∑ j : ZMod N, ∑ i : ZMod N,
          ((starRingEnd ℂ) (Φ j) * Φ i) *
            ∑ k : ZMod N, ZMod.stdAddChar ((j - i) * k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        ZMod.stdAddChar (j * k) * (starRingEnd ℂ) (Φ j) *
            (ZMod.stdAddChar (-(i * k)) * Φ i) =
            ((starRingEnd ℂ) (Φ j) * Φ i) *
              (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
        _ = ((starRingEnd ℂ) (Φ j) * Φ i) *
              ZMod.stdAddChar ((j - i) * k) := by
          rw [← map_add_eq_mul]
          congr 2
          ring
    _ = ∑ i : ZMod N, N * ((starRingEnd ℂ) (Φ i) * Φ i) := by
      simp [hsum', sub_eq_zero, mul_comm]

/-- Parseval for the Fourier transform defined by an arbitrary primitive complex root. -/
theorem sum_normSq_zmodChar {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, Complex.normSq
        (∑ j : ZMod N, AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j) =
      N * ∑ j : ZMod N, Complex.normSq (Φ j) := by
  classical
  let χ : AddChar (ZMod N) ℂ := AddChar.zmodChar N hω.pow_eq_one
  have hχ_primitive : χ.IsPrimitive := by
    simpa [χ] using AddChar.zmodChar_primitive_of_primitive_root N hω
  have hstar (a : ZMod N) :
      (starRingEnd ℂ) (χ (-a)) = χ a := by
    have hpow : (χ (-a)) ^ N = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    have hnorm : ‖χ (-a)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne N)
    have hnormSq : Complex.normSq (χ (-a)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hinv : (χ (-a))⁻¹ = (starRingEnd ℂ) (χ (-a)) := by
      rw [Complex.inv_def, hnormSq]
      simp
    rw [← hinv, ← map_neg_eq_inv]
    simp
  have hsum (t : ZMod N) :
      ∑ k : ZMod N, χ (t * k) = if t = 0 then N else 0 := by
    split_ifs with ht
    · simp [ht]
    · simpa [mulShift_apply, mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (hχ_primitive ht)
  have hsum' (t : ZMod N) :
      ∑ k : ZMod N, χ (k * t) = if t = 0 then N else 0 := by
    simpa [mul_comm] using hsum t
  change ∑ k : ZMod N, Complex.normSq
      (∑ j : ZMod N, χ (-(j * k)) * Φ j) = _
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, hstar]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ k : ZMod N, ∑ j : ZMod N, ∑ i : ZMod N,
        χ (j * k) * (starRingEnd ℂ) (Φ j) * (χ (-(i * k)) * Φ i) =
        ∑ j : ZMod N, ∑ i : ZMod N,
          ((starRingEnd ℂ) (Φ j) * Φ i) * ∑ k : ZMod N, χ ((j - i) * k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        χ (j * k) * (starRingEnd ℂ) (Φ j) * (χ (-(i * k)) * Φ i) =
            ((starRingEnd ℂ) (Φ j) * Φ i) * (χ (j * k) * χ (-(i * k))) := by
          ring
        _ = ((starRingEnd ℂ) (Φ j) * Φ i) * χ ((j - i) * k) := by
          rw [← map_add_eq_mul]
          congr 2
          ring
    _ = ∑ i : ZMod N, N * ((starRingEnd ℂ) (Φ i) * Φ i) := by
      simp [hsum', sub_eq_zero, mul_comm]

theorem sum_phase_normSq_eq
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    ∑ k : ZMod p, Complex.normSq (ι (phaseAut p m hpm (-k).val β)) =
      p * ∑ r : ZMod p, Complex.normSq (residueCoeff p m f ι r) := by
  simp_rw [embedding_phaseAut_eq_fourier p m hpm f hβ ι]
  exact sum_normSq_zmodChar (phaseRoot_isPrimitive p m ι) (residueCoeff p m f ι)

theorem sum_aut_normSq_eq_sum_residueCoeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    ∑ g : K ≃ₐ[ℚ] K, Complex.normSq (ι (g β)) =
      ∑ r : ZMod p, ∑ g : K ≃ₐ[ℚ] K,
        Complex.normSq (residueCoeff p m f (ι.comp g.toRingHom) r) := by
  let G := K ≃ₐ[ℚ] K
  let A : ℝ := ∑ g : G, Complex.normSq (ι (g β))
  let B : ℝ := ∑ r : ZMod p, ∑ g : G,
    Complex.normSq (residueCoeff p m f (ι.comp g.toRingHom) r)
  have hperm (τ : G) :
      ∑ g : G, Complex.normSq (ι (g (τ β))) = A := by
    change (∑ g : G, Complex.normSq (ι ((g * τ) β))) = A
    exact Equiv.sum_comp (Equiv.mulRight τ)
      (fun g : G => Complex.normSq (ι (g β)))
  have hleft :
      ∑ g : G, ∑ k : ZMod p,
          Complex.normSq (ι (g (phaseAut p m hpm (-k).val β))) =
        (p : ℝ) * A := by
    rw [Finset.sum_comm]
    calc
      ∑ k : ZMod p, ∑ g : G,
          Complex.normSq (ι (g (phaseAut p m hpm (-k).val β))) =
          ∑ _k : ZMod p, A := by
        apply Finset.sum_congr rfl
        intro k _
        exact hperm (phaseAut p m hpm (-k).val)
      _ = (p : ℝ) * A := by simp
  have hphase :
      ∑ g : G, ∑ k : ZMod p,
          Complex.normSq (ι (g (phaseAut p m hpm (-k).val β))) =
        ∑ g : G, (p : ℝ) * ∑ r : ZMod p,
          Complex.normSq (residueCoeff p m f (ι.comp g.toRingHom) r) := by
    apply Finset.sum_congr rfl
    intro g _
    exact sum_phase_normSq_eq p m hpm f hβ (ι.comp g.toRingHom)
  have hright :
      ∑ g : G, (p : ℝ) * ∑ r : ZMod p,
          Complex.normSq (residueCoeff p m f (ι.comp g.toRingHom) r) =
        (p : ℝ) * B := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have htotal : (p : ℝ) * A = (p : ℝ) * B :=
    hleft.symm.trans (hphase.trans hright)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  change A = B
  exact mul_left_cancel₀ hp htotal

theorem absolute_moment_eq_sum_residueBlocks
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
      ∑ r : ZMod p, (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (residueBlock p m f r))‖ ^ 2 := by
  have hsum := sum_aut_normSq_eq_sum_residueCoeff p m hpm f hβ ι
  simp_rw [normSq_residueCoeff, Complex.normSq_eq_norm_sq] at hsum
  rw [hsum, Finset.mul_sum]
  simp

lemma residueBlock_isIntegral
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r : ZMod p) :
    IsIntegral ℤ (residueBlock (K := K) p m f r) := by
  rw [residueBlock]
  exact CyclotomicRepresentation.residuePart_eval₂_isIntegral (A := K)
    (((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isIntegral
      (NeZero.pos (p * m))).pow p) p r.val f

theorem card_nonzero_residueBlocks_le_five
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_house : house β < (76 : ℝ) / 33) (ι : K →+* ℂ) :
    Nat.card {r : ZMod p // residueBlock (K := K) p m f r ≠ 0} ≤ 5 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let support : Finset (ZMod p) :=
    Finset.univ.filter fun r => residueBlock (K := K) p m f r ≠ 0
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (residueBlock (K := K) p m f r))‖ ^ 2
  have hmoment :
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2 =
        ∑ r : ZMod p, moment r := by
    exact absolute_moment_eq_sum_residueBlocks p m hpm f hβ ι
  have heach (r : ZMod p) (hr : residueBlock (K := K) p m f r ≠ 0) :
      1 ≤ moment r := by
    exact OrbitMoments.one_le_absolute_second_moment
      (residueBlock_isIntegral (K := K) p m f r) hr ι
  have hcard_le : (support.card : ℝ) ≤ ∑ r : ZMod p, moment r := by
    calc
      (support.card : ℝ) = ∑ _r ∈ support, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ support, moment r := by
        apply Finset.sum_le_sum
        intro r hrmem
        exact heach r (Finset.mem_filter.mp hrmem).2
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)), moment r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (by exact Finset.filter_subset _ _)
        intro r _ _
        positivity
      _ = ∑ r : ZMod p, moment r := by rfl
  have hupper := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hβ_house ι
  have hsix : ∑ r : ZMod p, moment r < 6 := by
    rw [← hmoment]
    exact hupper.trans (by norm_num)
  have hcard_lt : (support.card : ℝ) < 6 := lt_of_le_of_lt hcard_le hsix
  have hcard_nat : support.card < 6 := by exact_mod_cast hcard_lt
  have hsupport : support.card ≤ 5 := by omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hsupport

end Submission.Cassels
