import Submission.Cassels

namespace Submission.Cassels

open NumberField
open scoped ZMod
open AddChar ZMod

noncomputable def badPhase (p m : ℕ) [Fact p.Prime] : ZMod p :=
  -((m : ZMod p)⁻¹)

noncomputable def excludedPhase (p m : ℕ) [Fact p.Prime] : ZMod p :=
  -badPhase p m

lemma squarefreePhaseExponent_coprime {p m : ℕ} [Fact p.Prime]
    (hpm : p.Coprime m) {k : ZMod p} (hk : k ≠ badPhase p m) :
    Nat.Coprime (1 + k.val * m) (p * m) := by
  have hm : Nat.Coprime (1 + k.val * m) m :=
    (Nat.coprime_add_mul_right_left 1 m k.val).2 (Nat.coprime_one_left m)
  have hpprime : Nat.Prime p := Fact.out
  have hp : Nat.Coprime (1 + k.val * m) p := by
    apply Nat.Coprime.symm
    rw [hpprime.coprime_iff_not_dvd]
    intro hdiv
    have hz : ((1 + k.val * m : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + k.val * m) p).2 hdiv
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro hmz
      have hpdiv : p ∣ m := (ZMod.natCast_eq_zero_iff m p).1 hmz
      exact (hpprime.coprime_iff_not_dvd.mp hpm) hpdiv
    have hkbad : k = badPhase p m := by
      rw [badPhase]
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      have hkm : k * (m : ZMod p) = -1 := eq_neg_of_add_eq_zero_right hz
      calc
        k = (k * (m : ZMod p)) * (m : ZMod p)⁻¹ := by field_simp
        _ = -1 * (m : ZMod p)⁻¹ := by rw [hkm]
        _ = -(m : ZMod p)⁻¹ := by ring
    exact hk hkbad
  exact hp.mul_right hm

lemma neg_ne_badPhase_of_ne_excludedPhase {p m : ℕ} [Fact p.Prime]
    {k : ZMod p} (hk : k ≠ excludedPhase p m) : -k ≠ badPhase p m := by
  intro h
  apply hk
  calc
    k = -(-k) := by simp
    _ = -badPhase p m := by rw [h]
    _ = excludedPhase p m := rfl

noncomputable def squarefreePhaseAut
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p) (hk : k ≠ excludedPhase p m) : K ≃ₐ[ℚ] K :=
  IsCyclotomicExtension.fromZetaAut
    ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow_of_coprime
      (1 + (-k).val * m)
      (squarefreePhaseExponent_coprime hpm
        (neg_ne_badPhase_of_ne_excludedPhase hk)))
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p * m)))

lemma squarefreePhaseAut_zeta
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p) (hk : k ≠ excludedPhase p m) :
    squarefreePhaseAut p m hpm k hk (IsCyclotomicExtension.zeta (p * m) ℚ K) =
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ (1 + (-k).val * m) := by
  exact IsCyclotomicExtension.fromZetaAut_spec _ _

lemma squarefreePhaseAut_zeta_pow_p
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p) (hk : k ≠ excludedPhase p m) :
    squarefreePhaseAut p m hpm k hk
        (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) =
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ p := by
  rw [map_pow, squarefreePhaseAut_zeta, ← pow_mul,
    show (1 + (-k).val * m) * p = p + (p * m) * (-k).val by ring,
    pow_add, pow_mul, (IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow_eq_one,
    one_pow, mul_one]

lemma squarefreePhaseAut_eval₂_zeta_pow_p
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p) (hk : k ≠ excludedPhase p m)
    (f : Polynomial ℤ) :
    squarefreePhaseAut p m hpm k hk
        (f.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) =
      f.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) := by
  change (squarefreePhaseAut p m hpm k hk).toRingHom
      (f.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) = _
  rw [Polynomial.hom_eval₂]
  have hfix := squarefreePhaseAut_zeta_pow_p (K := K) p m hpm k hk
  change (squarefreePhaseAut p m hpm k hk).toRingHom
      (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = _ at hfix
  rw [hfix]
  congr 1
  ext z
  simp

lemma squarefreePhaseAut_residue_summand
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p) (hk : k ≠ excludedPhase p m)
    (r : ℕ) (f : Polynomial ℤ) :
    squarefreePhaseAut p m hpm k hk
        (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) =
      (IsCyclotomicExtension.zeta (p * m) ℚ K ^ m) ^ ((-k).val * r) *
        (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) := by
  rw [map_mul, map_pow, squarefreePhaseAut_zeta,
    squarefreePhaseAut_eval₂_zeta_pow_p, ← pow_mul,
    show (1 + (-k).val * m) * r = r + m * ((-k).val * r) by ring,
    pow_add, pow_mul]
  ring

lemma embedding_squarefreePhaseAut_eq_fourier
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) (k : ZMod p) (hk : k ≠ excludedPhase p m) :
    ι (squarefreePhaseAut p m hpm k hk β) =
      ∑ r : ZMod p,
        AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one (-(r * k)) *
          residueCoeff p m f ι r := by
  rw [← hβ, map_sum, map_sum]
  simp_rw [squarefreePhaseAut_residue_summand]
  rw [sum_range_eq_sum_zmod]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_pow]
  change phaseRoot p m ι ^ ((-k).val * r.val) * residueCoeff p m f ι r =
    _ * residueCoeff p m f ι r
  rw [phase_character_apply p (phaseRoot_isPrimitive p m ι) k r]

theorem sum_squarefree_phase_normSq_eq
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    ∑ k : {k : ZMod p // k ≠ excludedPhase p m},
        Complex.normSq (ι (squarefreePhaseAut p m hpm k.1 k.2 β)) =
      p * ∑ r : ZMod p, Complex.normSq (residueCoeff p m f ι r) -
        Complex.normSq
          (∑ r : ZMod p,
            AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
                (-(r * excludedPhase p m)) * residueCoeff p m f ι r) := by
  classical
  let F : ZMod p → ℂ := fun k =>
    ∑ r : ZMod p,
      AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one (-(r * k)) *
        residueCoeff p m f ι r
  have hparseval : ∑ k : ZMod p, Complex.normSq (F k) =
      p * ∑ r : ZMod p, Complex.normSq (residueCoeff p m f ι r) := by
    exact sum_normSq_zmodChar (phaseRoot_isPrimitive p m ι) (residueCoeff p m f ι)
  have hsplit :
      (∑ k : {k : ZMod p // k ≠ excludedPhase p m}, Complex.normSq (F k.1)) +
          Complex.normSq (F (excludedPhase p m)) =
        ∑ k : ZMod p, Complex.normSq (F k) := by
    have hsub :
        ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase (excludedPhase p m),
            Complex.normSq (F k) =
          ∑ k : {k : ZMod p // k ≠ excludedPhase p m}, Complex.normSq (F k.1) :=
      Finset.sum_subtype
        ((Finset.univ : Finset (ZMod p)).erase (excludedPhase p m))
        (fun k => by simp) (fun k => Complex.normSq (F k))
    rw [← hsub]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  calc
    ∑ k : {k : ZMod p // k ≠ excludedPhase p m},
        Complex.normSq (ι (squarefreePhaseAut p m hpm k.1 k.2 β)) =
        ∑ k : {k : ZMod p // k ≠ excludedPhase p m}, Complex.normSq (F k.1) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [embedding_squarefreePhaseAut_eq_fourier p m hpm f hβ ι k.1 k.2]
    _ = p * ∑ r : ZMod p, Complex.normSq (residueCoeff p m f ι r) -
        Complex.normSq (F (excludedPhase p m)) := by linarith
    _ = _ := rfl

lemma sum_pairwise_sq_sub {I : Type*} [Fintype I] (a : I → ℝ) :
    ∑ i : I, ∑ j : I, (a i - a j) ^ 2 =
      2 * Fintype.card I * ∑ i : I, a i ^ 2 - 2 * (∑ i : I, a i) ^ 2 := by
  let S : ℝ := ∑ i : I, a i
  let Q : ℝ := ∑ i : I, a i ^ 2
  have hinner (i : I) : ∑ j : I, (a i - a j) ^ 2 =
      Fintype.card I * a i ^ 2 + Q - 2 * a i * S := by
    simp_rw [sub_sq]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    simp only [S, Q]
    ring_nf
  simp_rw [hinner]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hquad : ∑ i : I, (Fintype.card I : ℝ) * a i ^ 2 =
      Fintype.card I * Q := by rw [Finset.mul_sum]
  have hcross : ∑ i : I, 2 * a i * S = 2 * S ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hquad, hcross]
  simp only [S, Q]
  ring_nf

theorem sum_pairwise_normSq_sub {I : Type*} [Fintype I] (c : I → ℂ) :
    ∑ i : I, ∑ j : I, Complex.normSq (c i - c j) =
      2 * Fintype.card I * ∑ i : I, Complex.normSq (c i) -
        2 * Complex.normSq (∑ i : I, c i) := by
  calc
    ∑ i : I, ∑ j : I, Complex.normSq (c i - c j) =
        (∑ i : I, ∑ j : I, ((c i).re - (c j).re) ^ 2) +
          ∑ i : I, ∑ j : I, ((c i).im - (c j).im) ^ 2 := by
      simp_rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two,
        Finset.sum_add_distrib]
    _ = (2 * Fintype.card I * ∑ i : I, (c i).re ^ 2 -
          2 * (∑ i : I, (c i).re) ^ 2) +
        (2 * Fintype.card I * ∑ i : I, (c i).im ^ 2 -
          2 * (∑ i : I, (c i).im) ^ 2) := by
      rw [sum_pairwise_sq_sub (fun i => (c i).re),
        sum_pairwise_sq_sub (fun i => (c i).im)]
    _ = 2 * Fintype.card I * ∑ i : I, Complex.normSq (c i) -
        2 * Complex.normSq (∑ i : I, c i) := by
      simp_rw [Complex.normSq_apply, Finset.sum_add_distrib]
      have hre : (∑ i : I, c i).re = ∑ i : I, (c i).re := by simp
      have him : (∑ i : I, c i).im = ∑ i : I, (c i).im := by simp
      rw [hre, him]
      ring_nf

noncomputable def algebraicPhaseRoot
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K] : K :=
  IsCyclotomicExtension.zeta (p * m) ℚ K ^ m

lemma algebraicPhaseRoot_isPrimitive
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K] :
    IsPrimitiveRoot (algebraicPhaseRoot (K := K) p m) p := by
  exact (IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow
    (NeZero.pos (p * m)) (Nat.mul_comm p m)

noncomputable def algebraicPhaseChar
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K] : AddChar (ZMod p) K :=
  AddChar.zmodChar p (algebraicPhaseRoot_isPrimitive (K := K) p m).pow_eq_one

noncomputable def squarefreeCoeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r : ZMod p) : K :=
  algebraicPhaseChar (K := K) p m (-(r * excludedPhase p m)) *
    (IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
      residueBlock p m f r)

lemma embedding_squarefreeCoeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (ι : K →+* ℂ) (r : ZMod p) :
    ι (squarefreeCoeff (K := K) p m f r) =
      AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
          (-(r * excludedPhase p m)) * residueCoeff p m f ι r := by
  rw [squarefreeCoeff, map_mul]
  congr 1
  rw [algebraicPhaseChar, AddChar.zmodChar_apply, AddChar.zmodChar_apply, map_pow]
  rfl

lemma squarefreeCoeff_isIntegral
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r : ZMod p) :
    IsIntegral ℤ (squarefreeCoeff (K := K) p m f r) := by
  rw [squarefreeCoeff]
  exact (((algebraicPhaseRoot_isPrimitive (K := K) p m).isIntegral
      (Fact.out : Nat.Prime p).pos).pow _) |>.mul
    ((((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isIntegral
      (NeZero.pos (p * m))).pow r.val).mul
        (residueBlock_isIntegral (K := K) p m f r))

noncomputable def lowerCyclotomicField
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K] : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {IsCyclotomicExtension.zeta (p * m) ℚ K ^ p}

lemma squarefree_phase_adjusted_zeta_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (r : ZMod p) :
    algebraicPhaseChar (K := K) p m (-(r * excludedPhase p m)) *
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val ∈
      lowerCyclotomicField (K := K) p m := by
  let ζ : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  let t : ℕ := (-(r * excludedPhase p m)).val
  let e : ℕ := m * t + r.val
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro hm
    have hpdiv : p ∣ m := (ZMod.natCast_eq_zero_iff m p).1 hm
    exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hpm) hpdiv
  have he0 : (e : ZMod p) = 0 := by
    simp only [e, t, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [excludedPhase, badPhase]
    field_simp
    ring
  have hpe : p ∣ e := (ZMod.natCast_eq_zero_iff e p).1 he0
  obtain ⟨q, hq⟩ := hpe
  have hroot :
      algebraicPhaseChar (K := K) p m (-(r * excludedPhase p m)) * ζ ^ r.val =
        (ζ ^ p) ^ q := by
    rw [algebraicPhaseChar, AddChar.zmodChar_apply]
    change (ζ ^ m) ^ t * ζ ^ r.val = (ζ ^ p) ^ q
    rw [← pow_mul, ← pow_add, ← pow_mul]
    rw [show m * t + r.val = e by rfl, hq]
  rw [hroot]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζ ^ p)) q

lemma residueBlock_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r : ZMod p) :
    residueBlock (K := K) p m f r ∈ lowerCyclotomicField (K := K) p m := by
  rw [residueBlock, Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply sum_mem
  intro i hi
  exact mul_mem (intCast_mem _ _) <|
    pow_mem (IntermediateField.mem_adjoin_simple_self ℚ
      (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p)) i

lemma squarefreeCoeff_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (f : Polynomial ℤ) (r : ZMod p) :
    squarefreeCoeff (K := K) p m f r ∈ lowerCyclotomicField (K := K) p m := by
  rw [squarefreeCoeff, ← mul_assoc]
  exact mul_mem (squarefree_phase_adjusted_zeta_mem_lower p m hpm r)
    (residueBlock_mem_lower p m f r)

noncomputable def squarefreeWeight
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K] (r : ZMod p) : K :=
  algebraicPhaseChar (K := K) p m (r * excludedPhase p m)

lemma squarefreeWeight_mul_coeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r : ZMod p) :
    squarefreeWeight (K := K) p m r * squarefreeCoeff (K := K) p m f r =
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val * residueBlock p m f r := by
  rw [squarefreeWeight, squarefreeCoeff]
  rw [← mul_assoc, ← map_add_eq_mul]
  simp

lemma excludedPhase_ne_zero (p m : ℕ) [NeZero p] [Fact p.Prime]
    (hpm : p.Coprime m) : excludedPhase p m ≠ 0 := by
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro hm
    have hpdiv : p ∣ m := (ZMod.natCast_eq_zero_iff m p).1 hm
    exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hpm) hpdiv
  simp [excludedPhase, badPhase, hm0]

lemma sum_squarefreeWeight_eq_zero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) :
    ∑ r : ZMod p, squarefreeWeight (K := K) p m r = 0 := by
  let χ : AddChar (ZMod p) K := algebraicPhaseChar (K := K) p m
  let u : (ZMod p)ˣ := Units.mk0 (excludedPhase p m) (excludedPhase_ne_zero p m hpm)
  have hperm : ∑ r : ZMod p, χ (r * excludedPhase p m) = ∑ r : ZMod p, χ r := by
    simpa [u] using Equiv.sum_comp (Units.mulRight u) χ
  have hχ_ne : χ ≠ 1 := by
    intro hχ
    have hvalue := DFunLike.congr_fun hχ (1 : ZMod p)
    have hp1 : (1 : ℕ) < p := (Fact.out : Nat.Prime p).one_lt
    have hroot_ne := (algebraicPhaseRoot_isPrimitive (K := K) p m).ne_one hp1
    apply hroot_ne
    simp only [χ, algebraicPhaseChar, AddChar.zmodChar_apply,
      AddChar.one_apply] at hvalue
    letI : Fact (1 < p) := ⟨hp1⟩
    have hvalone : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [hvalone, pow_one] at hvalue
    exact hvalue
  change ∑ r : ZMod p, χ (r * excludedPhase p m) = 0
  rw [hperm]
  exact AddChar.sum_eq_zero_of_ne_one hχ_ne

lemma normSq_embedding_squarefreeCoeff
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (ι : K →+* ℂ) (r : ZMod p) :
    Complex.normSq (ι (squarefreeCoeff (K := K) p m f r)) =
      Complex.normSq (residueCoeff p m f ι r) := by
  rw [embedding_squarefreeCoeff, Complex.normSq_mul]
  have hpow :
      (AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
        (-(r * excludedPhase p m))) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hnorm :
      ‖AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
        (-(r * excludedPhase p m))‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne p)
  rw [Complex.normSq_eq_norm_sq, hnorm]
  norm_num

theorem two_mul_sum_squarefree_phase_normSq_eq_pairwise
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    2 * ∑ k : {k : ZMod p // k ≠ excludedPhase p m},
        Complex.normSq (ι (squarefreePhaseAut p m hpm k.1 k.2 β)) =
      ∑ r : ZMod p, ∑ s : ZMod p,
        Complex.normSq
          (ι (squarefreeCoeff (K := K) p m f r) -
            ι (squarefreeCoeff (K := K) p m f s)) := by
  let c : ZMod p → ℂ := fun r => ι (squarefreeCoeff (K := K) p m f r)
  have hexcluded :
      (∑ r : ZMod p,
        AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
            (-(r * excludedPhase p m)) * residueCoeff p m f ι r) =
        ∑ r : ZMod p, c r := by
    apply Finset.sum_congr rfl
    intro r _
    exact (embedding_squarefreeCoeff p m f ι r).symm
  have hphase := sum_squarefree_phase_normSq_eq p m hpm f hβ ι
  simp_rw [← normSq_embedding_squarefreeCoeff p m f ι] at hphase
  rw [hexcluded] at hphase
  change (∑ k : {k : ZMod p // k ≠ excludedPhase p m},
      Complex.normSq (ι (squarefreePhaseAut p m hpm k.1 k.2 β))) =
        p * ∑ r : ZMod p, Complex.normSq (c r) -
          Complex.normSq (∑ r : ZMod p, c r) at hphase
  have hpair := sum_pairwise_normSq_sub c
  rw [ZMod.card] at hpair
  change ∑ r : ZMod p, ∑ s : ZMod p, Complex.normSq (c r - c s) =
      2 * p * ∑ r : ZMod p, Complex.normSq (c r) -
        2 * Complex.normSq (∑ r : ZMod p, c r) at hpair
  rw [hpair]
  linarith

lemma card_good_squarefree_phases (p m : ℕ) [NeZero p] [Fact p.Prime] :
    Fintype.card {k : ZMod p // k ≠ excludedPhase p m} = p - 1 := by
  rw [Fintype.card_subtype]
  simp [Finset.filter_ne', ZMod.card]

theorem two_mul_pred_mul_sum_aut_normSq_eq_pairwise
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    2 * (p - 1) * ∑ g : K ≃ₐ[ℚ] K, Complex.normSq (ι (g β)) =
      ∑ r : ZMod p, ∑ s : ZMod p, ∑ g : K ≃ₐ[ℚ] K,
        Complex.normSq
          (ι (g (squarefreeCoeff (K := K) p m f r -
            squarefreeCoeff (K := K) p m f s))) := by
  let G := K ≃ₐ[ℚ] K
  let Good := {k : ZMod p // k ≠ excludedPhase p m}
  let A : ℝ := ∑ g : G, Complex.normSq (ι (g β))
  have hperm (τ : G) :
      ∑ g : G, Complex.normSq (ι (g (τ β))) = A := by
    change (∑ g : G, Complex.normSq (ι ((g * τ) β))) = A
    exact Equiv.sum_comp (Equiv.mulRight τ)
      (fun g : G => Complex.normSq (ι (g β)))
  have hsum :
      ∑ g : G, 2 * ∑ k : Good,
          Complex.normSq
            ((ι.comp g.toRingHom)
              (squarefreePhaseAut p m hpm k.1 k.2 β)) =
        ∑ g : G, ∑ r : ZMod p, ∑ s : ZMod p,
          Complex.normSq
            ((ι.comp g.toRingHom)
              (squarefreeCoeff (K := K) p m f r -
                squarefreeCoeff (K := K) p m f s)) := by
    apply Finset.sum_congr rfl
    intro g _
    simpa only [map_sub] using
      (two_mul_sum_squarefree_phase_normSq_eq_pairwise
        p m hpm f hβ (ι.comp g.toRingHom))
  have hleft :
      ∑ g : G, 2 * ∑ k : Good,
          Complex.normSq
            ((ι.comp g.toRingHom)
              (squarefreePhaseAut p m hpm k.1 k.2 β)) =
        2 * (p - 1) * A := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc
      2 * ∑ k : Good, ∑ g : G,
          Complex.normSq
            (ι (g (squarefreePhaseAut p m hpm k.1 k.2 β))) =
          2 * ∑ _k : Good, A := by
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            exact hperm (squarefreePhaseAut p m hpm k.1 k.2)
      _ = 2 * (p - 1) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          card_good_squarefree_phases]
        rw [Nat.cast_sub (Fact.out : Nat.Prime p).one_le]
        ring
  rw [hleft] at hsum
  have hsum' :
      2 * (p - 1) * A =
        ∑ g : G, ∑ r : ZMod p, ∑ s : ZMod p,
          Complex.normSq
            (ι (g (squarefreeCoeff (K := K) p m f r -
              squarefreeCoeff (K := K) p m f s))) := by
    simpa using hsum
  calc
    2 * (p - 1) * ∑ g : G, Complex.normSq (ι (g β)) =
        2 * (p - 1) * A := rfl
    _ = ∑ g : G, ∑ r : ZMod p, ∑ s : ZMod p,
        Complex.normSq
          (ι (g (squarefreeCoeff (K := K) p m f r -
            squarefreeCoeff (K := K) p m f s))) := hsum'
    _ = ∑ r : ZMod p, ∑ s : ZMod p, ∑ g : G,
        Complex.normSq
          (ι (g (squarefreeCoeff (K := K) p m f r -
            squarefreeCoeff (K := K) p m f s))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]

theorem squarefree_absolute_moment_pairwise
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    2 * (p - 1) *
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) =
      ∑ r : ZMod p, ∑ s : ZMod p,
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (squarefreeCoeff (K := K) p m f r -
              squarefreeCoeff (K := K) p m f s))‖ ^ 2 := by
  have hsum := two_mul_pred_mul_sum_aut_normSq_eq_pairwise p m hpm f hβ ι
  simp_rw [Complex.normSq_eq_norm_sq] at hsum
  let q : ℝ := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹
  have hscaled := congrArg (fun x : ℝ => q * x) hsum
  calc
    2 * (p - 1) *
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) =
        q * (2 * (p - 1) *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) := by
      simp only [q]
      ring
    _ = q * ∑ r : ZMod p, ∑ s : ZMod p, ∑ g : K ≃ₐ[ℚ] K,
        ‖ι (g (squarefreeCoeff (K := K) p m f r -
          squarefreeCoeff (K := K) p m f s))‖ ^ 2 := hscaled
    _ = ∑ r : ZMod p, ∑ s : ZMod p,
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (squarefreeCoeff (K := K) p m f r -
              squarefreeCoeff (K := K) p m f s))‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]

theorem exists_squarefree_coeff_with_moment_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) :
    ∃ r₀ : ZMod p,
      ∑ s : ZMod p,
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (squarefreeCoeff (K := K) p m f r₀ -
                squarefreeCoeff (K := K) p m f s))‖ ^ 2 ≤
        2 * ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) := by
  classical
  let M : ℝ := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
    ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2
  let row : ZMod p → ℝ := fun r =>
    ∑ s : ZMod p,
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (squarefreeCoeff (K := K) p m f r -
            squarefreeCoeff (K := K) p m f s))‖ ^ 2
  have htotal : 2 * (p - 1) * M = ∑ r : ZMod p, row r := by
    simpa only [M, row] using squarefree_absolute_moment_pairwise p m hpm f hβ ι
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have htotal_le : ∑ r : ZMod p, row r ≤ p * (2 * M) := by
    rw [← htotal]
    have hpone : (1 : ℕ) ≤ p := (Fact.out : Nat.Prime p).one_le
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpone
    nlinarith
  by_contra h
  push Not at h
  have hstrict : p * (2 * M) < ∑ r : ZMod p, row r := by
    calc
      p * (2 * M) = ∑ _r : ZMod p, 2 * M := by
        simp [ZMod.card]
      _ < ∑ r : ZMod p, row r := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro r _
        exact h r
  linarith

theorem exists_squarefree_coeff_with_at_most_ten_differences
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_house : house β < (76 : ℝ) / 33) (ι : K →+* ℂ) :
    ∃ r₀ : ZMod p,
      Nat.card {s : ZMod p // squarefreeCoeff (K := K) p m f s ≠
        squarefreeCoeff (K := K) p m f r₀} ≤ 10 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := squarefreeCoeff (K := K) p m f
  let row : ZMod p → Finset (ZMod p) := fun r =>
    Finset.univ.filter fun s => coeff s ≠ coeff r
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  have hmoment := squarefree_absolute_moment_pairwise p m hpm f hβ ι
  change 2 * (p - 1) *
      ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ r : ZMod p, ∑ s : ZMod p, moment r s at hmoment
  have heach (r s : ZMod p) (hrs : coeff r ≠ coeff s) : 1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (squarefreeCoeff_isIntegral (K := K) p m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod p) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hcount_le :
      ∑ r : ZMod p, ((row r).card : ℝ) ≤
        ∑ r : ZMod p, ∑ s : ZMod p, moment r s := by
    apply Finset.sum_le_sum
    intro r _
    calc
      ((row r).card : ℝ) = ∑ s ∈ row r, (1 : ℝ) := by simp
      _ ≤ ∑ s ∈ row r, moment r s := by
        apply Finset.sum_le_sum
        intro s hs
        exact heach r s (Finset.mem_filter.mp hs).2.symm
      _ ≤ ∑ s ∈ (Finset.univ : Finset (ZMod p)), moment r s := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (by exact Finset.filter_subset _ _)
        intro s _ _
        exact hnonneg r s
      _ = ∑ s : ZMod p, moment r s := rfl
  have habs := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hβ_house ι
  have hpone : (1 : ℕ) ≤ p := (Fact.out : Nat.Prime p).one_le
  have hpR : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hpred_pos : (0 : ℝ) < 2 * (p - 1) := by
    nlinarith
  have hsum_lt : ∑ r : ZMod p, ∑ s : ZMod p, moment r s < 11 * p := by
    rw [← hmoment]
    calc
      2 * (p - 1) *
          ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2) <
          2 * (p - 1) * ((76 : ℝ) / 33) ^ 2 := by
        exact mul_lt_mul_of_pos_left habs hpred_pos
      _ < 11 * p := by
        norm_num
        nlinarith
  by_contra h
  push Not at h
  have hcard (r : ZMod p) :
      Nat.card {s : ZMod p // coeff s ≠ coeff r} = (row r).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hrow (r : ZMod p) : 11 ≤ (row r).card := by
    have hr := h r
    rw [hcard r] at hr
    omega
  have hlower : (11 : ℝ) * p ≤ ∑ r : ZMod p, ((row r).card : ℝ) := by
    calc
      (11 : ℝ) * p = ∑ _r : ZMod p, (11 : ℝ) := by
        simp [ZMod.card]
        ring
      _ ≤ ∑ r : ZMod p, ((row r).card : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact_mod_cast hrow r
  linarith

theorem exists_squarefree_sparse_descent
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_house : house β < (76 : ℝ) / 33) (ι : K →+* ℂ) :
    ∃ r₀ : ZMod p,
      Nat.card {r : ZMod p // squarefreeCoeff (K := K) p m f r ≠
          squarefreeCoeff (K := K) p m f r₀} ≤ 10 ∧
      ∑ r : ZMod p,
        squarefreeWeight (K := K) p m r *
          (squarefreeCoeff (K := K) p m f r -
            squarefreeCoeff (K := K) p m f r₀) = β := by
  obtain ⟨r₀, hr₀⟩ :=
    exists_squarefree_coeff_with_at_most_ten_differences
      p m hpm f hβ hβ_house ι
  refine ⟨r₀, hr₀, ?_⟩
  have hweighted :
      ∑ r : ZMod p,
        squarefreeWeight (K := K) p m r *
          squarefreeCoeff (K := K) p m f r = β := by
    calc
      ∑ r : ZMod p,
          squarefreeWeight (K := K) p m r *
            squarefreeCoeff (K := K) p m f r =
          ∑ r : ZMod p,
            IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
              residueBlock p m f r := by
        apply Finset.sum_congr rfl
        intro r _
        exact squarefreeWeight_mul_coeff p m f r
      _ = ∑ r ∈ Finset.range p,
          IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) := by
        rw [sum_range_eq_sum_zmod]
        rfl
      _ = β := hβ
  simp_rw [mul_sub, Finset.sum_sub_distrib, hweighted]
  rw [← Finset.sum_mul, sum_squarefreeWeight_eq_zero p m hpm, zero_mul, sub_zero]

end Submission.Cassels
