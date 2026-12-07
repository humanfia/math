import Submission.Escalator.DeterminantSevenClassification

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

structure DeterminantSevenPrimitiveProgressionPrime (m : ℕ) where
  beta : ℕ
  ell : ℕ
  beta_prime : Nat.Prime beta
  beta_eq : beta = 8 * m * (28 * ell + 1) - 7

def DeterminantSevenPrimitiveProgressionPrime.k {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) : ℕ :=
  28 * data.ell + 1

private theorem determinantSeven_primitive_progression_residue_coprime {m : ℕ}
    (hm : 0 < m) (hmSeven : Nat.Coprime m 7) :
    Nat.Coprime (8 * m - 7) (224 * m) := by
  have hsevenLe : 7 ≤ 8 * m := by omega
  have hsevenM : Nat.Coprime 7 m := hmSeven.symm
  have hsevenEight : Nat.Coprime 7 8 := by norm_num
  have hsevenProduct : Nat.Coprime 7 (8 * m) :=
    hsevenEight.mul_right hsevenM
  have hresidueProduct : Nat.Coprime (8 * m - 7) (8 * m) :=
    (Nat.coprime_self_sub_left hsevenLe).mpr hsevenProduct
  have hresidueM : Nat.Coprime (8 * m - 7) m :=
    Nat.Coprime.coprime_dvd_right (by exact dvd_mul_left m 8) hresidueProduct
  have hresidueOdd : (8 * m - 7) % 2 = 1 := by omega
  have hnotTwo : ¬2 ∣ 8 * m - 7 := by
    rw [Nat.dvd_iff_mod_eq_zero, hresidueOdd]
    norm_num
  have hresidueTwo : Nat.Coprime (8 * m - 7) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnotTwo).symm
  have hresidueThirtyTwo : Nat.Coprime (8 * m - 7) (2 ^ 5) :=
    hresidueTwo.pow_right 5
  have hnotSevenM : ¬7 ∣ m :=
    (Nat.prime_seven.coprime_iff_not_dvd.mp hmSeven.symm)
  have hnotSeven : ¬7 ∣ 8 * m - 7 := by
    intro hdiv
    have hsum : (8 * m - 7) + 7 = 8 * m := Nat.sub_add_cancel hsevenLe
    have hproduct : 7 ∣ 8 * m := by
      rw [← hsum]
      exact dvd_add hdiv (dvd_refl 7)
    exact hnotSevenM (hsevenEight.dvd_of_dvd_mul_left hproduct)
  have hresidueSeven : Nat.Coprime (8 * m - 7) 7 :=
    (Nat.prime_seven.coprime_iff_not_dvd.mpr hnotSeven).symm
  have hresidueTwoSeven : Nat.Coprime (8 * m - 7) 224 := by
    convert hresidueThirtyTwo.mul_right hresidueSeven using 1
    norm_num
  exact hresidueTwoSeven.mul_right hresidueM

theorem exists_determinantSevenPrimitiveProgressionPrime {m : ℕ}
    (hm : 0 < m) (hmSeven : Nat.Coprime m 7) :
    Nonempty (DeterminantSevenPrimitiveProgressionPrime m) := by
  classical
  let modulus := 224 * m
  let residue := 8 * m - 7
  have hmodulusPos : 0 < modulus := by simp [modulus, hm]
  have hresidueCoprime : Nat.Coprime residue modulus := by
    simpa [residue, modulus] using
      determinantSeven_primitive_progression_residue_coprime hm hmSeven
  have hunit : IsUnit (residue : ZMod modulus) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hresidueCoprime
  haveI : NeZero modulus := ⟨Nat.ne_of_gt hmodulusPos⟩
  obtain ⟨beta, _hbetaGt, hbetaPrime, hbetaEq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus)
      (a := (residue : ZMod modulus)) hunit modulus
  have hsevenLe : 7 ≤ 8 * m := by omega
  have hresidueLt : residue < modulus := by
    dsimp [residue, modulus]
    omega
  have hbetaMod : beta % modulus = residue := by
    have hcast := (ZMod.natCast_eq_natCast_iff' beta residue modulus).mp hbetaEq
    simpa [Nat.mod_eq_of_lt hresidueLt] using hcast
  have hbetaDecomposition := Nat.mod_add_div beta modulus
  let ell := beta / modulus
  refine ⟨⟨beta, ell, hbetaPrime, ?_⟩⟩
  have hbetaAdd : beta + 7 = 8 * m * (28 * ell + 1) := by
    rw [hbetaMod] at hbetaDecomposition
    dsimp [residue, modulus, ell] at hbetaDecomposition ⊢
    calc
      beta + 7 = (8 * m - 7 + 224 * m * (beta / (224 * m))) + 7 := by
        omega
      _ = (8 * m - 7 + 7) + 224 * m * (beta / (224 * m)) := by omega
      _ = 8 * m + 224 * m * (beta / (224 * m)) := by
        rw [Nat.sub_add_cancel hsevenLe]
      _ = 8 * m * (28 * (beta / (224 * m)) + 1) := by ring
  omega

theorem DeterminantSevenPrimitiveProgressionPrime.k_mod_twentyEight {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) : data.k % 28 = 1 := by
  dsimp [DeterminantSevenPrimitiveProgressionPrime.k]
  omega

theorem DeterminantSevenPrimitiveProgressionPrime.k_odd {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) : Odd data.k := by
  rw [Nat.odd_iff]
  have hk := data.k_mod_twentyEight
  omega

theorem DeterminantSevenPrimitiveProgressionPrime.k_mod_four {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) : data.k % 4 = 1 := by
  have hk := data.k_mod_twentyEight
  omega

theorem DeterminantSevenPrimitiveProgressionPrime.k_mod_seven {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) : data.k % 7 = 1 := by
  have hk := data.k_mod_twentyEight
  omega

theorem DeterminantSevenPrimitiveProgressionPrime.beta_add_seven {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) :
    data.beta + 7 = 8 * m * data.k := by
  have hbetaPos := data.beta_prime.pos
  have hbetaEq := data.beta_eq
  dsimp [DeterminantSevenPrimitiveProgressionPrime.k] at hbetaEq ⊢
  omega

theorem DeterminantSevenPrimitiveProgressionPrime.beta_mod_eight {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) : data.beta % 8 = 1 := by
  have hmod : (data.beta + 7) % 8 = 0 := by
    rw [data.beta_add_seven]
    apply Nat.dvd_iff_mod_eq_zero.mp
    refine ⟨m * data.k, ?_⟩
    ring
  omega

theorem jacobi_neg_two_k_of_determinantSevenPrimitiveProgression {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) :
    J(-((2 * data.k : ℕ) : ℤ) | data.beta) = 1 := by
  have hkOdd : Odd data.k := data.k_odd
  have hkFour := data.k_mod_four
  have hkSeven := data.k_mod_seven
  have hbetaEight := data.beta_mod_eight
  have hbetaFour : data.beta % 4 = 1 := by omega
  have hbetaOdd : Odd data.beta := by
    rw [Nat.odd_iff]
    omega
  have hJseven : J(7 | data.k) = 1 := by
    calc
      J(7 | data.k) = J((data.k : ℤ) | 7) :=
        jacobiSym.quadratic_reciprocity_one_mod_four' (by norm_num) hkFour
      _ = 1 := by
        rw [jacobiSym.mod_left, ← Int.natCast_emod, hkSeven]
        norm_num
  have hdivNat : data.k ∣ data.beta + 7 := by
    refine ⟨8 * m, ?_⟩
    rw [data.beta_add_seven]
    ring
  have hdivInt : (data.k : ℤ) ∣ (data.beta : ℤ) + 7 := by
    exact_mod_cast hdivNat
  have hmodEq : (data.beta : ℤ) ≡ (-7 : ℤ) [ZMOD (data.k : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hneg : (-7 : ℤ) - (data.beta : ℤ) = -((data.beta : ℤ) + 7) := by ring
    rw [hneg]
    exact dvd_neg.mpr hdivInt
  have hJbetaMod : J((data.beta : ℤ) | data.k) = J(-7 | data.k) :=
    jacobiSym.mod_left' hmodEq.eq
  have hJnegSeven : J(-7 | data.k) = 1 := by
    rw [jacobiSym.neg 7 hkOdd, ZMod.χ₄_nat_one_mod_four hkFour, hJseven]
    norm_num
  have hJk : J((data.k : ℤ) | data.beta) = 1 := by
    calc
      J((data.k : ℤ) | data.beta) = J((data.beta : ℤ) | data.k) :=
        jacobiSym.quadratic_reciprocity_one_mod_four hkFour hbetaOdd
      _ = J(-7 | data.k) := hJbetaMod
      _ = 1 := hJnegSeven
  have hJnegTwo : J(-2 | data.beta) = 1 := by
    calc
      J(-2 | data.beta) = ZMod.χ₈' data.beta := jacobiSym.at_neg_two hbetaOdd
      _ = 1 := by
        rw [ZMod.χ₈'_nat_eq_if_mod_eight, Nat.odd_iff.mp hbetaOdd, hbetaEight]
        norm_num
  calc
    J(-((2 * data.k : ℕ) : ℤ) | data.beta) =
        J((-2 : ℤ) * (data.k : ℤ) | data.beta) := by congr 2
    _ = J(-2 | data.beta) * J((data.k : ℤ) | data.beta) :=
      jacobiSym.mul_left _ _ _
    _ = 1 := by rw [hJnegTwo, hJk]; norm_num

structure DeterminantSevenPrimitiveRootData (m : ℕ)
    extends DeterminantSevenPrimitiveProgressionPrime m where
  r : ℕ
  root : beta ∣ 8 * (28 * ell + 1) + r ^ 2

theorem exists_determinantSevenPrimitiveRootData {m : ℕ}
    (data : DeterminantSevenPrimitiveProgressionPrime m) :
    Nonempty (DeterminantSevenPrimitiveRootData m) := by
  have hJ := jacobi_neg_two_k_of_determinantSevenPrimitiveProgression data
  letI : Fact (Nat.Prime data.beta) := ⟨data.beta_prime⟩
  have hsquare : IsSquare (-((2 * data.k : ℕ) : ZMod data.beta)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := data.beta)
        (a := (-((2 * data.k : ℕ) : ℤ))) hJ)
  obtain ⟨squareRoot, hsquareRoot⟩ := hsquare
  have hsquareRoot' : squareRoot ^ 2 = -(2 * (data.k : ZMod data.beta)) := by
    rw [pow_two, ← hsquareRoot]
    push_cast
    rfl
  have hsmallRoot : data.beta ∣ 2 * data.k + squareRoot.val ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff
      (2 * data.k + squareRoot.val ^ 2) data.beta).mp
    push_cast
    rw [ZMod.natCast_zmod_val, hsquareRoot']
    ring
  let r := 2 * squareRoot.val
  have hroot : data.beta ∣ 8 * data.k + r ^ 2 := by
    obtain ⟨quotient, hquotient⟩ := hsmallRoot
    refine ⟨4 * quotient, ?_⟩
    dsimp [r]
    calc
      8 * data.k + (2 * squareRoot.val) ^ 2 =
          4 * (2 * data.k + squareRoot.val ^ 2) := by ring
      _ = 4 * (data.beta * quotient) := by rw [hquotient]
      _ = data.beta * (4 * quotient) := by ring
  exact ⟨{
    toDeterminantSevenPrimitiveProgressionPrime := data
    r := r
    root := hroot
  }⟩

theorem exists_determinantSevenPrimitiveWitness {m : ℕ}
    (hm : 0 < m) (hmSeven : Nat.Coprime m 7) :
    Nonempty (DeterminantSevenWitness m) := by
  let progression := Classical.choice
    (exists_determinantSevenPrimitiveProgressionPrime hm hmSeven)
  let rootData := Classical.choice
    (exists_determinantSevenPrimitiveRootData progression)
  let c := (8 * rootData.k + rootData.r ^ 2) / rootData.beta
  have hquotient : rootData.beta * c = 8 * rootData.k + rootData.r ^ 2 := by
    exact Nat.mul_div_cancel' rootData.root
  refine ⟨{
    beta := rootData.beta
    r := rootData.r
    s := 1
    c := c
    beta_prime := rootData.beta_prime
    beta_mod_eight := rootData.beta_mod_eight
    determinant := ?_
  }⟩
  have hbetaAdd := rootData.beta_add_seven
  have hquotientInt :
      (rootData.beta : ℤ) * c = 8 * rootData.k + rootData.r ^ 2 := by
    exact_mod_cast hquotient
  have hbetaAddInt :
      (rootData.beta : ℤ) + 7 = 8 * m * rootData.k := by
    exact_mod_cast hbetaAdd
  calc
    (m : ℤ) * ((rootData.beta : ℤ) * c - (rootData.r : ℤ) ^ 2) -
        (rootData.beta : ℤ) * (1 : ℤ) ^ 2 =
        (m : ℤ) * (8 * rootData.k) - rootData.beta := by
          rw [hquotientInt]
          ring
    _ = 7 := by linarith only [hbetaAddInt]

theorem determinantSeven_genus_represents_primitive {m : ℕ}
    (hm : 0 < m) (hmSeven : Nat.Coprime m 7) :
    Represents sevenAdicTernaryForm (m : ℤ) ∨
      Represents determinantSevenFForm (m : ℤ) := by
  let witness := Classical.choice
    (exists_determinantSevenPrimitiveWitness hm hmSeven)
  exact determinantSeven_genus_represents_of_witness
    determinantSeven_classification hm witness

end Submission.Escalator
