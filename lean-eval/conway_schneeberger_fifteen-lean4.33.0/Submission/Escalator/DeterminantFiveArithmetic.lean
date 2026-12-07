import Submission.Escalator.OneTwoFiveOddArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

def determinantFiveTForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 1; 0, 1, 3]

def determinantFiveSForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 5]

theorem evalQ_determinantFiveTForm (x : Fin 3 → ℤ) :
    evalQ determinantFiveTForm x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 3 * x 2 ^ 2 := by
  simp [determinantFiveTForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_determinantFiveSForm (x : Fin 3 → ℤ) :
    evalQ determinantFiveSForm x = x 0 ^ 2 + x 1 ^ 2 + 5 * x 2 ^ 2 := by
  simp [determinantFiveSForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

private theorem zmod_eight_determinantFiveS_ne_three :
    ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + 5 * z ^ 2 ≠ 3 := by
  decide

theorem determinantFiveSForm_not_represents_mod_eight_three (m : ℕ)
    (hm : m % 8 = 3) : ¬ Represents determinantFiveSForm (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_determinantFiveSForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 8)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 8) = 3 :=
    (ZMod.natCast_eq_natCast_iff' m 3 8).mpr (by simpa using hm)
  rw [hmcast] at hcast
  exact zmod_eight_determinantFiveS_ne_three _ _ _ hcast

private theorem zmod_two_oneTwoFive_even_parity :
    ∀ x y z m : ZMod 2, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * m → x = z := by
  decide

theorem oneTwoFiveTernaryForm_represents_twice_of_determinantFiveT
    {m : ℕ} (hrep : Represents determinantFiveTForm (m : ℤ)) :
    Represents oneTwoFiveTernaryForm (2 * m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![x 2 + 2 * x 1, x 0, x 2], ?_⟩
  rw [evalQ_determinantFiveTForm] at hx
  rw [evalQ_oneTwoFiveTernaryForm]
  simp
  nlinarith [hx]

theorem determinantFiveTForm_represents_of_oneTwoFive_twice
    {m : ℕ} (hrep : Represents oneTwoFiveTernaryForm (2 * m : ℤ)) :
    Represents determinantFiveTForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  rw [evalQ_oneTwoFiveTernaryForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 2)) hx
  push_cast at hcast
  have hparity : (x 0 : ZMod 2) = (x 2 : ZMod 2) :=
    zmod_two_oneTwoFive_even_parity _ _ _ _ hcast
  have hdiv : (2 : ℤ) ∣ x 0 - x 2 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x 2) (x 0) 2).mp hparity.symm
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨![x 1, w, x 2], ?_⟩
  rw [evalQ_determinantFiveTForm]
  simp
  have hrelation : x 0 = x 2 + 2 * w := by omega
  rw [hrelation] at hx
  ring_nf at hx ⊢
  nlinarith [hx]

theorem determinantFiveTForm_represents_iff_oneTwoFive_twice (m : ℕ) :
    Represents determinantFiveTForm (m : ℤ) ↔
      Represents oneTwoFiveTernaryForm (2 * m : ℤ) :=
  ⟨oneTwoFiveTernaryForm_represents_twice_of_determinantFiveT,
    determinantFiveTForm_represents_of_oneTwoFive_twice⟩

def DeterminantFiveClassification : Prop :=
  ∀ Q : Matrix (Fin 3) (Fin 3) ℤ, Q.PosDef → Q.det = 5 →
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        (gram Q change = determinantFiveTForm ∨
          gram Q change = determinantFiveSForm)

theorem dicksonDeterminantFiveForm_posDef {a b r s c : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hdet : a * (b * c - r ^ 2) - b * s ^ 2 = 5) :
    (dicksonDeterminantTenForm a b r s c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dicksonDeterminantTenForm]
  · intro x hx
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    simp [dicksonDeterminantTenForm]
    have hdot :
        x 0 * (a * x 0 + s * x 2) +
            x 1 * (b * x 1 + r * x 2) +
            x 2 * (s * x 0 + r * x 1 + c * x 2) =
          a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
            2 * r * x 1 * x 2 + 2 * s * x 0 * x 2 := by
      ring
    rw [hdot]
    have hidentity :
        a * b *
            (a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) =
          b * (a * x 0 + s * x 2) ^ 2 +
            a * (b * x 1 + r * x 2) ^ 2 + 5 * x 2 ^ 2 := by
      rw [← hdet]
      ring
    by_cases hz : x 2 = 0
    · have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_cases hx0 : x 0 = 0
        · right
          intro hx1
          apply hx
          funext i
          fin_cases i <;> simp_all
        · exact Or.inl hx0
      rcases hxy with hx0 | hx1
      · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        have hfirst : 0 < a * x 0 ^ 2 := mul_pos ha hx0sq
        have hsecond : 0 ≤ b * x 1 ^ 2 := mul_nonneg hb.le (sq_nonneg (x 1))
        simp [hz]
        nlinarith
      · have hx1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        have hfirst : 0 ≤ a * x 0 ^ 2 := mul_nonneg ha.le (sq_nonneg (x 0))
        have hsecond : 0 < b * x 1 ^ 2 := mul_pos hb hx1sq
        simp [hz]
        nlinarith
    · have hzsq : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hz
      have hab : 0 < a * b := mul_pos ha hb
      have hrhs :
          0 < b * (a * x 0 + s * x 2) ^ 2 +
            a * (b * x 1 + r * x 2) ^ 2 + 5 * x 2 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + s * x 2),
          sq_nonneg (b * x 1 + r * x 2)]
      have hproduct :
          0 < a * b *
            (a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) := by
        rw [hidentity]
        exact hrhs
      nlinarith

structure DeterminantFiveProgressionPrime (a : ℕ) where
  beta : ℕ
  ell : ℕ
  beta_prime : Nat.Prime beta
  beta_eq : beta = 8 * a * (10 * ell + 1) - 5

def DeterminantFiveProgressionPrime.k {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) : ℕ :=
  10 * data.ell + 1

theorem determinantFive_progression_residue_coprime {a : ℕ}
    (ha : 0 < a) (haFive : Nat.Coprime a 5) :
    Nat.Coprime (8 * a - 5) (80 * a) := by
  have hfiveLe : 5 ≤ 8 * a := by omega
  have hfiveA : Nat.Coprime 5 a := haFive.symm
  have hfiveEight : Nat.Coprime 5 8 := by norm_num
  have hfiveProduct : Nat.Coprime 5 (8 * a) :=
    hfiveEight.mul_right hfiveA
  have hresidueProduct : Nat.Coprime (8 * a - 5) (8 * a) :=
    (Nat.coprime_self_sub_left hfiveLe).mpr hfiveProduct
  have hresidueA : Nat.Coprime (8 * a - 5) a :=
    Nat.Coprime.coprime_dvd_right (by exact dvd_mul_left a 8) hresidueProduct
  have hresidueOdd : (8 * a - 5) % 2 = 1 := by omega
  have hnotTwo : ¬2 ∣ 8 * a - 5 := by
    rw [Nat.dvd_iff_mod_eq_zero, hresidueOdd]
    norm_num
  have hresidueTwo : Nat.Coprime (8 * a - 5) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnotTwo).symm
  have hresidueSixteen : Nat.Coprime (8 * a - 5) (2 ^ 4) :=
    hresidueTwo.pow_right 4
  have hnotFiveA : ¬5 ∣ a :=
    Nat.prime_five.coprime_iff_not_dvd.mp haFive.symm
  have hnotFive : ¬5 ∣ 8 * a - 5 := by
    intro hdiv
    have hsum : (8 * a - 5) + 5 = 8 * a := Nat.sub_add_cancel hfiveLe
    have hproduct : 5 ∣ 8 * a := by
      rw [← hsum]
      exact dvd_add hdiv (dvd_refl 5)
    exact hnotFiveA (hfiveEight.dvd_of_dvd_mul_left hproduct)
  have hresidueFive : Nat.Coprime (8 * a - 5) 5 :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr hnotFive).symm
  have hresidueEighty : Nat.Coprime (8 * a - 5) 80 := by
    convert hresidueSixteen.mul_right hresidueFive using 1
    norm_num
  exact hresidueEighty.mul_right hresidueA

theorem exists_determinantFiveProgressionPrime {a : ℕ}
    (ha : 0 < a) (haFive : Nat.Coprime a 5) :
    Nonempty (DeterminantFiveProgressionPrime a) := by
  classical
  let modulus := 80 * a
  let residue := 8 * a - 5
  have hmodulusPos : 0 < modulus := by simp [modulus, ha]
  have hresidueCoprime : Nat.Coprime residue modulus := by
    simpa [residue, modulus] using
      determinantFive_progression_residue_coprime ha haFive
  have hunit : IsUnit (residue : ZMod modulus) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hresidueCoprime
  haveI : NeZero modulus := ⟨Nat.ne_of_gt hmodulusPos⟩
  obtain ⟨beta, _hbetaGt, hbetaPrime, hbetaEq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus)
      (a := (residue : ZMod modulus)) hunit modulus
  have hfiveLe : 5 ≤ 8 * a := by omega
  have hresidueLt : residue < modulus := by
    dsimp [residue, modulus]
    omega
  have hbetaMod : beta % modulus = residue := by
    have hcast := (ZMod.natCast_eq_natCast_iff' beta residue modulus).mp hbetaEq
    simpa [Nat.mod_eq_of_lt hresidueLt] using hcast
  have hbetaDecomposition := Nat.mod_add_div beta modulus
  let ell := beta / modulus
  refine ⟨⟨beta, ell, hbetaPrime, ?_⟩⟩
  have hbetaAdd : beta + 5 = 8 * a * (10 * ell + 1) := by
    rw [hbetaMod] at hbetaDecomposition
    dsimp [residue, modulus, ell] at hbetaDecomposition ⊢
    calc
      beta + 5 = (8 * a - 5 + 80 * a * (beta / (80 * a))) + 5 := by
        omega
      _ = (8 * a - 5 + 5) + 80 * a * (beta / (80 * a)) := by omega
      _ = 8 * a + 80 * a * (beta / (80 * a)) := by
        rw [Nat.sub_add_cancel hfiveLe]
      _ = 8 * a * (10 * (beta / (80 * a)) + 1) := by ring
  omega

theorem DeterminantFiveProgressionPrime.k_odd {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) : Odd data.k := by
  rw [Nat.odd_iff]
  dsimp [DeterminantFiveProgressionPrime.k]
  omega

theorem DeterminantFiveProgressionPrime.k_mod_five {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) : data.k % 5 = 1 := by
  dsimp [DeterminantFiveProgressionPrime.k]
  omega

theorem DeterminantFiveProgressionPrime.beta_add_five {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) :
    data.beta + 5 = 8 * a * data.k := by
  have hbetaPos := data.beta_prime.pos
  have hbetaEq := data.beta_eq
  dsimp [DeterminantFiveProgressionPrime.k] at hbetaEq ⊢
  omega

theorem DeterminantFiveProgressionPrime.beta_mod_eight {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) : data.beta % 8 = 3 := by
  have hmod : (data.beta + 5) % 8 = 0 := by
    rw [data.beta_add_five]
    apply Nat.dvd_iff_mod_eq_zero.mp
    refine ⟨a * data.k, ?_⟩
    ring
  omega

theorem jacobi_neg_two_k_of_determinantFiveProgression {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) :
    J(-((2 * data.k : ℕ) : ℤ) | data.beta) = 1 := by
  have hkOdd : Odd data.k := data.k_odd
  have hkFive := data.k_mod_five
  have hbetaEight := data.beta_mod_eight
  have hbetaFour : data.beta % 4 = 3 := by omega
  have hbetaOdd : Odd data.beta := by
    rw [Nat.odd_iff]
    omega
  have hJfive : J(5 | data.k) = 1 := by
    calc
      J(5 | data.k) = J((data.k : ℤ) | 5) :=
        jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hkOdd
      _ = 1 := by
        rw [jacobiSym.mod_left, ← Int.natCast_emod, hkFive]
        norm_num
  have hdivNat : data.k ∣ data.beta + 5 := by
    refine ⟨8 * a, ?_⟩
    rw [data.beta_add_five]
    ring
  have hdivInt : (data.k : ℤ) ∣ (data.beta : ℤ) + 5 := by
    exact_mod_cast hdivNat
  have hmodEq : (data.beta : ℤ) ≡ (-5 : ℤ) [ZMOD (data.k : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hneg : (-5 : ℤ) - (data.beta : ℤ) = -((data.beta : ℤ) + 5) := by ring
    rw [hneg]
    exact dvd_neg.mpr hdivInt
  have hJbeta : J((data.beta : ℤ) | data.k) = J(-5 | data.k) :=
    jacobiSym.mod_left' hmodEq.eq
  have hkFourLt := Nat.mod_lt data.k (by norm_num : 0 < 4)
  have hkFourOdd : data.k % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd data.k (by norm_num : 2 ∣ 4)]
    exact Nat.odd_iff.mp hkOdd
  have hkCases : data.k % 4 = 1 ∨ data.k % 4 = 3 := by omega
  have hJk : J((data.k : ℤ) | data.beta) = 1 := by
    rcases hkCases with hkFour | hkFour
    · have hJnegFive : J(-5 | data.k) = 1 := by
        rw [jacobiSym.neg 5 hkOdd, ZMod.χ₄_nat_one_mod_four hkFour, hJfive]
        norm_num
      calc
        J((data.k : ℤ) | data.beta) = J((data.beta : ℤ) | data.k) :=
          jacobiSym.quadratic_reciprocity_one_mod_four hkFour hbetaOdd
        _ = J(-5 | data.k) := hJbeta
        _ = 1 := hJnegFive
    · have hJnegFive : J(-5 | data.k) = -1 := by
        rw [jacobiSym.neg 5 hkOdd, ZMod.χ₄_nat_three_mod_four hkFour, hJfive]
        norm_num
      calc
        J((data.k : ℤ) | data.beta) = -J((data.beta : ℤ) | data.k) :=
          jacobiSym.quadratic_reciprocity_three_mod_four hkFour hbetaFour
        _ = -J(-5 | data.k) := by rw [hJbeta]
        _ = 1 := by rw [hJnegFive]; norm_num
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

structure DeterminantFiveRootData (a : ℕ)
    extends DeterminantFiveProgressionPrime a where
  r : ℕ
  root : beta ∣ 8 * (10 * ell + 1) + r ^ 2

theorem exists_determinantFiveRootData {a : ℕ}
    (data : DeterminantFiveProgressionPrime a) :
    Nonempty (DeterminantFiveRootData a) := by
  have hJ := jacobi_neg_two_k_of_determinantFiveProgression data
  letI : Fact (Nat.Prime data.beta) := ⟨data.beta_prime⟩
  have hsquare : IsSquare (-((2 * data.k : ℕ) : ZMod data.beta)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := data.beta)
        (a := (-((2 * data.k : ℕ) : ℤ))) hJ)
  obtain ⟨squareRoot, hsquareRoot⟩ := hsquare
  have hsquareRoot' : squareRoot ^ 2 =
      -(2 * (data.k : ZMod data.beta)) := by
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
  refine ⟨{
    toDeterminantFiveProgressionPrime := data
    r := r
    root := ?_
  }⟩
  simpa [DeterminantFiveProgressionPrime.k] using hroot

structure DeterminantFiveWitness (n : ℕ) where
  beta : ℕ
  r : ℕ
  c : ℕ
  beta_prime : Nat.Prime beta
  beta_mod_eight : beta % 8 = 3
  determinant :
    (n : ℤ) * ((beta : ℤ) * c - (r : ℤ) ^ 2) - beta = 5

def DeterminantFiveWitness.form {n : ℕ}
    (witness : DeterminantFiveWitness n) : Matrix (Fin 3) (Fin 3) ℤ :=
  dicksonDeterminantTenForm n witness.beta witness.r 1 witness.c

theorem DeterminantFiveWitness.form_posDef {n : ℕ}
    (witness : DeterminantFiveWitness n) (hn : 0 < n) :
    witness.form.PosDef := by
  apply dicksonDeterminantFiveForm_posDef
  · exact_mod_cast hn
  · exact_mod_cast witness.beta_prime.pos
  · simpa using witness.determinant

theorem DeterminantFiveWitness.form_det {n : ℕ}
    (witness : DeterminantFiveWitness n) : witness.form.det = 5 := by
  rw [DeterminantFiveWitness.form, det_dicksonDeterminantTenForm]
  simpa using witness.determinant

theorem determinantFiveTForm_represents_of_witness
    (hclassification : DeterminantFiveClassification) {n : ℕ} (hn : 0 < n)
    (witness : DeterminantFiveWitness n) :
    Represents determinantFiveTForm (n : ℤ) := by
  obtain ⟨change, hchange, hcanonical | hcanonical⟩ :=
    hclassification witness.form (witness.form_posDef hn) witness.form_det
  · rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        n witness.beta witness.r 1 witness.c)
  · exfalso
    apply determinantFiveSForm_not_represents_mod_eight_three
      witness.beta witness.beta_mod_eight
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        n witness.beta witness.r 1 witness.c)

theorem dicksonDeterminantFiveConstruction_determinant {a beta k r c : ℕ}
    (hbetaPos : 0 < beta) (hbeta : beta = 8 * a * k - 5)
    (hc : beta * c = 8 * k + r ^ 2) :
    (a : ℤ) * ((beta : ℤ) * c - (r : ℤ) ^ 2) - beta = 5 := by
  have hfive : 5 ≤ 8 * a * k := by omega
  have hbetaInt : (beta : ℤ) = 8 * a * k - 5 := by
    rw [hbeta]
    push_cast [Nat.cast_sub hfive]
    ring
  have hcInt : (beta : ℤ) * c = 8 * k + (r : ℤ) ^ 2 := by
    exact_mod_cast hc
  have hmiddle : (beta : ℤ) * c - (r : ℤ) ^ 2 = 8 * k := by
    nlinarith
  rw [hmiddle, hbetaInt]
  ring

def DeterminantFiveRootData.witness {a : ℕ}
    (data : DeterminantFiveRootData a) : DeterminantFiveWitness a where
  beta := data.beta
  r := data.r
  c := (8 * data.k + data.r ^ 2) / data.beta
  beta_prime := data.beta_prime
  beta_mod_eight := data.beta_mod_eight
  determinant := by
    apply dicksonDeterminantFiveConstruction_determinant
      data.beta_prime.pos data.beta_eq
    exact Nat.mul_div_cancel' (by
      simpa [DeterminantFiveProgressionPrime.k] using data.root)

def DeterminantFivePrimitiveCoprimeCases : Prop :=
  ∀ a : ℕ, 0 < a → Nat.Coprime a 5 →
    Represents determinantFiveTForm (a : ℤ)

theorem determinantFive_primitive_coprime_of_classification
    (hclassification : DeterminantFiveClassification) :
    DeterminantFivePrimitiveCoprimeCases := by
  intro a ha haFive
  let progression := Classical.choice
    (exists_determinantFiveProgressionPrime ha haFive)
  let rootData := Classical.choice (exists_determinantFiveRootData progression)
  exact determinantFiveTForm_represents_of_witness hclassification ha rootData.witness

def OneTwoFiveEvenPrimitiveCoprimeCases : Prop :=
  ∀ a : ℕ, 0 < a → Nat.Coprime a 5 →
    Represents oneTwoFiveTernaryForm (2 * a : ℤ)

theorem oneTwoFive_even_primitive_coprime_of_determinantFiveClassification
    (hclassification : DeterminantFiveClassification) :
    OneTwoFiveEvenPrimitiveCoprimeCases := by
  intro a ha haFive
  apply oneTwoFiveTernaryForm_represents_twice_of_determinantFiveT
  exact determinantFive_primitive_coprime_of_classification
    hclassification a ha haFive

end Submission.Escalator
