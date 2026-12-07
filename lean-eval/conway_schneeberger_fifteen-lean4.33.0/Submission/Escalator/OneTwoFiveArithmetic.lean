import Submission.Escalator.OneOneThreeArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

def determinantTenFormJ : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 10]

def determinantTenFormK : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 0, 1; 0, 2, 0; 1, 0, 3]

def determinantTenFormL : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 1, 1; 1, 2, 1; 1, 1, 4]

theorem evalQ_determinantTenFormJ (x : Fin 3 → ℤ) :
    evalQ determinantTenFormJ x = x 0 ^ 2 + x 1 ^ 2 + 10 * x 2 ^ 2 := by
  simp [determinantTenFormJ, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_determinantTenFormK (x : Fin 3 → ℤ) :
    evalQ determinantTenFormK x =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + 2 * x 0 * x 2 := by
  simp [determinantTenFormK, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_determinantTenFormL (x : Fin 3 → ℤ) :
    evalQ determinantTenFormL x =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 +
        2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2 := by
  simp [determinantTenFormL, evalQ, Fin.sum_univ_three, pow_two]
  ring

private theorem zmod_sixteen_determinantTenFormJ_ne_six :
    ∀ x y z : ZMod 16, x ^ 2 + y ^ 2 + 10 * z ^ 2 ≠ 6 := by
  decide

private theorem zmod_sixteen_determinantTenFormK_ne_six :
    ∀ x y z : ZMod 16,
      2 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * x * z ≠ 6 := by
  decide

theorem determinantTenFormJ_not_represents_mod_sixteen_six (m : ℕ)
    (hm : m % 16 = 6) : ¬ Represents determinantTenFormJ (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_determinantTenFormJ] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 16)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 16) = 6 :=
    (ZMod.natCast_eq_natCast_iff' m 6 16).mpr (by simpa using hm)
  rw [hmcast] at hcast
  exact zmod_sixteen_determinantTenFormJ_ne_six _ _ _ hcast

theorem determinantTenFormK_not_represents_mod_sixteen_six (m : ℕ)
    (hm : m % 16 = 6) : ¬ Represents determinantTenFormK (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_determinantTenFormK] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 16)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 16) = 6 :=
    (ZMod.natCast_eq_natCast_iff' m 6 16).mpr (by simpa using hm)
  rw [hmcast] at hcast
  exact zmod_sixteen_determinantTenFormK_ne_six _ _ _ hcast

theorem determinantTenFormL_not_represents_odd (m : ℕ) (hm : Odd m) :
    ¬ Represents determinantTenFormL (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_determinantTenFormL] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 2)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 2) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' m 1 2).mpr
    simpa [Nat.odd_iff] using hm
  rw [hmcast] at hcast
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hfour : (4 : ZMod 2) = 0 := by decide
  rw [htwo, hfour] at hcast
  simp at hcast

def dicksonDeterminantTenForm (a b r s c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, 0, s; 0, b, r; s, r, c]

theorem evalQ_dicksonDeterminantTenForm (a b r s c : ℤ) (x : Fin 3 → ℤ) :
    evalQ (dicksonDeterminantTenForm a b r s c) x =
      a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
        2 * r * x 1 * x 2 + 2 * s * x 0 * x 2 := by
  simp [dicksonDeterminantTenForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem det_dicksonDeterminantTenForm (a b r s c : ℤ) :
    (dicksonDeterminantTenForm a b r s c).det =
      a * (b * c - r ^ 2) - b * s ^ 2 := by
  simp [dicksonDeterminantTenForm, Matrix.det_fin_three]
  ring

theorem dicksonDeterminantTenForm_posDef {a b r s c : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hdet : a * (b * c - r ^ 2) - b * s ^ 2 = 10) :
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
            a * (b * x 1 + r * x 2) ^ 2 + 10 * x 2 ^ 2 := by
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
            a * (b * x 1 + r * x 2) ^ 2 + 10 * x 2 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + s * x 2),
          sq_nonneg (b * x 1 + r * x 2)]
      have hproduct :
          0 < a * b *
            (a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) := by
        rw [hidentity]
        exact hrhs
      nlinarith

theorem dicksonDeterminantTenForm_represents_first (a b r s c : ℤ) :
    Represents (dicksonDeterminantTenForm a b r s c) a := by
  refine ⟨![1, 0, 0], ?_⟩
  rw [evalQ_dicksonDeterminantTenForm]
  simp

theorem dicksonDeterminantTenForm_represents_second (a b r s c : ℤ) :
    Represents (dicksonDeterminantTenForm a b r s c) b := by
  refine ⟨![0, 1, 0], ?_⟩
  rw [evalQ_dicksonDeterminantTenForm]
  simp

def DeterminantTenClassification : Prop :=
  ∀ Q : Matrix (Fin 3) (Fin 3) ℤ, Q.PosDef → Q.det = 10 →
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        (gram Q change = oneTwoFiveTernaryForm ∨
          gram Q change = determinantTenFormJ ∨
          gram Q change = determinantTenFormK ∨
          gram Q change = determinantTenFormL)

structure DicksonDeterminantTenWitness (n : ℕ) where
  beta : ℕ
  r : ℕ
  c : ℕ
  beta_prime : Nat.Prime beta
  beta_mod_eight : beta % 8 = 3
  determinant :
    (n : ℤ) * (((2 * beta : ℕ) : ℤ) * c - (r : ℤ) ^ 2) -
        ((2 * beta : ℕ) : ℤ) = 10

def DicksonDeterminantTenWitness.form {n : ℕ}
    (witness : DicksonDeterminantTenWitness n) : Matrix (Fin 3) (Fin 3) ℤ :=
  dicksonDeterminantTenForm n (2 * witness.beta) witness.r 1 witness.c

theorem DicksonDeterminantTenWitness.form_posDef {n : ℕ}
    (witness : DicksonDeterminantTenWitness n) (hn : 0 < n) :
    witness.form.PosDef := by
  apply dicksonDeterminantTenForm_posDef
  · exact_mod_cast hn
  · exact_mod_cast Nat.mul_pos (by norm_num : 0 < 2) witness.beta_prime.pos
  · simpa using witness.determinant

theorem DicksonDeterminantTenWitness.form_det {n : ℕ}
    (witness : DicksonDeterminantTenWitness n) : witness.form.det = 10 := by
  rw [DicksonDeterminantTenWitness.form, det_dicksonDeterminantTenForm]
  simpa using witness.determinant

theorem DicksonDeterminantTenWitness.twice_beta_mod_sixteen {n : ℕ}
    (witness : DicksonDeterminantTenWitness n) :
    (2 * witness.beta) % 16 = 6 := by
  have hbeta16lt := Nat.mod_lt witness.beta (by norm_num : 0 < 16)
  have hmodmod : (witness.beta % 16) % 8 = witness.beta % 8 :=
    Nat.mod_mod_of_dvd witness.beta (by norm_num : 8 ∣ 16)
  have hbeta8 := witness.beta_mod_eight
  have hcases : witness.beta % 16 = 3 ∨ witness.beta % 16 = 11 := by
    omega
  rcases hcases with h | h
  · rw [Nat.mul_mod, h]
  · rw [Nat.mul_mod, h]

theorem oneTwoFiveTernaryForm_represents_of_dicksonWitness
    (hclassification : DeterminantTenClassification) {n : ℕ} (hn : 0 < n)
    (hnOdd : Odd n) (witness : DicksonDeterminantTenWitness n) :
    Represents oneTwoFiveTernaryForm (n : ℤ) := by
  obtain ⟨change, hchange, hcanonical | hcanonical | hcanonical | hcanonical⟩ :=
    hclassification witness.form (witness.form_posDef hn) witness.form_det
  · rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        n (2 * witness.beta) witness.r 1 witness.c)
  · exfalso
    apply determinantTenFormJ_not_represents_mod_sixteen_six
      (2 * witness.beta) witness.twice_beta_mod_sixteen
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        n (2 * witness.beta) witness.r 1 witness.c)
  · exfalso
    apply determinantTenFormK_not_represents_mod_sixteen_six
      (2 * witness.beta) witness.twice_beta_mod_sixteen
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        n (2 * witness.beta) witness.r 1 witness.c)
  · exfalso
    apply determinantTenFormL_not_represents_odd n hnOdd
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        n (2 * witness.beta) witness.r 1 witness.c)

structure OneTwoFiveProgressionPrime (a : ℕ) where
  beta : ℕ
  ell : ℕ
  beta_prime : Nat.Prime beta
  beta_eq : beta = 8 * a * (10 * ell + 3) - 5

def OneTwoFiveProgressionPrime.k {a : ℕ} (data : OneTwoFiveProgressionPrime a) : ℕ :=
  10 * data.ell + 3

theorem oneTwoFive_progression_residue_coprime {a : ℕ}
    (ha : 0 < a) (ha10 : Nat.Coprime a 10) :
    Nat.Coprime (24 * a - 5) (80 * a) := by
  have hfiveLe : 5 ≤ 24 * a := by omega
  have haFive : Nat.Coprime a 5 :=
    Nat.Coprime.coprime_dvd_right (by norm_num : 5 ∣ 10) ha10
  have hfiveA : Nat.Coprime 5 a := haFive.symm
  have hfiveTwentyFour : Nat.Coprime 5 24 := by norm_num
  have hfiveProduct : Nat.Coprime 5 (24 * a) :=
    hfiveTwentyFour.mul_right hfiveA
  have hresidueProduct : Nat.Coprime (24 * a - 5) (24 * a) :=
    (Nat.coprime_self_sub_left hfiveLe).mpr hfiveProduct
  have hresidueA : Nat.Coprime (24 * a - 5) a :=
    Nat.Coprime.coprime_dvd_right (by exact dvd_mul_left a 24) hresidueProduct
  have hresidueOdd : (24 * a - 5) % 2 = 1 := by omega
  have hnotTwo : ¬ 2 ∣ 24 * a - 5 := by
    rw [Nat.dvd_iff_mod_eq_zero, hresidueOdd]
    norm_num
  have hresidueTwo : Nat.Coprime (24 * a - 5) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnotTwo).symm
  have hresidueSixteen : Nat.Coprime (24 * a - 5) (2 ^ 4) :=
    hresidueTwo.pow_right 4
  have hnotFiveA : ¬ 5 ∣ a :=
    Nat.prime_five.coprime_iff_not_dvd.mp hfiveA
  have hnotFive : ¬ 5 ∣ 24 * a - 5 := by
    intro hdvd
    have hsum : (24 * a - 5) + 5 = 24 * a := Nat.sub_add_cancel hfiveLe
    have hproduct : 5 ∣ 24 * a := by
      rw [← hsum]
      exact dvd_add hdvd (dvd_refl 5)
    exact hnotFiveA (hfiveTwentyFour.dvd_of_dvd_mul_left hproduct)
  have hresidueFive : Nat.Coprime (24 * a - 5) 5 :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr hnotFive).symm
  have hresidueEighty : Nat.Coprime (24 * a - 5) 80 := by
    convert hresidueSixteen.mul_right hresidueFive using 1
    norm_num
  exact hresidueEighty.mul_right hresidueA

theorem exists_oneTwoFiveProgressionPrime {a : ℕ}
    (ha : 0 < a) (ha10 : Nat.Coprime a 10) :
    Nonempty (OneTwoFiveProgressionPrime a) := by
  classical
  let modulus := 80 * a
  let residue := 24 * a - 5
  have hmodulusPos : 0 < modulus := by simp [modulus, ha]
  have hresidueCoprime : Nat.Coprime residue modulus := by
    simpa [residue, modulus] using oneTwoFive_progression_residue_coprime ha ha10
  have hunit : IsUnit (residue : ZMod modulus) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hresidueCoprime
  haveI : NeZero modulus := ⟨Nat.ne_of_gt hmodulusPos⟩
  obtain ⟨beta, _hbetaGt, hbetaPrime, hbetaEq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus)
      (a := (residue : ZMod modulus)) hunit modulus
  have hfiveLe : 5 ≤ 24 * a := by omega
  have hresidueLt : residue < modulus := by
    dsimp [residue, modulus]
    omega
  have hbetaMod : beta % modulus = residue := by
    have := (ZMod.natCast_eq_natCast_iff' beta residue modulus).mp hbetaEq
    simpa [Nat.mod_eq_of_lt hresidueLt] using this
  have hbetaDecomp := Nat.mod_add_div beta modulus
  let ell := beta / modulus
  refine ⟨⟨beta, ell, hbetaPrime, ?_⟩⟩
  have hbetaAdd : beta + 5 = 8 * a * (10 * ell + 3) := by
    rw [hbetaMod] at hbetaDecomp
    dsimp [residue, modulus, ell] at hbetaDecomp ⊢
    calc
      beta + 5 = (24 * a - 5 + 80 * a * (beta / (80 * a))) + 5 := by
        omega
      _ = (24 * a - 5 + 5) + 80 * a * (beta / (80 * a)) := by omega
      _ = 24 * a + 80 * a * (beta / (80 * a)) := by
        rw [Nat.sub_add_cancel hfiveLe]
      _ = 8 * a * (10 * (beta / (80 * a)) + 3) := by
        ring
  omega

theorem OneTwoFiveProgressionPrime.k_odd {a : ℕ}
    (data : OneTwoFiveProgressionPrime a) : Odd data.k := by
  rw [Nat.odd_iff]
  dsimp [OneTwoFiveProgressionPrime.k]
  omega

theorem OneTwoFiveProgressionPrime.k_mod_five {a : ℕ}
    (data : OneTwoFiveProgressionPrime a) : data.k % 5 = 3 := by
  dsimp [OneTwoFiveProgressionPrime.k]
  omega

theorem OneTwoFiveProgressionPrime.beta_add_five {a : ℕ}
    (data : OneTwoFiveProgressionPrime a) : data.beta + 5 = 8 * a * data.k := by
  have hbetaPos := data.beta_prime.pos
  have hbetaEq := data.beta_eq
  dsimp [OneTwoFiveProgressionPrime.k] at hbetaEq ⊢
  omega

theorem OneTwoFiveProgressionPrime.beta_mod_eight {a : ℕ}
    (data : OneTwoFiveProgressionPrime a) : data.beta % 8 = 3 := by
  have hmod : (data.beta + 5) % 8 = 0 := by
    rw [data.beta_add_five]
    apply Nat.dvd_iff_mod_eq_zero.mp
    refine ⟨a * data.k, ?_⟩
    ring
  omega

theorem jacobi_neg_k_of_oneTwoFiveProgression {a : ℕ}
    (data : OneTwoFiveProgressionPrime a) :
    J(-((data.k : ℕ) : ℤ) | data.beta) = 1 := by
  let k := data.k
  have hkOdd : Odd k := data.k_odd
  have hkFive : k % 5 = 3 := data.k_mod_five
  have hbetaAdd : data.beta + 5 = 8 * a * k := data.beta_add_five
  have hbetaEight : data.beta % 8 = 3 := data.beta_mod_eight
  have hbetaFour : data.beta % 4 = 3 := by omega
  have hbetaOdd : Odd data.beta := by
    rw [Nat.odd_iff]
    omega
  have hJfive : J(5 | k) = -1 := by
    calc
      J(5 | k) = J((k : ℤ) | 5) :=
        jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hkOdd
      _ = -1 := by
        rw [jacobiSym.mod_left, ← Int.natCast_emod, hkFive]
        norm_num
  have hdivNat : k ∣ data.beta + 5 := by
    refine ⟨8 * a, ?_⟩
    rw [hbetaAdd]
    ring
  have hdivInt : (k : ℤ) ∣ (data.beta : ℤ) + 5 := by exact_mod_cast hdivNat
  have hmodEq : (data.beta : ℤ) ≡ (-5 : ℤ) [ZMOD (k : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hneg : (-5 : ℤ) - (data.beta : ℤ) = -((data.beta : ℤ) + 5) := by ring
    rw [hneg]
    exact dvd_neg.mpr hdivInt
  have hJbeta : J((data.beta : ℤ) | k) = J(-5 | k) :=
    jacobiSym.mod_left' hmodEq.eq
  have hkFourLt := Nat.mod_lt k (by norm_num : 0 < 4)
  have hkFourOdd : k % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd k (by norm_num : 2 ∣ 4)]
    exact Nat.odd_iff.mp hkOdd
  have hkCases : k % 4 = 1 ∨ k % 4 = 3 := by omega
  have hJkBeta : J((k : ℤ) | data.beta) = -1 := by
    rcases hkCases with hkFour | hkFour
    · have hJnegFive : J(-5 | k) = -1 := by
        rw [jacobiSym.neg 5 hkOdd, ZMod.χ₄_nat_one_mod_four hkFour, hJfive]
        norm_num
      calc
        J((k : ℤ) | data.beta) = J((data.beta : ℤ) | k) :=
          jacobiSym.quadratic_reciprocity_one_mod_four hkFour hbetaOdd
        _ = J(-5 | k) := hJbeta
        _ = -1 := hJnegFive
    · have hJnegFive : J(-5 | k) = 1 := by
        rw [jacobiSym.neg 5 hkOdd, ZMod.χ₄_nat_three_mod_four hkFour, hJfive]
        norm_num
      calc
        J((k : ℤ) | data.beta) = -J((data.beta : ℤ) | k) :=
          jacobiSym.quadratic_reciprocity_three_mod_four hkFour hbetaFour
        _ = -J(-5 | k) := by rw [hJbeta]
        _ = -1 := by rw [hJnegFive]
  calc
    J(-((data.k : ℕ) : ℤ) | data.beta) =
        ZMod.χ₄ data.beta * J((k : ℤ) | data.beta) := by
      simpa [k] using jacobiSym.neg (k : ℤ) hbetaOdd
    _ = (-1) * (-1) := by
      rw [ZMod.χ₄_nat_three_mod_four hbetaFour, hJkBeta]
    _ = 1 := by norm_num

structure OneTwoFiveRootData (a : ℕ) extends OneTwoFiveProgressionPrime a where
  r : ℕ
  root : 2 * beta ∣ 16 * (10 * ell + 3) + r ^ 2

theorem dicksonDeterminantTenConstruction_determinant {a beta k r c : ℕ}
    (hbetaPos : 0 < beta) (hbeta : beta = 8 * a * k - 5)
    (hc : (2 * beta) * c = 16 * k + r ^ 2) :
    (a : ℤ) * (((2 * beta : ℕ) : ℤ) * c - (r : ℤ) ^ 2) -
        ((2 * beta : ℕ) : ℤ) = 10 := by
  have hfive : 5 ≤ 8 * a * k := by omega
  have hbeta' : (beta : ℤ) = 8 * a * k - 5 := by
    rw [hbeta]
    push_cast [Nat.cast_sub hfive]
    ring
  have hc' : (((2 * beta : ℕ) : ℤ) * c) = 16 * k + (r : ℤ) ^ 2 := by
    exact_mod_cast hc
  have hmiddle : (((2 * beta : ℕ) : ℤ) * c - (r : ℤ) ^ 2) = 16 * k := by
    nlinarith
  rw [hmiddle]
  push_cast
  rw [hbeta']
  ring

def OneTwoFiveRootData.witness {a : ℕ} (data : OneTwoFiveRootData a) :
    DicksonDeterminantTenWitness a where
  beta := data.beta
  r := data.r
  c := (16 * (10 * data.ell + 3) + data.r ^ 2) / (2 * data.beta)
  beta_prime := data.beta_prime
  beta_mod_eight := data.toOneTwoFiveProgressionPrime.beta_mod_eight
  determinant := by
    apply dicksonDeterminantTenConstruction_determinant data.beta_prime.pos data.beta_eq
    exact Nat.mul_div_cancel' data.root

theorem exists_oneTwoFiveRootData {a : ℕ}
    (data : OneTwoFiveProgressionPrime a) : Nonempty (OneTwoFiveRootData a) := by
  have hJ := jacobi_neg_k_of_oneTwoFiveProgression data
  letI : Fact (Nat.Prime data.beta) := ⟨data.beta_prime⟩
  have hsquare : IsSquare (-((data.k : ℕ) : ZMod data.beta)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := data.beta)
        (a := (-((data.k : ℕ) : ℤ))) hJ)
  obtain ⟨q, hq⟩ := hsquare
  have hqRoot : data.beta ∣ data.k + q.val ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff (data.k + q.val ^ 2) data.beta).mp
    push_cast
    rw [ZMod.natCast_zmod_val, pow_two, ← hq]
    ring
  let r := 4 * q.val
  have hroot : 2 * data.beta ∣ 16 * data.k + r ^ 2 := by
    obtain ⟨d, hd⟩ := hqRoot
    refine ⟨8 * d, ?_⟩
    dsimp [r]
    calc
      16 * data.k + (4 * q.val) ^ 2 = 16 * (data.k + q.val ^ 2) := by ring
      _ = 16 * (data.beta * d) := by rw [hd]
      _ = (2 * data.beta) * (8 * d) := by ring
  refine ⟨{ toOneTwoFiveProgressionPrime := data, r := r, root := ?_ }⟩
  simpa [OneTwoFiveProgressionPrime.k] using hroot

def OneTwoFivePrimitiveCoprimeCases : Prop :=
  ∀ a : ℕ, 0 < a → Nat.Coprime a 10 →
    Represents oneTwoFiveTernaryForm (a : ℤ)

theorem odd_of_coprime_ten {a : ℕ} (ha10 : Nat.Coprime a 10) : Odd a := by
  have haTwo : Nat.Coprime a 2 :=
    Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 10) ha10
  have hnotTwo : ¬2 ∣ a :=
    Nat.prime_two.coprime_iff_not_dvd.mp haTwo.symm
  rw [Nat.odd_iff]
  have hmodLt := Nat.mod_lt a (by norm_num : 0 < 2)
  have hmodNe : a % 2 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hnotTwo
  omega

theorem oneTwoFive_primitive_coprime_of_determinantTenClassification
    (hclassification : DeterminantTenClassification) :
    OneTwoFivePrimitiveCoprimeCases := by
  intro a ha ha10
  let progression := Classical.choice (exists_oneTwoFiveProgressionPrime ha ha10)
  let rootData := Classical.choice (exists_oneTwoFiveRootData progression)
  exact oneTwoFiveTernaryForm_represents_of_dicksonWitness hclassification ha
    (odd_of_coprime_ten ha10) rootData.witness

end Submission.Escalator
