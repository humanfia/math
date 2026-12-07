import Submission.Escalator.RegularTernaryLeaves
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

def alternateDeterminantThreeForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 1; 0, 1, 2]

theorem evalQ_alternateDeterminantThreeForm (x : Fin 3 → ℤ) :
    evalQ alternateDeterminantThreeForm x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 2 * x 2 ^ 2 := by
  simp [alternateDeterminantThreeForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

private theorem zmod_eight_alternateDeterminantThreeForm_ne_five :
    ∀ x y z : ZMod 8,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 ≠ 5 := by
  decide

theorem alternateDeterminantThreeForm_not_represents_mod_eight_five (m : ℕ)
    (hm : m % 8 = 5) : ¬ Represents alternateDeterminantThreeForm (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_alternateDeterminantThreeForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 8)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 8) = 5 :=
    (ZMod.natCast_eq_natCast_iff' m 5 8).mpr (by simpa using hm)
  rw [hmcast] at hcast
  exact zmod_eight_alternateDeterminantThreeForm_ne_five _ _ _ hcast

def dicksonDeterminantThreeForm (a p r s c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, 0, s; 0, p, r; s, r, c]

theorem evalQ_dicksonDeterminantThreeForm (a p r s c : ℤ) (x : Fin 3 → ℤ) :
    evalQ (dicksonDeterminantThreeForm a p r s c) x =
      a * x 0 ^ 2 + p * x 1 ^ 2 + c * x 2 ^ 2 +
        2 * r * x 1 * x 2 + 2 * s * x 0 * x 2 := by
  simp [dicksonDeterminantThreeForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem det_dicksonDeterminantThreeForm (a p r s c : ℤ) :
    (dicksonDeterminantThreeForm a p r s c).det =
      a * (p * c - r ^ 2) - p * s ^ 2 := by
  simp [dicksonDeterminantThreeForm, Matrix.det_fin_three]
  ring

theorem dicksonDeterminantThreeForm_posDef {a p r s c : ℤ}
    (ha : 0 < a) (hp : 0 < p)
    (hdet : a * (p * c - r ^ 2) - p * s ^ 2 = 3) :
    (dicksonDeterminantThreeForm a p r s c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dicksonDeterminantThreeForm]
  · intro x hx
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    simp [dicksonDeterminantThreeForm]
    have hdot :
        x 0 * (a * x 0 + s * x 2) +
            x 1 * (p * x 1 + r * x 2) +
            x 2 * (s * x 0 + r * x 1 + c * x 2) =
          a * x 0 ^ 2 + p * x 1 ^ 2 + c * x 2 ^ 2 +
            2 * r * x 1 * x 2 + 2 * s * x 0 * x 2 := by
      ring
    rw [hdot]
    have hidentity :
        a * p *
            (a * x 0 ^ 2 + p * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) =
          p * (a * x 0 + s * x 2) ^ 2 +
            a * (p * x 1 + r * x 2) ^ 2 + 3 * x 2 ^ 2 := by
      rw [← hdet]
      ring
    have hap : 0 < a * p := mul_pos ha hp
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
        have hsecond : 0 ≤ p * x 1 ^ 2 := mul_nonneg hp.le (sq_nonneg (x 1))
        simp [hz]
        nlinarith
      · have hx1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        have hfirst : 0 ≤ a * x 0 ^ 2 := mul_nonneg ha.le (sq_nonneg (x 0))
        have hsecond : 0 < p * x 1 ^ 2 := mul_pos hp hx1sq
        simp [hz]
        nlinarith
    · have hzsq : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hz
      have hrhs :
          0 < p * (a * x 0 + s * x 2) ^ 2 +
            a * (p * x 1 + r * x 2) ^ 2 + 3 * x 2 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + s * x 2),
          sq_nonneg (p * x 1 + r * x 2)]
      have hproduct :
          0 < a * p *
            (a * x 0 ^ 2 + p * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) := by
        rw [hidentity]
        exact hrhs
      nlinarith

theorem dicksonDeterminantThreeForm_represents_first (a p r s c : ℤ) :
    Represents (dicksonDeterminantThreeForm a p r s c) a := by
  refine ⟨![1, 0, 0], ?_⟩
  rw [evalQ_dicksonDeterminantThreeForm]
  simp

theorem dicksonDeterminantThreeForm_represents_second (a p r s c : ℤ) :
    Represents (dicksonDeterminantThreeForm a p r s c) p := by
  refine ⟨![0, 1, 0], ?_⟩
  rw [evalQ_dicksonDeterminantThreeForm]
  simp

def DeterminantThreeClassification : Prop :=
  ∀ Q : Matrix (Fin 3) (Fin 3) ℤ, Q.PosDef → Q.det = 3 →
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        (gram Q change = oneOneThreeTernaryForm ∨
          gram Q change = alternateDeterminantThreeForm)

structure DicksonDeterminantThreeWitness (n : ℕ) where
  p : ℕ
  r : ℕ
  s : ℤ
  c : ℕ
  p_pos : 0 < p
  p_mod_eight : p % 8 = 5
  determinant :
    ((n : ℤ) * ((p : ℤ) * c - (r : ℤ) ^ 2) - (p : ℤ) * s ^ 2) = 3

def DicksonDeterminantThreeWitness.form {n : ℕ}
    (witness : DicksonDeterminantThreeWitness n) : Matrix (Fin 3) (Fin 3) ℤ :=
  dicksonDeterminantThreeForm n witness.p witness.r witness.s witness.c

theorem DicksonDeterminantThreeWitness.form_posDef {n : ℕ}
    (witness : DicksonDeterminantThreeWitness n) (hn : 0 < n) :
    witness.form.PosDef := by
  apply dicksonDeterminantThreeForm_posDef
  · exact_mod_cast hn
  · exact_mod_cast witness.p_pos
  · exact witness.determinant

theorem DicksonDeterminantThreeWitness.form_det {n : ℕ}
    (witness : DicksonDeterminantThreeWitness n) : witness.form.det = 3 := by
  rw [DicksonDeterminantThreeWitness.form, det_dicksonDeterminantThreeForm]
  exact witness.determinant

theorem oneOneThreeTernaryForm_represents_of_dicksonWitness
    (hclassification : DeterminantThreeClassification) {n : ℕ} (hn : 0 < n)
    (witness : DicksonDeterminantThreeWitness n) :
    Represents oneOneThreeTernaryForm (n : ℤ) := by
  obtain ⟨change, hchange, hcanonical | hcanonical⟩ :=
    hclassification witness.form (witness.form_posDef hn) witness.form_det
  · rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantThreeForm_represents_first
        n witness.p witness.r witness.s witness.c)
  · exfalso
    apply alternateDeterminantThreeForm_not_represents_mod_eight_five
      witness.p witness.p_mod_eight
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantThreeForm_represents_second
        n witness.p witness.r witness.s witness.c)

theorem dicksonFirstConstruction_determinant {a p r c t : ℕ}
    (hp_pos : 0 < p) (hp : p = 8 * a * t - 3) (hc : p * c = 8 * t + r ^ 2) :
    ((a : ℤ) * ((p : ℤ) * c - (r : ℤ) ^ 2) - (p : ℤ)) = 3 := by
  have hthree : 3 ≤ 8 * a * t := by omega
  have hp' : (p : ℤ) = 8 * a * t - 3 := by
    rw [hp]
    push_cast [Nat.cast_sub hthree]
    ring
  have hc' : (p : ℤ) * c = 8 * t + (r : ℤ) ^ 2 := by
    exact_mod_cast hc
  rw [hp'] at hc'
  rw [hp']
  have hfactor : (8 * (a : ℤ) * t - 3) * c - (r : ℤ) ^ 2 = 8 * t := by
    nlinarith
  rw [hfactor]
  ring

private theorem mod_eight_eq_five_of_eq_eight_mul_sub_three {a p t : ℕ}
    (hp_pos : 0 < p) (hp : p = 8 * a * t - 3) : p % 8 = 5 := by
  have hthree : 3 ≤ 8 * a * t := by omega
  have hpadd : p + 3 = 8 * (a * t) := by
    calc
      p + 3 = (8 * a * t - 3) + 3 := by rw [hp]
      _ = 8 * a * t := Nat.sub_add_cancel hthree
      _ = 8 * (a * t) := by ring
  have hmod : (p + 3) % 8 = 0 := by rw [hpadd]; simp
  omega

def dicksonFirstConstructionWitness {a p r c t : ℕ}
    (hp_pos : 0 < p) (hp : p = 8 * a * t - 3) (hc : p * c = 8 * t + r ^ 2) :
    DicksonDeterminantThreeWitness a where
  p := p
  r := r
  s := 1
  c := c
  p_pos := hp_pos
  p_mod_eight := mod_eight_eq_five_of_eq_eight_mul_sub_three hp_pos hp
  determinant := by
    simpa using dicksonFirstConstruction_determinant hp_pos hp hc

theorem dicksonSecondConstruction_determinant {a p r c t P : ℕ}
    (hp_pos : 0 < p) (hp : p = 8 * a * t - 3) (hP : p * P = 8 * t + 3 * r ^ 2)
    (hc : P + a = 3 * c + 2) :
    ((3 * a : ℕ) : ℤ) * ((p : ℤ) * c - (r : ℤ) ^ 2) -
        (p : ℤ) * (1 - (a : ℤ)) ^ 2 = 3 := by
  have hthree : 3 ≤ 8 * a * t := by omega
  have hp' : (p : ℤ) = 8 * a * t - 3 := by
    rw [hp]
    push_cast [Nat.cast_sub hthree]
    ring
  have hP' : (p : ℤ) * P = 8 * t + 3 * (r : ℤ) ^ 2 := by
    exact_mod_cast hP
  have hc' : (P : ℤ) + a = 3 * c + 2 := by
    exact_mod_cast hc
  have hcmul := congrArg (fun value : ℤ => (p : ℤ) * value) hc'
  have hmiddle :
      3 * ((p : ℤ) * c - (r : ℤ) ^ 2) =
        8 * t + (p : ℤ) * ((a : ℤ) - 2) := by
    nlinarith
  calc
    ((3 * a : ℕ) : ℤ) * ((p : ℤ) * c - (r : ℤ) ^ 2) -
          (p : ℤ) * (1 - (a : ℤ)) ^ 2 =
        (a : ℤ) * (3 * ((p : ℤ) * c - (r : ℤ) ^ 2)) -
          (p : ℤ) * (1 - (a : ℤ)) ^ 2 := by push_cast; ring
    _ = (a : ℤ) * (8 * t + (p : ℤ) * ((a : ℤ) - 2)) -
          (p : ℤ) * (1 - (a : ℤ)) ^ 2 := by rw [hmiddle]
    _ = 8 * (a : ℤ) * t - p := by ring
    _ = 3 := by rw [hp']; ring

def dicksonSecondConstructionWitness {a p r c t P : ℕ}
    (hp_pos : 0 < p) (hp : p = 8 * a * t - 3)
    (hP : p * P = 8 * t + 3 * r ^ 2) (hc : P + a = 3 * c + 2) :
    DicksonDeterminantThreeWitness (3 * a) where
  p := p
  r := r
  s := 1 - (a : ℤ)
  c := c
  p_pos := hp_pos
  p_mod_eight := mod_eight_eq_five_of_eq_eight_mul_sub_three hp_pos hp
  determinant := dicksonSecondConstruction_determinant hp_pos hp hP hc

structure DicksonProgressionPrime (a : ℕ) where
  p : ℕ
  t : ℕ
  p_prime : Nat.Prime p
  p_eq : p = 8 * a * t - 3

theorem exists_dicksonProgressionPrime {a : ℕ} (ha : 0 < a) (ha3 : a % 3 ≠ 0) :
    Nonempty (DicksonProgressionPrime a) := by
  classical
  let modulus := 8 * a
  have hmodulusPos : 0 < modulus := by simp [modulus, ha]
  have hthree : 3 ≤ modulus := by simp [modulus]; omega
  have hnotDvd : ¬ 3 ∣ a := (Nat.dvd_iff_mod_eq_zero).not.mpr ha3
  have hcoprimeThreeA : Nat.Coprime 3 a :=
    Nat.prime_three.coprime_iff_not_dvd.mpr hnotDvd
  have hcoprimeThreeModulus : Nat.Coprime 3 modulus := by
    change Nat.Coprime 3 (8 * a)
    rw [Nat.coprime_mul_iff_right]
    exact ⟨by norm_num, hcoprimeThreeA⟩
  have hresidueCoprime : Nat.Coprime (modulus - 3) modulus :=
    (Nat.coprime_self_sub_left hthree).mpr hcoprimeThreeModulus
  have hunit : IsUnit ((modulus - 3 : ℕ) : ZMod modulus) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hresidueCoprime
  haveI : NeZero modulus := ⟨Nat.ne_of_gt hmodulusPos⟩
  obtain ⟨p, _hpgt, hpprime, hpeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus)
      (a := ((modulus - 3 : ℕ) : ZMod modulus)) hunit modulus
  have hresidueLt : modulus - 3 < modulus := by omega
  have hpmod : p % modulus = modulus - 3 := by
    have := (ZMod.natCast_eq_natCast_iff' p (modulus - 3) modulus).mp hpeq
    simpa [Nat.mod_eq_of_lt hresidueLt] using this
  have hpdecomp := Nat.mod_add_div p modulus
  refine ⟨⟨p, p / modulus + 1, hpprime, ?_⟩⟩
  have hpadd : p + 3 = modulus * (p / modulus + 1) := by
    rw [hpmod] at hpdecomp
    calc
      p + 3 = (modulus - 3 + modulus * (p / modulus)) + 3 := by omega
      _ = modulus * (p / modulus + 1) := by
        rw [Nat.mul_add]
        omega
  have hform : p = modulus * (p / modulus + 1) - 3 := by omega
  simpa [modulus, Nat.mul_assoc] using hform

theorem exists_dicksonProgressionPrime_mod_three {a : ℕ}
    (ha : 0 < a) (ha3 : a % 3 ≠ 0) :
    ∃ data : DicksonProgressionPrime a, data.p % 3 = a % 3 := by
  classical
  let modulus := 8 * a
  have hmodulusPos : 0 < modulus := by simp [modulus, ha]
  have hthree : 3 ≤ modulus := by simp [modulus]; omega
  have hnotDvd : ¬ 3 ∣ a := (Nat.dvd_iff_mod_eq_zero).not.mpr ha3
  have hcoprimeThreeA : Nat.Coprime 3 a :=
    Nat.prime_three.coprime_iff_not_dvd.mpr hnotDvd
  have hcoprimeThreeModulus : Nat.Coprime 3 modulus := by
    change Nat.Coprime 3 (8 * a)
    rw [Nat.coprime_mul_iff_right]
    exact ⟨by norm_num, hcoprimeThreeA⟩
  have hcoprimeModulusThree : Nat.Coprime modulus 3 := hcoprimeThreeModulus.symm
  have hresidueCoprime : Nat.Coprime (modulus - 3) modulus :=
    (Nat.coprime_self_sub_left hthree).mpr hcoprimeThreeModulus
  have hunitModulus : IsUnit ((modulus - 3 : ℕ) : ZMod modulus) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hresidueCoprime
  have hcoprimeAThree : Nat.Coprime a 3 := hcoprimeThreeA.symm
  have hunitThree : IsUnit (a : ZMod 3) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcoprimeAThree
  let equivalence : ZMod (modulus * 3) ≃+* ZMod modulus × ZMod 3 :=
    ZMod.chineseRemainder hcoprimeModulusThree
  let residue : ZMod (modulus * 3) :=
    equivalence.symm (((modulus - 3 : ℕ) : ZMod modulus), (a : ZMod 3))
  have hpairUnit : IsUnit (((modulus - 3 : ℕ) : ZMod modulus), (a : ZMod 3)) :=
    (Prod.isUnit_iff).mpr ⟨hunitModulus, hunitThree⟩
  have hresidueUnit : IsUnit residue := by
    simpa [residue] using (equivalence.symm.toRingHom.isUnit_map hpairUnit)
  have hcombinedPos : 0 < modulus * 3 := Nat.mul_pos hmodulusPos (by norm_num)
  haveI : NeZero (modulus * 3) := ⟨Nat.ne_of_gt hcombinedPos⟩
  obtain ⟨p, _hpgt, hpprime, hpeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus * 3) (a := residue)
      hresidueUnit (modulus * 3)
  have hpair : equivalence (p : ZMod (modulus * 3)) =
      (((modulus - 3 : ℕ) : ZMod modulus), (a : ZMod 3)) := by
    have := congrArg equivalence hpeq
    simpa [residue] using this
  have hpModulusCast : (p : ZMod modulus) = (modulus - 3 : ℕ) := by
    have := congrArg Prod.fst hpair
    simpa [equivalence] using this
  have hpThreeCast : (p : ZMod 3) = (a : ZMod 3) := by
    have := congrArg Prod.snd hpair
    simpa [equivalence] using this
  have hresidueLt : modulus - 3 < modulus := by omega
  have hpmod : p % modulus = modulus - 3 := by
    have := (ZMod.natCast_eq_natCast_iff' p (modulus - 3) modulus).mp hpModulusCast
    simpa [Nat.mod_eq_of_lt hresidueLt] using this
  have hpdecomp := Nat.mod_add_div p modulus
  let t := p / modulus + 1
  have hpadd : p + 3 = modulus * t := by
    rw [hpmod] at hpdecomp
    dsimp [t]
    calc
      p + 3 = (modulus - 3 + modulus * (p / modulus)) + 3 := by omega
      _ = modulus * (p / modulus + 1) := by rw [Nat.mul_add]; omega
  have hpform : p = 8 * a * t - 3 := by
    have : p = modulus * t - 3 := by omega
    simpa [modulus] using this
  have hpmod3 : p % 3 = a % 3 :=
    (ZMod.natCast_eq_natCast_iff' p a 3).mp hpThreeCast
  exact ⟨⟨p, t, hpprime, hpform⟩, hpmod3⟩

structure DicksonFirstConstructionData (a : ℕ) extends DicksonProgressionPrime a where
  r : ℕ
  c : ℕ
  congruence : p * c = 8 * t + r ^ 2

structure DicksonSecondConstructionData (a : ℕ) extends DicksonProgressionPrime a where
  r : ℕ
  P : ℕ
  c : ℕ
  congruence : p * P = 8 * t + 3 * r ^ 2
  coefficient : P + a = 3 * c + 2

structure DicksonFirstRootData (a : ℕ) extends DicksonProgressionPrime a where
  r : ℕ
  root : p ∣ 8 * t + r ^ 2

structure DicksonSecondRootData (a : ℕ) extends DicksonProgressionPrime a where
  r : ℕ
  root : p ∣ 8 * t + 3 * r ^ 2

theorem DicksonProgressionPrime.p_mod_eight {a : ℕ} (data : DicksonProgressionPrime a) :
    data.p % 8 = 5 :=
  mod_eight_eq_five_of_eq_eight_mul_sub_three data.p_prime.pos data.p_eq

theorem DicksonProgressionPrime.p_add_three {a : ℕ} (data : DicksonProgressionPrime a) :
    data.p + 3 = 8 * a * data.t := by
  have hpPos := data.p_prime.pos
  have hpEq := data.p_eq
  have hthree : 3 ≤ 8 * a * data.t := by omega
  rw [data.p_eq]
  exact Nat.sub_add_cancel hthree

private theorem jacobi_neg_three_of_odd {a : ℕ} (haOdd : Odd a) (ha3 : a % 3 ≠ 0) :
    J(-3 | a) = if a % 3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_right (-3) haOdd]
  change J(-3 | a % 12) = if a % 3 = 1 then 1 else -1
  have ha12lt : a % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have haModMod : (a % 12) % 3 = a % 3 :=
    Nat.mod_mod_of_dvd a (by norm_num : 3 ∣ 12)
  have haOddMod : (a % 12) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 12)]
    exact Nat.odd_iff.mp haOdd
  have hcases : a % 12 = 1 ∨ a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 := by
    omega
  rcases hcases with h | h | h | h <;> rw [h] <;> norm_num <;> omega

theorem jacobi_neg_of_dickson_progression {a p t : ℕ}
    (ha : 0 < a) (ha3 : a % 3 ≠ 0) (hpprime : Nat.Prime p)
    (hpeq : p = 8 * a * t - 3) :
    J(-(a : ℤ) | p) = if a % 3 = 1 then 1 else -1 := by
  induction a using Nat.strong_induction_on generalizing p t with
  | ind a ih =>
      let data : DicksonProgressionPrime a := ⟨p, t, hpprime, hpeq⟩
      have hp8 : p % 8 = 5 := data.p_mod_eight
      have hpOdd : Odd p := by
        rw [Nat.odd_iff]
        omega
      rcases a.even_or_odd with haEven | haOdd
      · obtain ⟨b, hab⟩ := haEven
        have hab' : a = b + b := hab
        have hbpos : 0 < b := by omega
        have hblt : b < a := by omega
        have hb3 : b % 3 ≠ 0 := by
          have haddmod := Nat.add_mod b b 3
          omega
        have hpeq' : p = 8 * b * (2 * t) - 3 := by
          rw [hpeq, hab']
          congr 1
          ring
        have ihb := ih b hblt hbpos hb3 hpprime hpeq'
        have hJtwo : J(2 | p) = -1 := by
          calc
            J(2 | p) = ZMod.χ₈ p := jacobiSym.at_two hpOdd
            _ = -1 := by rw [ZMod.χ₈_nat_mod_eight, hp8]; norm_num
        rw [hab']
        calc
          J(-((b + b : ℕ) : ℤ) | p) = J((2 : ℤ) * (-(b : ℤ)) | p) := by
            congr 2
            push_cast
            ring
          _ = J(2 | p) * J(-(b : ℤ) | p) := jacobiSym.mul_left _ _ _
          _ = (-1) * (if b % 3 = 1 then 1 else -1) := by rw [hJtwo, ihb]
          _ = if (b + b) % 3 = 1 then 1 else -1 := by
            have haddmod := Nat.add_mod b b 3
            have hbmodlt := Nat.mod_lt b (by norm_num : 0 < 3)
            interval_cases hbmod : b % 3 <;> simp_all
      · have hp4 : p % 4 = 1 := by omega
        have hchi4 : ZMod.χ₄ (p : ℕ) = 1 := ZMod.χ₄_nat_one_mod_four hp4
        have hpAdd := data.p_add_three
        have hdvdNat : a ∣ p + 3 := by
          refine ⟨8 * t, ?_⟩
          calc
            p + 3 = 8 * a * t := hpAdd
            _ = a * (8 * t) := by ring
        have hdvdInt : (a : ℤ) ∣ (p : ℤ) + 3 := by exact_mod_cast hdvdNat
        have hmodEq : (p : ℤ) ≡ (-3 : ℤ) [ZMOD (a : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have hneg : (-3 : ℤ) - (p : ℤ) = -((p : ℤ) + 3) := by ring
          rw [hneg]
          exact dvd_neg.mpr hdvdInt
        calc
          J(-(a : ℤ) | p) = ZMod.χ₄ p * J((a : ℤ) | p) :=
            jacobiSym.neg (a : ℤ) hpOdd
          _ = J((a : ℤ) | p) := by rw [hchi4]; simp
          _ = J((p : ℤ) | a) :=
            jacobiSym.quadratic_reciprocity_one_mod_four' haOdd hp4
          _ = J(-3 | a) := jacobiSym.mod_left' hmodEq.eq
          _ = if a % 3 = 1 then 1 else -1 := jacobi_neg_three_of_odd haOdd ha3

def DicksonFirstRootData.constructionData {a : ℕ} (data : DicksonFirstRootData a) :
    DicksonFirstConstructionData a where
  toDicksonProgressionPrime := data.toDicksonProgressionPrime
  r := data.r
  c := (8 * data.t + data.r ^ 2) / data.p
  congruence := Nat.mul_div_cancel' data.root

private theorem zmod_three_second_quotient :
    ∀ a p t P : ZMod 3,
      a = 1 → p = 2 * a * t → p * P = 2 * t → p ≠ 0 → P = 1 := by
  decide

theorem DicksonSecondRootData.quotient_mod_three {a : ℕ}
    (data : DicksonSecondRootData a) (ha3 : a % 3 = 1) :
    ((8 * data.t + 3 * data.r ^ 2) / data.p) % 3 = 1 := by
  let P := (8 * data.t + 3 * data.r ^ 2) / data.p
  have hP : data.p * P = 8 * data.t + 3 * data.r ^ 2 :=
    Nat.mul_div_cancel' data.root
  have haCast : (a : ZMod 3) = 1 :=
    (ZMod.natCast_eq_natCast_iff' a 1 3).mpr (by simpa using ha3)
  have hpCastRaw := congrArg (fun value : ℕ => (value : ZMod 3)) data.p_add_three
  have hpCast : (data.p : ZMod 3) = 2 * (a : ZMod 3) * data.t := by
    push_cast at hpCastRaw
    have hthree : (3 : ZMod 3) = 0 := by decide
    have height : (8 : ZMod 3) = 2 := by decide
    rw [hthree, height] at hpCastRaw
    simpa using hpCastRaw
  have hPCastRaw := congrArg (fun value : ℕ => (value : ZMod 3)) hP
  have hPCast : (data.p : ZMod 3) * P = 2 * data.t := by
    push_cast at hPCastRaw
    have hthree : (3 : ZMod 3) = 0 := by decide
    have height : (8 : ZMod 3) = 2 := by decide
    rw [hthree, height] at hPCastRaw
    simpa using hPCastRaw
  have hpNeThree : data.p ≠ 3 := by
    intro hp
    have hpmod := data.p_mod_eight
    omega
  have hpNotDvd : ¬ 3 ∣ data.p := by
    rw [data.p_prime.dvd_iff_eq (by norm_num : 3 ≠ 1)]
    exact hpNeThree
  have hpCastNe : (data.p : ZMod 3) ≠ 0 := by
    intro hpzero
    exact hpNotDvd ((ZMod.natCast_eq_zero_iff data.p 3).mp hpzero)
  have hPone : (P : ZMod 3) = 1 :=
    zmod_three_second_quotient _ _ _ _ haCast hpCast hPCast hpCastNe
  change P % 3 = 1
  exact (ZMod.natCast_eq_natCast_iff' P 1 3).mp (by simpa using hPone)

def DicksonSecondRootData.constructionData {a : ℕ}
    (data : DicksonSecondRootData a) (ha3 : a % 3 = 1) :
    DicksonSecondConstructionData a where
  toDicksonProgressionPrime := data.toDicksonProgressionPrime
  r := data.r
  P := (8 * data.t + 3 * data.r ^ 2) / data.p
  c := (((8 * data.t + 3 * data.r ^ 2) / data.p) + a) / 3
  congruence := Nat.mul_div_cancel' data.root
  coefficient := by
    have hPmod := data.quotient_mod_three ha3
    have hmod : (((8 * data.t + 3 * data.r ^ 2) / data.p) + a) % 3 = 2 := by
      omega
    have hdecomp := Nat.mod_add_div
      (((8 * data.t + 3 * data.r ^ 2) / data.p) + a) 3
    omega

def DicksonFirstConstructionData.witness {a : ℕ}
    (data : DicksonFirstConstructionData a) :
    DicksonDeterminantThreeWitness a :=
  dicksonFirstConstructionWitness data.p_prime.pos data.p_eq data.congruence

def DicksonSecondConstructionData.witness {a : ℕ}
    (data : DicksonSecondConstructionData a) :
    DicksonDeterminantThreeWitness (3 * a) :=
  dicksonSecondConstructionWitness data.p_prime.pos data.p_eq data.congruence
    data.coefficient

def OneOneThreeFirstConstructionCases : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → Nonempty (DicksonFirstConstructionData a)

def OneOneThreeSecondConstructionCases : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 = 1 → Nonempty (DicksonSecondConstructionData a)

def OneOneThreeFirstRootCases : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → Nonempty (DicksonFirstRootData a)

def OneOneThreeSecondRootCases : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 = 1 → Nonempty (DicksonSecondRootData a)

theorem oneOneThree_first_root_cases : OneOneThreeFirstRootCases := by
  intro a ha ha3
  obtain ⟨data, hpmod3⟩ := exists_dicksonProgressionPrime_mod_three ha ha3
  have hp4 : data.p % 4 = 1 := by
    have hp8 := data.p_mod_eight
    omega
  have hJthree : J(3 | data.p) = if a % 3 = 1 then 1 else -1 := by
    calc
      J(3 | data.p) = J((data.p : ℤ) | 3) :=
        jacobiSym.quadratic_reciprocity_one_mod_four' (by norm_num : Odd 3) hp4
      _ = if a % 3 = 1 then 1 else -1 := by
        rw [jacobiSym.mod_left, ← Int.natCast_emod, hpmod3]
        have ha3lt := Nat.mod_lt a (by norm_num : 0 < 3)
        have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases hcases with h | h <;> rw [h] <;> norm_num
  have hJnegA := jacobi_neg_of_dickson_progression ha ha3 data.p_prime data.p_eq
  have hJ : J(-((3 * a : ℕ) : ℤ) | data.p) = 1 := by
    calc
      J(-((3 * a : ℕ) : ℤ) | data.p) = J((3 : ℤ) * (-(a : ℤ)) | data.p) := by
        congr 2
        push_cast
        ring
      _ = J(3 | data.p) * J(-(a : ℤ) | data.p) := jacobiSym.mul_left _ _ _
      _ = (if a % 3 = 1 then 1 else -1) ^ 2 := by rw [hJthree, hJnegA]; ring
      _ = 1 := by split <;> norm_num
  letI : Fact (Nat.Prime data.p) := ⟨data.p_prime⟩
  have hsquare : IsSquare (-((3 * a : ℕ) : ZMod data.p)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := data.p)
        (a := (-((3 * a : ℕ) : ℤ))) hJ)
  obtain ⟨s, hs⟩ := hsquare
  have htpos : 0 < data.t := by
    by_contra ht
    have htzero : data.t = 0 := Nat.eq_zero_of_not_pos ht
    have hpzero : data.p = 0 := by simp [data.p_eq, htzero]
    exact data.p_prime.ne_zero hpzero
  have hmul : 8 * a ≤ 8 * a * data.t := by
    simpa using Nat.mul_le_mul_left (8 * a) htpos
  have hpgt : a < data.p := by
    rw [data.p_eq]
    omega
  have hpNotDvdA : ¬ data.p ∣ a := by
    intro hdvd
    exact (Nat.not_le_of_lt hpgt) (Nat.le_of_dvd ha hdvd)
  have haNe : (a : ZMod data.p) ≠ 0 := by
    intro hazero
    exact hpNotDvdA ((ZMod.natCast_eq_zero_iff a data.p).mp hazero)
  let r : ZMod data.p := s * (a : ZMod data.p)⁻¹
  have har : (a : ZMod data.p) * r ^ 2 = -3 := by
    dsimp [r]
    rw [pow_two, mul_mul_mul_comm, ← hs]
    push_cast
    field_simp
  have hprogressRaw := congrArg (fun value : ℕ => (value : ZMod data.p)) data.p_add_three
  have hprogress : (3 : ZMod data.p) = 8 * (a : ZMod data.p) * data.t := by
    push_cast at hprogressRaw
    rw [ZMod.natCast_self] at hprogressRaw
    simpa using hprogressRaw
  have hrootZ : r ^ 2 = -(8 * (data.t : ZMod data.p)) := by
    apply mul_left_cancel₀ haNe
    calc
      (a : ZMod data.p) * r ^ 2 = -3 := har
      _ = (a : ZMod data.p) * (-(8 * (data.t : ZMod data.p))) := by
        rw [hprogress]
        ring
  refine ⟨{ toDicksonProgressionPrime := data, r := r.val, root := ?_ }⟩
  apply (ZMod.natCast_eq_zero_iff (8 * data.t + r.val ^ 2) data.p).mp
  push_cast
  rw [ZMod.natCast_zmod_val, hrootZ]
  ring

theorem oneOneThree_second_root_cases : OneOneThreeSecondRootCases := by
  intro a ha ha3
  have ha3ne : a % 3 ≠ 0 := by omega
  let data := Classical.choice (exists_dicksonProgressionPrime ha ha3ne)
  have hJ : J(-(a : ℤ) | data.p) = 1 := by
    have hgeneral := jacobi_neg_of_dickson_progression ha ha3ne data.p_prime data.p_eq
    simpa [ha3] using hgeneral
  letI : Fact (Nat.Prime data.p) := ⟨data.p_prime⟩
  have hsquare : IsSquare (-(a : ZMod data.p)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := data.p) (a := (-(a : ℤ))) hJ)
  obtain ⟨s, hs⟩ := hsquare
  have htpos : 0 < data.t := by
    by_contra ht
    have htzero : data.t = 0 := Nat.eq_zero_of_not_pos ht
    have hpzero : data.p = 0 := by simp [data.p_eq, htzero]
    exact data.p_prime.ne_zero hpzero
  have hmul : 8 * a ≤ 8 * a * data.t := by
    simpa using Nat.mul_le_mul_left (8 * a) htpos
  have hpgt : a < data.p := by
    rw [data.p_eq]
    omega
  have hpNotDvdA : ¬ data.p ∣ a := by
    intro hdvd
    exact (Nat.not_le_of_lt hpgt) (Nat.le_of_dvd ha hdvd)
  have haNe : (a : ZMod data.p) ≠ 0 := by
    intro hazero
    exact hpNotDvdA ((ZMod.natCast_eq_zero_iff a data.p).mp hazero)
  let r : ZMod data.p := s * (a : ZMod data.p)⁻¹
  have har : (a : ZMod data.p) * r ^ 2 = -1 := by
    dsimp [r]
    rw [pow_two, mul_mul_mul_comm, ← hs]
    field_simp
  have hprogressRaw := congrArg (fun value : ℕ => (value : ZMod data.p)) data.p_add_three
  have hprogress : (3 : ZMod data.p) = 8 * (a : ZMod data.p) * data.t := by
    push_cast at hprogressRaw
    rw [ZMod.natCast_self] at hprogressRaw
    simpa using hprogressRaw
  have hrootZ : (3 : ZMod data.p) * r ^ 2 = -(8 * (data.t : ZMod data.p)) := by
    calc
      (3 : ZMod data.p) * r ^ 2 = (8 * (a : ZMod data.p) * data.t) * r ^ 2 := by
        rw [hprogress]
      _ = 8 * (data.t : ZMod data.p) * ((a : ZMod data.p) * r ^ 2) := by ring
      _ = -(8 * (data.t : ZMod data.p)) := by rw [har]; ring
  refine ⟨{ toDicksonProgressionPrime := data, r := r.val, root := ?_ }⟩
  apply (ZMod.natCast_eq_zero_iff (8 * data.t + 3 * r.val ^ 2) data.p).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  calc
    (8 : ZMod data.p) * data.t + 3 * r ^ 2 =
        (8 : ZMod data.p) * data.t + (-(8 * (data.t : ZMod data.p))) := by
      rw [hrootZ]
    _ = 0 := by ring

theorem oneOneThree_construction_cases_of_root_cases
    (hfirst : OneOneThreeFirstRootCases) (hsecond : OneOneThreeSecondRootCases) :
    OneOneThreeFirstConstructionCases ∧ OneOneThreeSecondConstructionCases := by
  constructor
  · intro a ha ha3
    exact ⟨(Classical.choice (hfirst a ha ha3)).constructionData⟩
  · intro a ha ha3
    exact ⟨(Classical.choice (hsecond a ha ha3)).constructionData ha3⟩

def OneOneThreeDicksonWitnesses : Prop :=
  ∀ n : ℕ, 0 < n → ¬ IsOneOneThreeException n →
    Nonempty (DicksonDeterminantThreeWitness n)

def OneOneThreeReducedDicksonWitnesses : Prop :=
  ∀ n : ℕ, 0 < n → n % 9 ≠ 0 → ¬ IsOneOneThreeException n →
    Nonempty (DicksonDeterminantThreeWitness n)

theorem oneOneThree_exception_mul_nine {n : ℕ} (hn : IsOneOneThreeException n) :
    IsOneOneThreeException (9 * n) := by
  obtain ⟨a, k, rfl⟩ := hn
  refine ⟨a + 1, k, ?_⟩
  simp [pow_succ]
  ring

theorem oneOneThree_reduced_residue_split {n : ℕ}
    (hnmod : n % 9 ≠ 0) (hnexception : ¬ IsOneOneThreeException n) :
    n % 3 ≠ 0 ∨ ∃ a : ℕ, n = 3 * a ∧ a % 3 = 1 := by
  by_cases hnthree : n % 3 = 0
  · right
    have hnthreeDvd : 3 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hnthree
    have hnreconstruct : n = 3 * (n / 3) := by
      simpa [Nat.mul_comm] using (Nat.div_mul_cancel hnthreeDvd).symm
    have hnnotSix : n % 9 ≠ 6 := by
      intro hnsix
      apply hnexception
      refine ⟨0, n / 9, ?_⟩
      simp
      have hnmodadd := Nat.mod_add_div n 9
      omega
    have hnmodmod : (n % 9) % 3 = n % 3 :=
      Nat.mod_mod_of_dvd n (by norm_num : 3 ∣ 9)
    have hnresidue : n % 9 = 3 := by
      have hnmodlt := Nat.mod_lt n (by norm_num : 0 < 9)
      omega
    refine ⟨n / 3, hnreconstruct, ?_⟩
    have hareconstruct := Nat.mod_add_div (n / 3) 3
    have hnmodadd := Nat.mod_add_div n 9
    omega
  · exact Or.inl hnthree

theorem oneOneThree_reduced_witnesses_of_construction_cases
    (hfirst : OneOneThreeFirstConstructionCases)
    (hsecond : OneOneThreeSecondConstructionCases) :
    OneOneThreeReducedDicksonWitnesses := by
  intro n hnpos hnmod hnexception
  rcases oneOneThree_reduced_residue_split hnmod hnexception with hnthree | ⟨a, rfl, ha3⟩
  · exact ⟨(Classical.choice (hfirst n hnpos hnthree)).witness⟩
  · have hapos : 0 < a := by omega
    exact ⟨(Classical.choice (hsecond a hapos ha3)).witness⟩

theorem oneOneThree_regular_of_nine_reduced
    (hreduced : ∀ n : ℕ, 0 < n → n % 9 ≠ 0 → ¬ IsOneOneThreeException n →
      Represents oneOneThreeTernaryForm (n : ℤ)) :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions := by
  have hall : ∀ n : ℕ, ¬ IsOneOneThreeException n →
      Represents oneOneThreeTernaryForm (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hnexception
        by_cases hnzero : n = 0
        · subst n
          refine ⟨0, ?_⟩
          simp [evalQ_oneOneThreeTernaryForm]
        by_cases hnmod : n % 9 = 0
        · have hndvd : 9 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hnmod
          let k := n / 9
          have hnequal : n = 9 * k := by
            simpa [k, Nat.mul_comm] using (Nat.div_mul_cancel hndvd).symm
          have hkpos : 0 < k := by
            rw [hnequal] at hnzero
            omega
          have hklt : k < n := by
            rw [hnequal]
            omega
          have hkexception : ¬ IsOneOneThreeException k := by
            intro hk
            apply hnexception
            rw [hnequal]
            exact oneOneThree_exception_mul_nine hk
          have hkrep := ih k hklt hkexception
          have hscaled := Submission.Helpers.represents_mul_sq hkrep 3
          convert hscaled using 1
          norm_num [hnequal, pow_two]
        · exact hreduced n (Nat.pos_of_ne_zero hnzero) hnmod hnexception
  intro n hnexception
  simpa [RegularTernaryKind.form, RegularTernaryKind.IsException] using
    hall n (by simpa [RegularTernaryKind.IsException] using hnexception)

theorem oneOneThree_regular_of_reduced_dickson
    (hclassification : DeterminantThreeClassification)
    (hwitnesses : OneOneThreeReducedDicksonWitnesses) :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions := by
  apply oneOneThree_regular_of_nine_reduced
  intro n hnpos hnmod hnexception
  exact oneOneThreeTernaryForm_represents_of_dicksonWitness hclassification hnpos
    (Classical.choice (hwitnesses n hnpos hnmod hnexception))

theorem oneOneThree_regular_of_construction_cases
    (hclassification : DeterminantThreeClassification)
    (hfirst : OneOneThreeFirstConstructionCases)
    (hsecond : OneOneThreeSecondConstructionCases) :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions :=
  oneOneThree_regular_of_reduced_dickson hclassification
    (oneOneThree_reduced_witnesses_of_construction_cases hfirst hsecond)

theorem oneOneThree_regular_of_root_cases
    (hclassification : DeterminantThreeClassification)
    (hfirst : OneOneThreeFirstRootCases)
    (hsecond : OneOneThreeSecondRootCases) :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions := by
  obtain ⟨hfirstConstruction, hsecondConstruction⟩ :=
    oneOneThree_construction_cases_of_root_cases hfirst hsecond
  exact oneOneThree_regular_of_construction_cases hclassification
    hfirstConstruction hsecondConstruction

theorem oneOneThree_regular_of_determinantThreeClassification
    (hclassification : DeterminantThreeClassification) :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions :=
  oneOneThree_regular_of_root_cases hclassification oneOneThree_first_root_cases
    oneOneThree_second_root_cases

theorem oneOneThree_regular_of_dickson
    (hclassification : DeterminantThreeClassification)
    (hwitnesses : OneOneThreeDicksonWitnesses) :
    RegularTernaryKind.oneOneThree.RepresentsNonexceptions := by
  intro n hnexception
  by_cases hn : n = 0
  · subst n
    refine ⟨0, ?_⟩
    simp [RegularTernaryKind.form, evalQ_oneOneThreeTernaryForm]
  · simpa [RegularTernaryKind.form] using
      (let witness := Classical.choice (hwitnesses n (Nat.pos_of_ne_zero hn)
        (by simpa [RegularTernaryKind.IsException] using hnexception))
      oneOneThreeTernaryForm_represents_of_dicksonWitness hclassification
        (Nat.pos_of_ne_zero hn) witness)

end Submission.Escalator
