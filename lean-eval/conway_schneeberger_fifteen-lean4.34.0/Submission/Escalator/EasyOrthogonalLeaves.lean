import Submission.Escalator.OneTwoFourLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers
open GeometryOfNumbers

def oneTwoFiveCrossTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 1; 0, 1, 5]

theorem evalQ_oneTwoFiveCrossTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneTwoFiveCrossTernaryForm x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2 := by
  simp [oneTwoFiveCrossTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem modEq_three_of_mod_eq_zero (a b : ℕ) (ha : a % 3 = 0) (hb : b % 3 = 0) :
    (a : ℤ) ≡ (b : ℤ) [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  have ha := Nat.mod_add_div a 3
  have hb := Nat.mod_add_div b 3
  omega

theorem signed_modEq_three_of_mod_ne_zero (a b : ℕ) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (a : ℤ) ≡ (b : ℤ) [ZMOD 3] ∨ (a : ℤ) ≡ -(b : ℤ) [ZMOD 3] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have haDiv := Nat.mod_add_div a 3
  have hbDiv := Nat.mod_add_div b 3
  have haLt := Nat.mod_lt a (by omega : 0 < 3)
  have hbLt := Nat.mod_lt b (by omega : 0 < 3)
  interval_cases hA : a % 3 <;> interval_cases hB : b % 3 <;> omega

theorem three_integers_have_signed_modEq_three_pair (a b c : ℕ) :
    (a : ℤ) ≡ (b : ℤ) [ZMOD 3] ∨ (a : ℤ) ≡ -(b : ℤ) [ZMOD 3] ∨
      (a : ℤ) ≡ (c : ℤ) [ZMOD 3] ∨ (a : ℤ) ≡ -(c : ℤ) [ZMOD 3] ∨
      (b : ℤ) ≡ (c : ℤ) [ZMOD 3] ∨ (b : ℤ) ≡ -(c : ℤ) [ZMOD 3] := by
  by_cases ha : a % 3 = 0
  · by_cases hb : b % 3 = 0
    · exact Or.inl (modEq_three_of_mod_eq_zero a b ha hb)
    · by_cases hc : c % 3 = 0
      · exact Or.inr (Or.inr (Or.inl (modEq_three_of_mod_eq_zero a c ha hc)))
      · rcases signed_modEq_three_of_mod_ne_zero b c hb hc with hbc | hbc
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbc))))
  · by_cases hb : b % 3 = 0
    · by_cases hc : c % 3 = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (modEq_three_of_mod_eq_zero b c hb hc)))))
      · rcases signed_modEq_three_of_mod_ne_zero a c ha hc with hac | hac
        · exact Or.inr (Or.inr (Or.inl hac))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hac)))
    · rcases signed_modEq_three_of_mod_ne_zero a b ha hb with hab | hab
      · exact Or.inl hab
      · exact Or.inr (Or.inl hab)

theorem oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
    {p q r : ℤ} {m : ℕ}
    (hsum : p ^ 2 + q ^ 2 + r ^ 2 = m) (hpq : p ≡ q [ZMOD 3]) :
    Represents oneTwoFiveCrossTernaryForm (m : ℤ) := by
  obtain ⟨t, ht⟩ := hpq.dvd
  have hq : q = p + 3 * t := by omega
  refine ⟨![r, p + 2 * t, -t], ?_⟩
  rw [evalQ_oneTwoFiveCrossTernaryForm]
  change r ^ 2 + 2 * (p + 2 * t) ^ 2 +
    2 * (p + 2 * t) * (-t) + 5 * (-t) ^ 2 = m
  rw [hq] at hsum
  ring_nf at hsum ⊢
  nlinarith

theorem oneTwoFiveCrossTernaryForm_represents_of_not_exception (m : ℕ)
    (hnot : ¬ is_three_square_exception m) :
    Represents oneTwoFiveCrossTernaryForm (m : ℤ) := by
  obtain ⟨a, b, c, habc⟩ := sum_three_squares_of_not_exception m hnot
  have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by
    exact_mod_cast habc
  rcases three_integers_have_signed_modEq_three_pair a b c with
    hab | hab | hac | hac | hbc | hbc
  · exact oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
      (p := a) (q := b) (r := c) habcZ hab
  · exact oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
      (p := a) (q := -b) (r := c) (by nlinarith [habcZ]) hab
  · exact oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
      (p := a) (q := c) (r := b) (by nlinarith [habcZ]) hac
  · exact oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
      (p := a) (q := -c) (r := b) (by nlinarith [habcZ]) hac
  · exact oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
      (p := b) (q := c) (r := a) (by nlinarith [habcZ]) hbc
  · exact oneTwoFiveCrossTernaryForm_represents_of_modEq_pair
      (p := b) (q := -c) (r := a) (by nlinarith [habcZ]) hbc

inductive EasyTernaryKind
  | oneOneOne
  | oneOneTwo
  | oneTwoTwo
  | oneTwoFour
  | oneTwoFiveCross
  deriving DecidableEq, Repr

def EasyTernaryKind.form : EasyTernaryKind → Matrix (Fin 3) (Fin 3) ℤ
  | .oneOneOne => ternaryEscalatorForm 0 | .oneOneTwo => oneOneTwoTernaryForm
  | .oneTwoTwo => oneTwoTwoTernaryForm | .oneTwoFour => oneTwoFourTernaryForm
  | .oneTwoFiveCross => oneTwoFiveCrossTernaryForm

def EasyTernaryKind.scale : EasyTernaryKind → ℕ
  | .oneOneOne | .oneTwoTwo | .oneTwoFiveCross => 1
  | .oneOneTwo | .oneTwoFour => 2

def EasyTernaryKind.badResidue : EasyTernaryKind → ℕ → Prop
  | .oneOneOne, m | .oneTwoTwo, m | .oneTwoFiveCross, m => m % 8 = 7
  | .oneOneTwo, m | .oneTwoFour, m => m % 16 = 14

instance instDecidableEasyTernaryKindBadResidue
    (kind : EasyTernaryKind) (m : ℕ) : Decidable (kind.badResidue m) := by
  cases kind <;> simp only [EasyTernaryKind.badResidue] <;> infer_instance

theorem EasyTernaryKind.represents_of_not_exception (kind : EasyTernaryKind) (m : ℕ)
    (hnot : ¬ is_three_square_exception (kind.scale * m)) :
    Represents kind.form (m : ℤ) := by
  cases kind with
  | oneOneOne =>
      obtain ⟨x, y, z, hxyz⟩ := sum_three_squares_of_not_exception m
        (by simpa [EasyTernaryKind.scale] using hnot)
      refine ⟨![x, y, z], ?_⟩
      have hxyzZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = m := by
        exact_mod_cast hxyz
      simp [EasyTernaryKind.form, ternaryEscalatorForm, evalQ, Fin.sum_univ_three]
      nlinarith [hxyzZ]
  | oneOneTwo =>
      exact oneOneTwoTernaryForm_represents_of_not_exception m
        (by simpa [EasyTernaryKind.scale] using hnot)
  | oneTwoTwo =>
      exact oneTwoTwoTernaryForm_represents_of_not_exception m
        (by simpa [EasyTernaryKind.scale] using hnot)
  | oneTwoFour =>
      exact oneTwoFourTernaryForm_represents_of_not_exception m
        (by simpa [EasyTernaryKind.scale] using hnot)
  | oneTwoFiveCross =>
      exact oneTwoFiveCrossTernaryForm_represents_of_not_exception m
        (by simpa [EasyTernaryKind.scale] using hnot)

theorem EasyTernaryKind.badResidue_of_squarefree_exception (kind : EasyTernaryKind) {m : ℕ}
    (hsquarefree : Squarefree m) (hexception : is_three_square_exception (kind.scale * m)) :
    kind.badResidue m := by
  cases kind with
  | oneOneOne | oneTwoTwo | oneTwoFiveCross =>
      exact squarefree_three_square_exception_mod_eight hsquarefree
        (by simpa [EasyTernaryKind.scale] using hexception)
  | oneOneTwo | oneTwoFour =>
      exact squarefree_two_mul_three_square_exception_mod_sixteen hsquarefree
        (by simpa [EasyTernaryKind.scale] using hexception)

def EasyTernaryKind.extendedForm (kind : EasyTernaryKind) (complement : ℕ) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  !![kind.form 0 0, kind.form 0 1, kind.form 0 2, 0;
     kind.form 1 0, kind.form 1 1, kind.form 1 2, 0;
     kind.form 2 0, kind.form 2 1, kind.form 2 2, 0;
     0, 0, 0, complement]

theorem evalQ_easyExtendedForm (kind : EasyTernaryKind) (complement : ℕ)
    (x : Fin 4 → ℤ) :
    evalQ (kind.extendedForm complement) x =
      evalQ kind.form ![x 0, x 1, x 2] + complement * x 3 ^ 2 := by
  simp [EasyTernaryKind.extendedForm, evalQ, Fin.sum_univ_four,
    Fin.sum_univ_three, pow_two]
  ring

def easyBasisCoordinate (code : ℕ) (index : Fin 12) : ℤ :=
  (code / 5 ^ index.val % 5 : ℤ) - 2

def easyCombinedBasis (basisCode orthogonalCode : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if h : j.val < 3 then
    easyBasisCoordinate basisCode ⟨j.val * 4 + i.val, by omega⟩
  else
    (orthogonalCode / 33 ^ i.val % 33 : ℤ) - 16

def easyRepresentationVector (code : ℕ) : Fin 4 → ℤ :=
  fun i => (code / 129 ^ i.val % 129 : ℤ) - 64

structure EasyOrthogonalCertificate where
  node : TernaryEscalatorCertificate
  kind : EasyTernaryKind
  basisCode : ℕ
  orthogonalCode : ℕ
  complement : ℕ
  subtractor : ℕ
  smallCodes : List ℕ
  deriving Repr

def EasyOrthogonalCertificate.bound (certificate : EasyOrthogonalCertificate) : ℕ :=
  certificate.complement * certificate.subtractor ^ 2

def EasyOrthogonalCertificate.smallValues (certificate : EasyOrthogonalCertificate) : List ℕ :=
  (List.range (certificate.bound + 1)).filter
    (fun m => 0 < m ∧ certificate.kind.badResidue m)

def EasyOrthogonalCertificate.AvoidsExceptions
    (certificate : EasyOrthogonalCertificate) : Prop :=
  match certificate.kind with
  | .oneOneOne | .oneTwoTwo | .oneTwoFiveCross =>
      let residue := (7 + 8 - certificate.bound % 8) % 8
      residue ≠ 0 ∧ residue ≠ 4 ∧ residue ≠ 7
  | .oneOneTwo | .oneTwoFour =>
      let residue := (28 + 32 - (2 * certificate.bound) % 32) % 32
      residue ≠ 0 ∧ residue ≠ 7 ∧ residue ≠ 15 ∧ residue ≠ 16 ∧
        residue ≠ 23 ∧ residue ≠ 28 ∧ residue ≠ 31

instance instDecidableEasyOrthogonalCertificateAvoidsExceptions
    (certificate : EasyOrthogonalCertificate) :
    Decidable certificate.AvoidsExceptions := by
  cases h : certificate.kind <;>
    simp only [EasyOrthogonalCertificate.AvoidsExceptions, h] <;> infer_instance

def EasyOrthogonalCertificate.IsValid (certificate : EasyOrthogonalCertificate) : Prop :=
  certificate.node ∈ nonexceptionalTernaryCertificates ∧
    gram certificate.node.quaternaryForm
      (easyCombinedBasis certificate.basisCode certificate.orthogonalCode) =
        certificate.kind.extendedForm certificate.complement ∧
    List.Forall₂
      (fun (m : ℕ) code =>
        evalQ certificate.node.quaternaryForm (easyRepresentationVector code) = (m : ℤ))
      certificate.smallValues certificate.smallCodes ∧
    certificate.AvoidsExceptions

instance instDecidableEasyOrthogonalCertificateIsValid
    (certificate : EasyOrthogonalCertificate) : Decidable certificate.IsValid := by
  unfold EasyOrthogonalCertificate.IsValid
  infer_instance

theorem exists_right_of_forall₂ {α β : Type*} {relation : α → β → Prop}
    {left : List α} {right : List β} (h : List.Forall₂ relation left right) {value : α}
    (hmem : value ∈ left) : ∃ output, relation value output := by
  induction h with
  | nil => simp at hmem
  | cons hhead htail ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨_, hhead⟩
      · exact ih hmem

theorem EasyOrthogonalCertificate.represents_parent
    (certificate : EasyOrthogonalCertificate) (hvalid : certificate.IsValid) {m : ℕ}
    (hrep : Represents certificate.kind.form (m : ℤ)) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have heta : ![x 0, x 1, x 2] = x := by
    funext i
    fin_cases i <;> rfl
  have hextended : Represents (certificate.kind.extendedForm certificate.complement) (m : ℤ) := by
    refine ⟨![x 0, x 1, x 2, 0], ?_⟩
    rw [evalQ_easyExtendedForm]
    simp
    rw [heta, hx]
  rw [← hvalid.2.1] at hextended
  exact represents_of_gram hextended

theorem EasyOrthogonalCertificate.represents_of_subtract
    (certificate : EasyOrthogonalCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hlt : certificate.bound < m)
    (hrep : Represents certificate.kind.form (m - certificate.bound : ℕ)) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have heta : ![x 0, x 1, x 2] = x := by
    funext i
    fin_cases i <;> rfl
  have hextended :
      Represents (certificate.kind.extendedForm certificate.complement) (m : ℤ) := by
    refine ⟨![x 0, x 1, x 2, certificate.subtractor], ?_⟩
    rw [evalQ_easyExtendedForm]
    simp
    rw [heta, hx]
    exact_mod_cast Nat.sub_add_cancel hlt.le
  rw [← hvalid.2.1] at hextended
  exact represents_of_gram hextended

theorem EasyOrthogonalCertificate.represents_small
    (certificate : EasyOrthogonalCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hmpos : 0 < m) (hmle : m ≤ certificate.bound)
    (hbad : certificate.kind.badResidue m) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  have hmem : m ∈ certificate.smallValues := by
    unfold EasyOrthogonalCertificate.smallValues
    simp only [List.mem_filter, List.mem_range]
    constructor
    · omega
    · exact decide_eq_true ⟨hmpos, hbad⟩
  obtain ⟨code, hcode⟩ := exists_right_of_forall₂ hvalid.2.2.1 hmem
  exact ⟨easyRepresentationVector code, hcode⟩

theorem EasyOrthogonalCertificate.not_exception_subtract
    (certificate : EasyOrthogonalCertificate) (havoid : certificate.AvoidsExceptions)
    (m : ℕ) (hbad : certificate.kind.badResidue m) (hlt : certificate.bound < m) :
    ¬ is_three_square_exception (certificate.kind.scale * (m - certificate.bound)) := by
  cases hkind : certificate.kind with
  | oneOneOne | oneTwoTwo | oneTwoFiveCross =>
      apply not_three_square_exception_of_mod_eight <;>
        simp only [EasyTernaryKind.scale, one_mul]
      all_goals
        simp only [EasyOrthogonalCertificate.AvoidsExceptions, hkind] at havoid
        simp only [EasyTernaryKind.badResidue, hkind] at hbad
        omega
  | oneOneTwo | oneTwoFour =>
      apply not_three_square_exception_of_mod_thirtytwo <;>
        simp only [EasyTernaryKind.scale]
      all_goals
        simp only [EasyOrthogonalCertificate.AvoidsExceptions, hkind] at havoid
        simp only [EasyTernaryKind.badResidue, hkind] at hbad
        omega

theorem EasyOrthogonalCertificate.universal
    (certificate : EasyOrthogonalCertificate) (hvalid : certificate.IsValid) :
    IsUniversal certificate.node.quaternaryForm := by
  by_contra hU
  have hsquarefree := truant_squarefree hU
  have hnotParent :
      ¬ Represents certificate.kind.form (truant certificate.node.quaternaryForm hU : ℤ) := by
    intro hrep
    exact truant_not_represents hU (certificate.represents_parent hvalid hrep)
  have hexception :
      is_three_square_exception
        (certificate.kind.scale * truant certificate.node.quaternaryForm hU) := by
    by_contra hnot
    exact hnotParent (certificate.kind.represents_of_not_exception _ hnot)
  have hbad : certificate.kind.badResidue (truant certificate.node.quaternaryForm hU) :=
    certificate.kind.badResidue_of_squarefree_exception hsquarefree hexception
  by_cases hle : truant certificate.node.quaternaryForm hU ≤ certificate.bound
  · exact truant_not_represents hU
      (certificate.represents_small hvalid _ (truant_pos hU) hle hbad)
  · have hlt : certificate.bound < truant certificate.node.quaternaryForm hU :=
      Nat.lt_of_not_ge hle
    have hnotRemainder := certificate.not_exception_subtract hvalid.2.2.2 _ hbad hlt
    apply truant_not_represents hU
    exact certificate.represents_of_subtract hvalid _ hlt
      (certificate.kind.represents_of_not_exception _ hnotRemainder)

def easyOrthogonalCertificatesBlock00 : List EasyOrthogonalCertificate :=
[
  ⟨⟨1, 1, 1, 1, 0, 0, 0⟩, .oneOneOne, 112301561, 628897, 1, 1, []⟩,
  ⟨⟨16, 2, 3, 3, 2, 0, 0⟩, .oneTwoFour, 161129686, 629986, 8, 1, []⟩,
  ⟨⟨30, 2, 4, 4, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 60, 1, [140591230, 140591234, 136297596]⟩,
  ⟨⟨2, 1, 1, 2, 0, 0, 0⟩, .oneOneTwo, 73239061, 591871, 1, 1, []⟩,
  ⟨⟨17, 1, 2, 9, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 34, 1, [140591231, 140574332]⟩,
  ⟨⟨74, 2, 4, 10, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 148, 1, [140607871, 140574591, 140574331, 140574202, 140574206, 140607226, 140573946, 140607099, 140640379]⟩,
  ⟨⟨3, 1, 1, 3, 0, 0, 0⟩, .oneOneOne, 112301561, 628897, 3, 2, [136314493]⟩
]

theorem easyOrthogonalCertificatesBlock00_valid :
    easyOrthogonalCertificatesBlock00.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock01 : List EasyOrthogonalCertificate :=
[
  ⟨⟨31, 2, 4, 5, 0, 2, 2⟩, .oneTwoFiveCross, 168942186, 638533, 279, 2, [140624641, 140624383, 138494336, 140591103, 140624125, 138494078, 140624129, 140590845, 138494082, 140623867, 138493820, 140623871, 142787202, 140590587, 144883963, 142786940, 140623609, 144916989, 140623613, 147080320, 138493566, 140590329, 149210365, 142786682, 142786684, 140623351, 138493304, 140623355, 147080064, 144916735, 144883447, 140590071, 144949753, 142786424, 142786426, 144916473, 140623093, 138493046, 140623097, 144916477, 149209853, 144883189, 136363001, 144949495, 144982779, 142786166, 142786168, 144916215, 142786170, 140622835, 138492788, 140622839, 138559354, 138492792, 144882931, 142786174, 144949237, 149275897, 147079286, 142785908, 142785910, 144915957, 149209333, 151372666, 140622577, 144915961, 140622581, 140689149, 138492534, 144882673, 144982263, 144948979, 149242359, 147079028, 147079030, 142785650, 142785652, 144915699, 142785654, 149209079, 140655607, 140622319, 138492272, 140622323, 155665784, 149275381, 144982005, 149275385, 144948721, 142851958, 147078770, 147078772, 151372148, 142785392, 149208817, 144915441, 149208821, 138558580, 151372154, 144915445, 140622061, 138492014, 149275123, 147145078, 144981747, 147145080, 149241843, 144948463, 144981751, 147078512, 147078514, 151371892, 147078516, 149208559, 142785136, 144915183, 142785138, 153501939, 140655091, 144915187, 151371898, 149274865, 147144820, 149274869, 144981489, 145014773, 149241585, 142851442, 144948205, 149274873, 147078254, 147078256, 142851446, 147078258, 149208301, 142784876, 149208305, 144914925, 142784880]⟩,
  ⟨⟨49, 2, 5, 6, 0, 2, 2⟩, .oneTwoFiveCross, 129879686, 268603, 441, 1, [140608001, 140624514, 140591232, 140607614, 140607616, 140607485, 140607487, 140623998, 140640640, 140657280, 142787198, 142753916, 142753918, 140623740, 140607098, 140607100, 140640251, 140640253, 140606969, 140606971, 140640122, 140623482, 144916860, 140640126, 142786682, 142786684, 144933373, 142753400, 142753402, 144900091, 140656506, 140623224, 140673148, 140606582, 142786424, 140639735, 140639737, 142786428, 142753142, 140606453, 144932984, 140639606, 144916344, 140622966, 140639610, 149226362, 142786166, 142786168, 136346228, 142786170, 140589684, 142752884, 144949368, 144966010, 140655990]⟩,
  ⟨⟨76, 2, 4, 10, 0, 2, 0⟩, .oneTwoFour, 112301561, 664801, 38, 2, [140607871, 140591103, 142754431, 140557821, 140590716, 140607226, 140573944, 140590456, 140573817]⟩,
  ⟨⟨3, 1, 2, 2, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 6, 2, [140574591]⟩,
  ⟨⟨32, 2, 4, 4, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 4, 1, []⟩,
  ⟨⟨50, 2, 4, 7, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 100, 1, [140591231, 140591104, 140624257, 142737534, 140590717, 140590586]⟩,
  ⟨⟨4, 1, 1, 4, 0, 0, 0⟩, .oneTwoFour, 73223436, 591904, 2, 1, []⟩
]

theorem easyOrthogonalCertificatesBlock01_valid :
    easyOrthogonalCertificatesBlock01.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock02 : List EasyOrthogonalCertificate :=
[
  ⟨⟨18, 1, 2, 9, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 9, 1, []⟩,
  ⟨⟨78, 2, 4, 10, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 156, 1, [140591359, 140591101, 136314237, 140590843, 140590847, 140574073, 140590585, 140590589, 136313721]⟩,
  ⟨⟨4, 1, 2, 2, 0, 0, 0⟩, .oneTwoTwo, 73226561, 592993, 1, 1, []⟩,
  ⟨⟨4, 2, 2, 2, 2, 2, 0⟩, .oneTwoFour, 129942186, 557023, 2, 1, []⟩,
  ⟨⟨18, 2, 2, 5, 2, 0, 0⟩, .oneTwoFiveCross, 161117186, 592927, 2, 1, []⟩,
  ⟨⟨80, 2, 4, 10, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 10, 1, []⟩,
  ⟨⟨5, 1, 1, 5, 0, 0, 0⟩, .oneOneOne, 112301561, 628897, 5, 1, []⟩
]

theorem easyOrthogonalCertificatesBlock02_valid :
    easyOrthogonalCertificatesBlock02.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock03 : List EasyOrthogonalCertificate :=
[
  ⟨⟨52, 2, 5, 6, 2, 0, 2⟩, .oneTwoFiveCross, 129879686, 271672, 468, 1, [136314752, 136314494, 136314496, 136347778, 136314236, 136314238, 140640898, 136314240, 136347260, 136313978, 136313980, 136347264, 136313982, 132053882, 136347002, 136347004, 136313720, 136313722, 140640384, 136313724, 132053626, 140640386, 136346744, 136346746, 140640124, 136313462, 136313464, 132053366, 136313466, 140640128, 132053370, 132020084, 136346486, 136346488, 140639866, 136346490, 136313204, 136313206, 132053110, 136313208, 132053112, 144933244, 132019826, 132019828, 136346228, 136346230, 140639608, 136346232, 140639610, 136312946, 136312948, 140639612, 136312950, 144932986, 136346236, 132019568, 132019570, 136379252]⟩,
  ⟨⟨80, 2, 4, 11, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 40, 1, [140591360, 140591102]⟩,
  ⟨⟨5, 1, 2, 3, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 10, 1, []⟩,
  ⟨⟨18, 2, 3, 4, 2, 0, 2⟩, .oneTwoFiveCross, 81051561, 554878, 18, 1, [138477823, 138477694]⟩,
  ⟨⟨34, 2, 4, 5, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 68, 1, [140608003, 140607614, 140607485, 142720893]⟩,
  ⟨⟨6, 1, 1, 6, 0, 0, 0⟩, .oneOneOne, 112301561, 628897, 6, 1, []⟩,
  ⟨⟨19, 1, 2, 10, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 38, 2, [140591230, 140574331, 140590714, 140557434, 140573815, 140573819, 140590198, 140556918, 142736889]⟩
]

theorem easyOrthogonalCertificatesBlock03_valid :
    easyOrthogonalCertificatesBlock03.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock04 : List EasyOrthogonalCertificate :=
[
  ⟨⟨82, 2, 4, 11, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 164, 1, [140591360, 140624384, 140590975, 140590846, 140623997, 140657408, 140623870, 140590457, 142703994, 140590328]⟩,
  ⟨⟨6, 1, 2, 3, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 3, 1, []⟩,
  ⟨⟨19, 2, 3, 4, 2, 2, 0⟩, .oneTwoFiveCross, 159176561, 742087, 171, 2, [138444801, 138444543, 142754432, 142737661, 138444285, 142754174, 142754176, 142737403, 142770685, 142704121, 142753916, 142753918, 147014012, 142737145, 142770427, 142703863, 146997243, 142753658, 147013754, 147013756, 142753662, 142736887, 147030267, 142703605, 142770173, 142703609, 147013496, 147013498, 142670323, 147013500, 142686836, 142736629, 146996727, 142703347, 151290103, 142703351, 147013238, 147013240, 142753144, 147013242, 151273334, 142686578, 147029751, 146996469, 151289845, 142703089, 151289849, 146963187, 147012980, 147012982, 142752884, 151273076, 151273078, 142752888, 142686320, 147029493, 146996211, 142736113, 151289591, 151256305, 146962929, 151256309, 147012722, 147012724, 151272818, 151272820, 142752628, 151272822, 147012728, 142686062, 151289329, 146995953, 151289333, 151256047, 155582709, 146962671, 155549427, 142702577, 147012464, 151272560, 151272562, 147012468, 151272564, 142752370, 147012470]⟩,
  ⟨⟨6, 2, 2, 2, 2, 0, 0⟩, .oneTwoTwo, 112301561, 663745, 6, 1, []⟩,
  ⟨⟨20, 1, 2, 10, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 10, 1, []⟩,
  ⟨⟨54, 2, 4, 7, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 108, 1, [136298111, 136297855, 136297595, 140574465, 136280825, 136297339]⟩,
  ⟨⟨7, 1, 1, 7, 0, 0, 0⟩, .oneOneOne, 112301561, 628897, 7, 2, [136314751, 136281211, 136314235]⟩
]

theorem easyOrthogonalCertificatesBlock04_valid :
    easyOrthogonalCertificatesBlock04.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock05 : List EasyOrthogonalCertificate :=
[
  ⟨⟨20, 2, 2, 5, 0, 0, 0⟩, .oneTwoTwo, 112301561, 628897, 5, 1, []⟩,
  ⟨⟨36, 2, 4, 5, 0, 2, 0⟩, .oneTwoFiveCross, 168942186, 594049, 4, 1, []⟩,
  ⟨⟨54, 2, 5, 6, 0, 0, 2⟩, .oneTwoFiveCross, 129879686, 557023, 6, 1, []⟩,
  ⟨⟨7, 1, 2, 4, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 14, 2, [140591102, 140590844, 142737665]⟩,
  ⟨⟨20, 2, 2, 6, 2, 2, 0⟩, .oneTwoTwo, 112301561, 663712, 20, 1, [140591360, 140574590]⟩,
  ⟨⟨36, 2, 4, 6, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 18, 1, [140591232]⟩,
  ⟨⟨54, 2, 5, 7, 4, 2, 2⟩, .oneTwoFiveCross, 129879686, 486271, 54, 1, [140608000, 140607873, 140607744, 140607613, 140641026, 140607484]⟩
]

theorem easyOrthogonalCertificatesBlock05_valid :
    easyOrthogonalCertificatesBlock05.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock06 : List EasyOrthogonalCertificate :=
[
  ⟨⟨86, 2, 4, 11, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 172, 1, [136314623, 136314365, 140590973, 136314107, 142737794, 140590717, 136313849, 136264055, 140590457, 142737278]⟩,
  ⟨⟨20, 2, 4, 4, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 10, 1, []⟩,
  ⟨⟨36, 2, 5, 5, 4, 2, 2⟩, .oneTwoFiveCross, 168942186, 560257, 36, 1, [140591489, 140591231, 140591233, 140624255]⟩,
  ⟨⟨8, 1, 2, 4, 0, 0, 0⟩, .oneTwoFour, 73226561, 592993, 1, 1, []⟩,
  ⟨⟨37, 2, 5, 5, 4, 2, 0⟩, .oneTwoFiveCross, 168942186, 459079, 333, 1, [138444670, 140591362, 138444412, 140590973, 140590975, 140590844, 142720892, 142720894, 142704250, 140557562, 142737274, 142720634, 142720636, 142703992, 140590457, 140590459, 144850553, 142737016, 142720376, 142720378, 142703734, 142720380, 140557046, 140557048, 142720382, 138410356, 142736758, 142720118, 144850166, 142703476, 146996858, 144883319, 144883321, 144850037, 144850039, 149143417, 144850041, 147013238, 146996596, 149143286, 142703218]⟩,
  ⟨⟨88, 2, 4, 11, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 11, 1, []⟩,
  ⟨⟨22, 1, 2, 11, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 11, 1, []⟩
]

theorem easyOrthogonalCertificatesBlock06_valid :
    easyOrthogonalCertificatesBlock06.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock07 : List EasyOrthogonalCertificate :=
[
  ⟨⟨38, 2, 4, 5, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 76, 1, [136314494, 136297724, 136314238, 136297466]⟩,
  ⟨⟨55, 2, 5, 7, 4, 0, 2⟩, .oneTwoFiveCross, 129879686, 273817, 495, 2, [136314751, 136314493, 136347777, 136314497, 136314235, 134167676, 136314239, 134200700, 136347261, 136313977, 140640639, 136313981, 134200442, 134200444, 136347003, 134167160, 136313719, 142787200, 136313723, 134200184, 134200186, 134233468, 136346745, 136380025, 140640123, 136313461, 136346749, 136313465, 134199926, 134199928, 136413309, 134199930, 136346487, 134166644, 140639865, 132086389, 136313203, 132053109, 134232950, 134199668, 134199670, 134232954, 134199672, 136379509, 136346229, 136379513, 140639607, 140672887, 136346233, 136312945, 134232692, 134232694, 134199410, 134199412, 134265976, 134199414, 136379251, 142786168, 136345971, 132085873, 140639349, 132085877, 136345975, 132052593, 134232434, 134232436, 134265716, 134199152, 134199154, 134265720, 134199156, 136378993, 142785910, 136378997, 136345713, 140672371, 140639091, 140672375, 136345717, 132052335, 134232176, 134232178, 134265460, 134232180, 134198894, 134198896, 134232182, 134198898, 136378735, 142785652, 136378739, 132085357, 136345455, 132085361, 140638833, 132118645, 136345459, 132052077, 134231918, 134231920, 136312171, 134231922, 136312175, 134198636, 134198638, 144965495, 134198640, 136378477, 136411761, 136378481, 132085099, 140671855, 136345197, 140671859, 140638575, 136378485, 136345201, 134264942, 134231660, 134231662, 134264946, 134231664, 134298226, 134264948, 134198378, 134198380, 142818416, 134198382, 136378219, 132118125, 136378223, 132084841, 140671597, 132084845, 136344939, 134165096, 140638317, 127824747, 134264684, 134264686, 134231402, 134231404, 134297968, 134231406, 134264690, 144931695, 134231408, 134198120, 134198122, 142818160, 136411245, 136377961, 132151147, 136377965, 132084583, 140671339, 132084587, 140671343, 136344681, 136377969, 140638059, 134264426, 134264428, 134297708, 134231144, 134231146, 134297712, 134231148, 144964721, 134297714, 134231150, 134264434, 134197862, 134197864, 136410987, 132117609, 136377703, 132150893, 136377707, 132084325, 140671081, 132084329, 140671085, 127824231, 136344423, 127890795, 134264168, 134264170, 134297452, 134264172, 134230886, 134230888, 134264174, 134230890, 134330734, 144931179, 134230892, 134297458, 142817642, 134197604, 136410729, 132117351, 132150635, 136377445, 136410733, 136377449, 132084067, 140670823, 132084071, 140670827, 140704111, 136377453, 136344165, 134263910, 134263912, 140670831, 134263914, 132050787, 134230628, 134230630, 144964205, 134230632, 140770675, 134263918, 134230634, 142850666, 142817384, 132150373, 136410471, 132117093, 136443755, 132183657, 136377187, 132117097, 136377191, 132083809, 140670565, 132083813, 140670569, 127890283, 136377195, 134296934, 134263652, 134263654, 134296938, 134263656, 134330218]⟩,
  ⟨⟨88, 2, 4, 12, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 44, 1, [140591359, 140591101]⟩,
  ⟨⟨8, 2, 2, 2, 0, 0, 0⟩, .oneTwoTwo, 112301561, 628897, 2, 1, []⟩,
  ⟨⟨22, 2, 2, 6, 2, 0, 0⟩, .oneTwoTwo, 112301561, 663745, 22, 1, [140591489, 140591231]⟩,
  ⟨⟨56, 2, 4, 7, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 7, 1, []⟩,
  ⟨⟨22, 2, 3, 4, 2, 0, 0⟩, .oneTwoFour, 73239061, 624541, 44, 1, [140591231, 138427771]⟩
]

theorem easyOrthogonalCertificatesBlock07_valid :
    easyOrthogonalCertificatesBlock07.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock08 : List EasyOrthogonalCertificate :=
[
  ⟨⟨56, 2, 4, 8, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 28, 1, [140591361]⟩,
  ⟨⟨90, 2, 4, 12, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 180, 1, [140591359, 140591103, 140624256, 140624127, 140590716, 140624000, 140590720, 140590456, 140590460, 140590327, 140590331]⟩,
  ⟨⟨9, 1, 2, 5, 2, 0, 0⟩, .oneTwoFiveCross, 161117186, 592927, 1, 1, []⟩,
  ⟨⟨22, 2, 3, 5, 0, 2, 2⟩, .oneTwoFiveCross, 168942186, 638533, 198, 1, [138477823, 138477694, 140624386, 138477567, 140624126, 138477438, 142804229, 138477307, 136364032, 140623868, 138477178, 142803709, 142770427, 138510333, 142803580, 144950270, 140623610, 140623612, 142803453, 142836735, 142770171, 138543355, 142803324, 144950014]⟩,
  ⟨⟨23, 1, 2, 12, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 46, 2, [140591360, 140591104, 140590846, 140590586, 140524280, 140590328, 142737145, 140540407, 140590072, 140540147, 140523506]⟩,
  ⟨⟨40, 2, 4, 5, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 5, 1, []⟩,
  ⟨⟨92, 2, 4, 13, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 46, 2, [140591360, 140574721, 140574332, 140574203, 140557562, 142704250, 140540923, 140590457, 140573818, 140590328, 140573689]⟩
]

theorem easyOrthogonalCertificatesBlock08_valid :
    easyOrthogonalCertificatesBlock08.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock09 : List EasyOrthogonalCertificate :=
[
  ⟨⟨9, 2, 2, 3, 0, 0, 2⟩, .oneTwoFiveCross, 81051561, 554878, 9, 1, [138477824]⟩,
  ⟨⟨58, 2, 4, 8, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 116, 1, [140591230, 140624385, 142721149, 142737532, 140623998, 140590585, 142720633]⟩,
  ⟨⟨10, 1, 2, 5, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 5, 1, []⟩,
  ⟨⟨24, 1, 2, 12, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 12, 1, []⟩,
  ⟨⟨40, 2, 4, 6, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 20, 1, [140591230]⟩,
  ⟨⟨10, 2, 2, 3, 2, 0, 0⟩, .oneTwoTwo, 112301561, 663745, 10, 1, [140574847]⟩,
  ⟨⟨24, 2, 2, 6, 0, 0, 0⟩, .oneTwoTwo, 112301561, 628897, 6, 1, []⟩
]

theorem easyOrthogonalCertificatesBlock09_valid :
    easyOrthogonalCertificatesBlock09.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock10 : List EasyOrthogonalCertificate :=
[
  ⟨⟨58, 2, 5, 7, 0, 2, 2⟩, .oneTwoFiveCross, 129879686, 268603, 522, 1, [140608000, 140607873, 140607744, 140607613, 140640897, 140607484, 136347519, 140640637, 140607357, 140640641, 140640510, 140607228, 140657152, 140640381, 140607097, 140607232, 140640250, 140656892, 140606968, 144916988, 140640121, 140590328, 140640125, 140606841, 144933503, 140639994, 144933370, 144916730, 140606712, 144900088, 140639865, 144933243, 144966523, 140606581, 144899959, 140639734, 144933114, 144916472, 144916474, 140606452, 144899832, 140639605, 140672889, 140639609, 140589814, 149226494, 140606325, 144932854, 140639478, 144916214, 144916216, 149176568, 144899572, 144966007, 144932727, 140639349, 140672633, 140589554, 144932731, 144899443, 144965880, 144932598, 140639218, 144915956, 144915958]⟩,
  ⟨⟨94, 2, 4, 12, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 188, 1, [136314622, 136314364, 140590972, 136314106, 140574204, 136297338, 136313848, 140573946, 140590456, 140590460, 136313590]⟩,
  ⟨⟨10, 2, 2, 4, 2, 0, 2⟩, .oneTwoFour, 73239061, 624607, 20, 1, [138477694]⟩,
  ⟨⟨11, 1, 2, 6, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 22, 2, [140574589, 140574333, 140574073, 140574077, 140573817]⟩,
  ⟨⟨24, 2, 3, 4, 0, 0, 0⟩, .oneTwoFour, 73239061, 591871, 3, 1, []⟩,
  ⟨⟨60, 2, 4, 9, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 30, 2, [140591231, 140574461, 140557820, 142737532, 140574074, 140590586, 140573947]⟩,
  ⟨⟨96, 2, 4, 12, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 12, 1, []⟩
]

theorem easyOrthogonalCertificatesBlock10_valid :
    easyOrthogonalCertificatesBlock10.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock11 : List EasyOrthogonalCertificate :=
[
  ⟨⟨42, 2, 4, 6, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 84, 1, [140607873, 140607613, 140607484, 140574204, 140574073]⟩,
  ⟨⟨12, 1, 2, 6, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 6, 2, [136314495]⟩,
  ⟨⟨24, 2, 4, 4, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 12, 1, []⟩,
  ⟨⟨61, 2, 5, 7, 2, 0, 2⟩, .oneTwoFiveCross, 129879686, 271672, 549, 1, [136314751, 136314493, 136331006, 136331008, 136314235, 140624257, 140624126, 140624128, 136330619, 136313977, 136347263, 136330490, 136330492, 134200442, 136347001, 140623739, 136313719, 140640383, 136313723, 140623610, 140623612, 134200186, 136346743, 136330103, 136330105, 136313461, 136330107, 136363256, 136329974, 136329976, 134199928, 136329978, 136346485, 140639863, 140623223, 140623225, 136313203, 140623227, 136313207, 140656376, 140623094, 140623096, 142786424, 140623098, 136346227, 140639605, 136329587, 136329589, 140656251, 136312945, 136362740, 136362742, 134232692, 136329458, 136329460, 142786166, 136329462, 136362611, 136345969, 140639347, 136345973, 140622707, 140622709, 136362617, 136312687, 136379259, 140655860, 140655862]⟩,
  ⟨⟨98, 2, 4, 13, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 196, 1, [140608001, 140574590, 140607616, 140607487, 140607489, 140574076, 140573945, 140607098, 140640513, 140606969, 140607104, 142720377]⟩,
  ⟨⟨25, 1, 2, 13, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 50, 1, [140591359, 140590973, 140574204]⟩,
  ⟨⟨62, 2, 4, 8, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 124, 1, [136314624, 136314366, 136297594, 136314108, 136280824, 136280828, 136313850]⟩
]

theorem easyOrthogonalCertificatesBlock11_valid :
    easyOrthogonalCertificatesBlock11.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock12 : List EasyOrthogonalCertificate :=
[
  ⟨⟨12, 2, 2, 3, 0, 0, 0⟩, .oneTwoTwo, 112301561, 628897, 3, 2, [136297981]⟩,
  ⟨⟨25, 2, 3, 5, 2, 2, 0⟩, .oneTwoFiveCross, 168942186, 530920, 225, 1, [140591360, 138444543, 140624384, 140590973, 138444285, 140590844, 142720892, 138427514, 142737405, 138444027, 140557433, 142720634, 142720636, 140557304, 140590457, 140590459, 142703865, 144850555, 142720376, 142720378, 147013754, 138426998, 142736889, 144883579, 142703607, 140556917, 140556919, 142720118]⟩,
  ⟨⟨100, 2, 4, 13, 0, 2, 0⟩, .oneTwoFour, 112301561, 664801, 50, 1, [140608001, 140591102, 140607616]⟩,
  ⟨⟨12, 2, 2, 4, 0, 0, 2⟩, .oneTwoFour, 73239061, 590815, 6, 2, [138477694]⟩,
  ⟨⟨26, 1, 2, 13, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 13, 1, []⟩,
  ⟨⟨44, 2, 4, 6, 0, 2, 0⟩, .oneTwoFour, 112301561, 664801, 22, 2, [140591230, 140607613, 140607484, 140574202, 140574206]⟩,
  ⟨⟨63, 2, 5, 7, 0, 0, 2⟩, .oneTwoFiveCross, 129879686, 557023, 7, 2, [136314751, 136314493, 136314755]⟩
]

theorem easyOrthogonalCertificatesBlock12_valid :
    easyOrthogonalCertificatesBlock12.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock13 : List EasyOrthogonalCertificate :=
[
  ⟨⟨100, 2, 4, 14, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 50, 1, [140591359, 140591103, 140574331]⟩,
  ⟨⟨13, 2, 2, 5, 2, 0, 2⟩, .oneTwoFiveCross, 81051561, 548443, 117, 1, [138477824, 138477695, 136314364, 134184317, 136347388, 138494080, 138510590, 138477308, 136380412, 136347130, 138477179, 138477181, 136313848, 134183803]⟩,
  ⟨⟨26, 2, 2, 7, 2, 0, 0⟩, .oneTwoTwo, 112301561, 663745, 26, 1, [140591488, 140591230, 140574591]⟩,
  ⟨⟨26, 2, 4, 4, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 52, 1, [140591232, 140590972, 140590843]⟩,
  ⟨⟨45, 2, 5, 5, 0, 2, 0⟩, .oneTwoFiveCross, 168942186, 594049, 5, 1, []⟩,
  ⟨⟨64, 2, 4, 8, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 8, 1, []⟩,
  ⟨⟨102, 2, 4, 13, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 204, 1, [136314752, 136314496, 136314236, 140557820, 136297468, 136313980, 136313982, 136297210, 136313720, 142720633, 142703992, 136296952]⟩
]

theorem easyOrthogonalCertificatesBlock13_valid :
    easyOrthogonalCertificatesBlock13.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock14 : List EasyOrthogonalCertificate :=
[
  ⟨⟨14, 1, 2, 7, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 7, 1, []⟩,
  ⟨⟨27, 1, 2, 14, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 54, 2, [140591488, 140590972, 140557692, 140557432, 140590456, 140557176, 140507509, 140556916, 140540277, 140589940, 140556660, 140506997, 140556664]⟩,
  ⟨⟨45, 2, 5, 6, 4, 2, 2⟩, .oneTwoFiveCross, 129879686, 486271, 45, 1, [140608001, 140591230, 136347776, 140607614, 140590972]⟩,
  ⟨⟨66, 2, 4, 9, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 132, 1, [140607872, 140607745, 140574332, 140574203, 140607358, 140607227, 142737276, 140540792]⟩,
  ⟨⟨104, 2, 4, 13, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 13, 1, []⟩,
  ⟨⟨27, 2, 3, 5, 0, 2, 0⟩, .oneTwoFiveCross, 168942186, 594049, 3, 2, [138444801]⟩,
  ⟨⟨104, 2, 4, 14, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 52, 1, [140591488, 140574589, 140590972]⟩
]

theorem easyOrthogonalCertificatesBlock14_valid :
    easyOrthogonalCertificatesBlock14.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock15 : List EasyOrthogonalCertificate :=
[
  ⟨⟨14, 2, 2, 4, 2, 0, 0⟩, .oneTwoTwo, 112301561, 663745, 14, 1, [140591360]⟩,
  ⟨⟨27, 2, 4, 5, 4, 0, 2⟩, .oneTwoFiveCross, 81051561, 554878, 27, 2, [136314622, 136347906, 136314364, 138494338, 134167676, 136347390, 136314106, 140640768, 134167418, 134167420, 136347132, 138493822, 136313848]⟩,
  ⟨⟨46, 2, 4, 6, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 92, 1, [136314493, 136297723, 136297727, 136297465, 136313977]⟩,
  ⟨⟨68, 2, 4, 9, 0, 2, 0⟩, .oneTwoFour, 112301561, 664801, 34, 1, [140607872, 140607745]⟩,
  ⟨⟨106, 2, 4, 14, 2, 2, 0⟩, .oneTwoFour, 112301561, 735553, 212, 1, [140608000, 140607744, 140641024, 140640897, 140607357, 140640637, 140573944, 140607097, 140573817, 140606968, 140573688, 142720375, 140573557]⟩,
  ⟨⟨15, 1, 2, 8, 2, 0, 0⟩, .oneOneTwo, 112301561, 663745, 30, 2, [140574719, 140557820, 140557562, 140573945, 140557306, 140573687, 140557048]⟩,
  ⟨⟨28, 1, 2, 14, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 14, 2, [136314751, 136314235, 136314239]⟩
]

theorem easyOrthogonalCertificatesBlock15_valid :
    easyOrthogonalCertificatesBlock15.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock16 : List EasyOrthogonalCertificate :=
[
  ⟨⟨46, 2, 5, 6, 4, 0, 2⟩, .oneTwoFiveCross, 129879686, 273817, 414, 1, [136331263, 136314494, 136331007, 136330876, 136314236, 136330747, 140624125, 136330751, 136330620, 136313978, 136313980, 136330491, 140623869, 136363775, 136330360, 140623738, 136313720, 136313722, 136330231, 140623609, 136330235, 140623613, 136363386, 136330104, 140623482, 136313462, 136363255, 136330108, 136329975, 140623353, 136396539, 136363126, 136379768, 136329844, 140623222, 136329848, 136313204, 136362999, 132036466, 136329715, 140623093, 136329719, 140623097, 136362870, 136379512, 132086132, 136329588, 140622966, 132086136, 136362739, 136312948]⟩,
  ⟨⟨68, 2, 4, 10, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 34, 1, [140591230, 140574460]⟩,
  ⟨⟨108, 2, 4, 14, 0, 2, 0⟩, .oneTwoFour, 112301561, 664801, 54, 2, [140608000, 140591101, 140590974, 140590845, 140590714, 140574075, 140557432, 140607097, 140573815, 140606968, 140573686, 140573690, 140540537]⟩,
  ⟨⟨28, 2, 2, 7, 0, 0, 0⟩, .oneTwoTwo, 112301561, 628897, 7, 2, [136314751, 136314493, 136281211]⟩,
  ⟨⟨110, 2, 4, 14, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 220, 1, [136314751, 140574849, 136314235, 140574333, 136264443, 140557561, 136280697, 140524539, 136313719, 140573817, 136247417, 140573821, 140557045]⟩,
  ⟨⟨70, 2, 4, 9, 2, 0, 0⟩, .oneTwoFour, 112301561, 735619, 140, 1, [140591360, 140591102, 136281214, 140590844, 140574336, 140574074, 140590586, 136280700]⟩,
  ⟨⟨112, 2, 4, 14, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 14, 2, [136314751, 136297854, 136314235]⟩
]

theorem easyOrthogonalCertificatesBlock16_valid :
    easyOrthogonalCertificatesBlock16.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificatesBlock17 : List EasyOrthogonalCertificate :=
[
  ⟨⟨28, 2, 4, 4, 0, 2, 0⟩, .oneTwoFour, 112301561, 664801, 14, 2, [142754689, 142737792, 142754173]⟩,
  ⟨⟨16, 1, 2, 8, 0, 0, 0⟩, .oneOneTwo, 112301561, 628897, 8, 1, []⟩,
  ⟨⟨28, 2, 4, 5, 4, 2, 0⟩, .oneTwoFour, 112301561, 663712, 14, 2, [140574719, 140590973, 140590844]⟩,
  ⟨⟨48, 2, 4, 6, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 6, 2, [136314493]⟩,
  ⟨⟨72, 2, 4, 9, 0, 0, 0⟩, .oneTwoFour, 112301561, 628897, 9, 1, []⟩,
  ⟨⟨16, 2, 2, 4, 0, 0, 0⟩, .oneTwoFour, 73239061, 591871, 2, 1, []⟩,
  ⟨⟨72, 2, 4, 10, 4, 0, 0⟩, .oneTwoFour, 112301561, 663745, 36, 1, [140591490, 140574591]⟩
]

theorem easyOrthogonalCertificatesBlock17_valid :
    easyOrthogonalCertificatesBlock17.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def easyOrthogonalCertificates : List EasyOrthogonalCertificate :=
  easyOrthogonalCertificatesBlock00 ++
    easyOrthogonalCertificatesBlock01 ++
    easyOrthogonalCertificatesBlock02 ++
    easyOrthogonalCertificatesBlock03 ++
    easyOrthogonalCertificatesBlock04 ++
    easyOrthogonalCertificatesBlock05 ++
    easyOrthogonalCertificatesBlock06 ++
    easyOrthogonalCertificatesBlock07 ++
    easyOrthogonalCertificatesBlock08 ++
    easyOrthogonalCertificatesBlock09 ++
    easyOrthogonalCertificatesBlock10 ++
    easyOrthogonalCertificatesBlock11 ++
    easyOrthogonalCertificatesBlock12 ++
    easyOrthogonalCertificatesBlock13 ++
    easyOrthogonalCertificatesBlock14 ++
    easyOrthogonalCertificatesBlock15 ++
    easyOrthogonalCertificatesBlock16 ++
    easyOrthogonalCertificatesBlock17

theorem easyOrthogonalCertificates_valid :
    easyOrthogonalCertificates.Forall (·.IsValid) := by
  rw [easyOrthogonalCertificates]
  exact List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨easyOrthogonalCertificatesBlock00_valid, easyOrthogonalCertificatesBlock01_valid⟩, easyOrthogonalCertificatesBlock02_valid⟩, easyOrthogonalCertificatesBlock03_valid⟩, easyOrthogonalCertificatesBlock04_valid⟩, easyOrthogonalCertificatesBlock05_valid⟩, easyOrthogonalCertificatesBlock06_valid⟩, easyOrthogonalCertificatesBlock07_valid⟩, easyOrthogonalCertificatesBlock08_valid⟩, easyOrthogonalCertificatesBlock09_valid⟩, easyOrthogonalCertificatesBlock10_valid⟩, easyOrthogonalCertificatesBlock11_valid⟩, easyOrthogonalCertificatesBlock12_valid⟩, easyOrthogonalCertificatesBlock13_valid⟩, easyOrthogonalCertificatesBlock14_valid⟩, easyOrthogonalCertificatesBlock15_valid⟩, easyOrthogonalCertificatesBlock16_valid⟩, easyOrthogonalCertificatesBlock17_valid⟩

theorem easyOrthogonalCertificates_length : easyOrthogonalCertificates.length = 126 := by
  rfl

def easyOrthogonalTernaryCertificates : List TernaryEscalatorCertificate :=
  easyOrthogonalCertificates.map (·.node)

theorem easyOrthogonalTernaryCertificates_nodup :
    easyOrthogonalTernaryCertificates.Nodup := by
  set_option maxRecDepth 10000 in
    decide

theorem easyOrthogonalTernaryCertificates_nonexceptional :
    easyOrthogonalTernaryCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  rw [easyOrthogonalTernaryCertificates, List.forall_map_iff]
  change easyOrthogonalCertificates.Forall
    (fun certificate => certificate.node ∈ nonexceptionalTernaryCertificates)
  exact easyOrthogonalCertificates_valid.imp (fun _ hvalid => hvalid.1)

theorem easyOrthogonalTernaryCertificates_universal :
    easyOrthogonalTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm) := by
  rw [easyOrthogonalTernaryCertificates, List.forall_map_iff]
  change easyOrthogonalCertificates.Forall
    (fun certificate => IsUniversal certificate.node.quaternaryForm)
  exact easyOrthogonalCertificates_valid.imp
    (fun certificate hvalid => certificate.universal hvalid)


end Submission.Escalator
