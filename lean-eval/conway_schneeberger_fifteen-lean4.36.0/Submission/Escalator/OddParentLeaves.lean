import Submission.Escalator.EasyOrthogonalLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers
open GeometryOfNumbers

def oneTwoThreeTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 0; 0, 0, 3]

theorem evalQ_oneTwoThreeTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneTwoThreeTernaryForm x = x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 := by
  simp [oneTwoThreeTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

inductive OneTwoThreeTransform
  | abcPPP | bacPPP | cabPPP
  | abcPPM | abcPMP | abcPMM
  | bacPPM | bacPMP | bacPMM
  | cabPPM | cabPMP | cabPMM
  deriving DecidableEq, Repr

instance : Fintype OneTwoThreeTransform where
  elems := [
    .abcPPP, .bacPPP, .cabPPP,
    .abcPPM, .abcPMP, .abcPMM,
    .bacPPM, .bacPMP, .bacPMM,
    .cabPPM, .cabPMP, .cabPMM
  ].toFinset
  complete x := by cases x <;> simp

def OneTwoThreeTransform.apply {R : Type*} [Ring R]
    (transform : OneTwoThreeTransform) (a b c : R) : Fin 3 → R :=
  match transform with
  | .abcPPP => ![a, b, c] | .bacPPP => ![b, a, c] | .cabPPP => ![c, a, b]
  | .abcPPM => ![a, b, -c] | .abcPMP => ![a, -b, c] | .abcPMM => ![a, -b, -c]
  | .bacPPM => ![b, a, -c] | .bacPMP => ![b, -a, c] | .bacPMM => ![b, -a, -c]
  | .cabPPM => ![c, a, -b] | .cabPMP => ![c, -a, b] | .cabPMM => ![c, -a, -b]

def OneTwoThreeTransform.IsCompatible
    (transform : OneTwoThreeTransform) (a b c : ZMod 12) : Prop :=
  let transformed := transform.apply a b c
  2 * transformed 1 = 2 * transformed 2 ∧ 2 * transformed 0 = 4 * transformed 1

instance instDecidableOneTwoThreeTransformAdmissible
    (transform : OneTwoThreeTransform) (a b c : ZMod 12) :
    Decidable (OneTwoThreeTransform.IsCompatible transform a b c) := by
  unfold OneTwoThreeTransform.IsCompatible
  infer_instance

theorem exists_oneTwoThreeTransform_zmod_twelve :
    ∀ a b c : ZMod 12,
      a ^ 2 + b ^ 2 + c ^ 2 = 0 ∨ a ^ 2 + b ^ 2 + c ^ 2 = 6 →
      ∃ transform : OneTwoThreeTransform,
        OneTwoThreeTransform.IsCompatible transform a b c := by
  decide

theorem oneTwoThreeTernaryForm_represents_of_scaled_congruences
    {a b c n : ℤ} (hsum : a ^ 2 + b ^ 2 + c ^ 2 = 6 * n)
    (hbc : (2 * b : ZMod 12) = 2 * c) (hab : (2 * a : ZMod 12) = 4 * b) :
    Represents oneTwoThreeTernaryForm n := by
  have hbcCast : ((2 * b : ℤ) : ZMod 12) = ((2 * c : ℤ) : ZMod 12) := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using hbc
  have habCast : ((2 * a : ℤ) : ZMod 12) = ((4 * b : ℤ) : ZMod 12) := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using hab
  have hbcDiv : (12 : ℤ) ∣ 2 * c - 2 * b :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (2 * b) (2 * c) 12).mp hbcCast
  have habDiv : (12 : ℤ) ∣ 4 * b - 2 * a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (2 * a) (4 * b) 12).mp habCast
  obtain ⟨z, hz⟩ := hbcDiv
  obtain ⟨k, hk⟩ := habDiv
  have hc : c = b + 6 * z := by omega
  have ha : a = 2 * b - 6 * k := by omega
  refine ⟨![-b + 2 * k - z, z + k, z], ?_⟩
  rw [evalQ_oneTwoThreeTernaryForm]
  change (-b + 2 * k - z) ^ 2 + 2 * (z + k) ^ 2 + 3 * z ^ 2 = n
  rw [ha, hc] at hsum
  ring_nf at hsum ⊢
  nlinarith [hsum]

theorem oneTwoThreeTernaryForm_represents_of_not_exception (n : ℕ)
    (hnotException : ¬ is_three_square_exception (6 * n)) :
    Represents oneTwoThreeTernaryForm (n : ℤ) := by
  obtain ⟨a, b, c, habc⟩ := sum_three_squares_of_not_exception (6 * n) hnotException
  have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 6 * n := by
    exact_mod_cast habc
  have hsix :
      (6 : ZMod 12) * (n : ZMod 12) = 0 ∨
        (6 : ZMod 12) * (n : ZMod 12) = 6 := by
    rcases n.even_or_odd with heven | hodd
    · left
      obtain ⟨k, rfl⟩ := heven
      push_cast
      ring_nf
      rw [show (12 : ZMod 12) = 0 by exact ZMod.natCast_self 12]
      simp
    · right
      obtain ⟨k, rfl⟩ := hodd
      push_cast
      ring_nf
      rw [show (12 : ZMod 12) = 0 by exact ZMod.natCast_self 12]
      simp
  have habcMod :
      (a : ZMod 12) ^ 2 + (b : ZMod 12) ^ 2 + (c : ZMod 12) ^ 2 = 0 ∨
        (a : ZMod 12) ^ 2 + (b : ZMod 12) ^ 2 + (c : ZMod 12) ^ 2 = 6 := by
    have hcast := congrArg (fun value : ℤ => (value : ZMod 12)) habcZ
    push_cast at hcast
    rcases hsix with hsix | hsix
    · exact Or.inl (hcast.trans hsix)
    · exact Or.inr (hcast.trans hsix)
  obtain ⟨transform, htransform⟩ :=
    exists_oneTwoThreeTransform_zmod_twelve a b c habcMod
  fin_cases transform <;>
    simp [OneTwoThreeTransform.IsCompatible, OneTwoThreeTransform.apply] at htransform
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences habcZ
      htransform.1 htransform.2
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := b) (b := a) (c := c) (by nlinarith [habcZ]) htransform.1 htransform.2
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := c) (b := a) (c := b) (by nlinarith [habcZ]) htransform.1 htransform.2
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := a) (b := b) (c := -c) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := a) (b := -b) (c := c) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := a) (b := -b) (c := -c) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := b) (b := a) (c := -c) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := b) (b := -a) (c := c) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := b) (b := -a) (c := -c) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := c) (b := a) (c := -b) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := c) (b := -a) (c := b) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)
  · exact oneTwoThreeTernaryForm_represents_of_scaled_congruences
      (a := c) (b := -a) (c := -b) (by nlinarith [habcZ])
      (by simpa using htransform.1) (by simpa using htransform.2)

theorem oneTwoThreeTernaryForm_represents_odd (n : ℕ) (hn : Odd n) :
    Represents oneTwoThreeTernaryForm (n : ℤ) := by
  apply oneTwoThreeTernaryForm_represents_of_not_exception
  apply not_three_square_exception_of_mod_eight <;>
    have hnMod : n % 2 = 1 := Nat.odd_iff.mp hn
  all_goals omega

def oddParentExtendedForm (complement : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![oneTwoThreeTernaryForm 0 0, oneTwoThreeTernaryForm 0 1,
      oneTwoThreeTernaryForm 0 2, 0;
     oneTwoThreeTernaryForm 1 0, oneTwoThreeTernaryForm 1 1,
      oneTwoThreeTernaryForm 1 2, 0;
     oneTwoThreeTernaryForm 2 0, oneTwoThreeTernaryForm 2 1,
      oneTwoThreeTernaryForm 2 2, 0;
     0, 0, 0, complement]

theorem evalQ_oddParentExtendedForm (complement : ℕ) (x : Fin 4 → ℤ) :
    evalQ (oddParentExtendedForm complement) x =
      evalQ oneTwoThreeTernaryForm ![x 0, x 1, x 2] + complement * x 3 ^ 2 := by
  simp [oddParentExtendedForm, oneTwoThreeTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

structure OddParentCertificate where
  node : TernaryEscalatorCertificate
  basisCode : ℕ
  orthogonalCode : ℕ
  complement : ℕ
  smallCodes : List ℕ
  deriving Repr

def OddParentCertificate.smallValues (certificate : OddParentCertificate) : List ℕ :=
  (List.range (certificate.complement + 1)).filter (fun m => 0 < m ∧ Even m)

def OddParentCertificate.IsValid (certificate : OddParentCertificate) : Prop :=
  certificate.node ∈ nonexceptionalTernaryCertificates ∧
    gram certificate.node.quaternaryForm
      (easyCombinedBasis certificate.basisCode certificate.orthogonalCode) =
        oddParentExtendedForm certificate.complement ∧
    Odd certificate.complement ∧
    List.Forall₂
      (fun (m : ℕ) code =>
        evalQ certificate.node.quaternaryForm (easyRepresentationVector code) = (m : ℤ))
      certificate.smallValues certificate.smallCodes

instance instDecidableOddParentCertificateIsValid
    (certificate : OddParentCertificate) : Decidable certificate.IsValid := by
  unfold OddParentCertificate.IsValid
  infer_instance

theorem OddParentCertificate.represents_parent
    (certificate : OddParentCertificate) (hvalid : certificate.IsValid) {m : ℕ}
    (hrep : Represents oneTwoThreeTernaryForm (m : ℤ)) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have heta : ![x 0, x 1, x 2] = x := by
    funext i
    fin_cases i <;> rfl
  have hextended : Represents (oddParentExtendedForm certificate.complement) (m : ℤ) := by
    refine ⟨![x 0, x 1, x 2, 0], ?_⟩
    rw [evalQ_oddParentExtendedForm]
    simp
    rw [heta, hx]
  rw [← hvalid.2.1] at hextended
  exact represents_of_gram hextended

theorem OddParentCertificate.represents_of_subtract
    (certificate : OddParentCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hlt : certificate.complement < m)
    (hrep : Represents oneTwoThreeTernaryForm (m - certificate.complement : ℕ)) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have heta : ![x 0, x 1, x 2] = x := by
    funext i
    fin_cases i <;> rfl
  have hextended : Represents (oddParentExtendedForm certificate.complement) (m : ℤ) := by
    refine ⟨![x 0, x 1, x 2, 1], ?_⟩
    rw [evalQ_oddParentExtendedForm]
    simp
    rw [heta, hx]
    exact_mod_cast Nat.sub_add_cancel hlt.le
  rw [← hvalid.2.1] at hextended
  exact represents_of_gram hextended

theorem OddParentCertificate.represents_small
    (certificate : OddParentCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hmpos : 0 < m) (hmle : m ≤ certificate.complement) (heven : Even m) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  have hmem : m ∈ certificate.smallValues := by
    unfold OddParentCertificate.smallValues
    simp only [List.mem_filter, List.mem_range]
    constructor
    · omega
    · exact decide_eq_true ⟨hmpos, heven⟩
  obtain ⟨code, hcode⟩ := exists_right_of_forall₂ hvalid.2.2.2 hmem
  exact ⟨easyRepresentationVector code, hcode⟩

theorem OddParentCertificate.universal
    (certificate : OddParentCertificate) (hvalid : certificate.IsValid) :
    IsUniversal certificate.node.quaternaryForm := by
  by_contra hU
  rcases (truant certificate.node.quaternaryForm hU).even_or_odd with heven | hodd
  · by_cases hle :
        truant certificate.node.quaternaryForm hU ≤ certificate.complement
    · exact truant_not_represents hU
        (certificate.represents_small hvalid _ (truant_pos hU) hle heven)
    · have hlt : certificate.complement < truant certificate.node.quaternaryForm hU :=
        Nat.lt_of_not_ge hle
      have hoddRemainder :
          Odd (truant certificate.node.quaternaryForm hU - certificate.complement) :=
        Nat.Even.sub_odd hlt.le heven hvalid.2.2.1
      exact truant_not_represents hU
        (certificate.represents_of_subtract hvalid _ hlt
          (oneTwoThreeTernaryForm_represents_odd _ hoddRemainder))
  · exact truant_not_represents hU
      (certificate.represents_parent hvalid
        (oneTwoThreeTernaryForm_represents_odd _ hodd))

def oddParentCertificates : List OddParentCertificate :=
[
  ⟨⟨18, 2, 3, 3, 0, 0, 0⟩, 112301561, 628897, 3, [138461311]⟩,
  ⟨⟨34, 2, 3, 6, 2, 0, 0⟩, 112301561, 699682, 51,
    [138461311, 138444798, 138444669, 140591487, 140591358, 136298109,
     136297980, 138428156, 136314491, 140574716, 140574589, 138427898,
     140574587, 136281338, 134167931, 142721534, 136281209, 134167802,
     136297720, 142721276, 134151289, 134134780, 134134651, 134134778,
     134134649]⟩,
  ⟨⟨54, 2, 3, 9, 0, 0, 0⟩, 112301561, 628897, 9,
    [138461311, 138444798, 138444669, 138461182]⟩,
  ⟨⟨58, 2, 3, 10, 2, 0, 0⟩, 112301561, 699682, 87,
    [138461311, 138444798, 138444669, 138461182, 136314751, 140591487,
     140591358, 136298109, 136297980, 140591229, 136314491, 138427898,
     140574589, 136281340, 140574587, 136281338, 136281211, 138411514,
     136281209, 142738176, 142738047, 134168060, 134167931, 142721534,
     142721405, 134167802, 138411127, 142721276, 140557816, 134134780,
     134134651, 134134778, 134134649, 134134522, 136264438, 134134520,
     134151031, 134134776, 134134393, 134118138, 142704505, 140541174,
     140541047]⟩,
  ⟨⟨42, 2, 3, 7, 0, 0, 0⟩, 112301561, 628897, 7,
    [138461311, 138444798, 138444669]⟩,
  ⟨⟨46, 2, 3, 8, 2, 0, 0⟩, 112301561, 699682, 69,
    [138461311, 138444798, 138444669, 136314751, 140591487, 140591358,
     136298109, 136297980, 138428027, 136314491, 140574716, 138427898,
     136281340, 140574587, 136281338, 142738176, 142738047, 136281209,
     134167931, 142721534, 142721405, 134167802, 140557945, 142721276,
     134151289, 134134780, 134134651, 134134778, 134134649, 134134522,
     140557689, 134134520, 134151031, 136264438]⟩,
  ⟨⟨30, 2, 3, 5, 0, 0, 0⟩, 112301561, 628897, 5,
    [138461311, 138444798]⟩
]

theorem oddParentCertificates_valid : oddParentCertificates.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def oddParentTernaryCertificates : List TernaryEscalatorCertificate :=
  oddParentCertificates.map (·.node)

theorem oddParentTernaryCertificates_nodup : oddParentTernaryCertificates.Nodup := by
  decide

theorem oddParentTernaryCertificates_nonexceptional :
    oddParentTernaryCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  rw [oddParentTernaryCertificates, List.forall_map_iff]
  change oddParentCertificates.Forall
    (fun certificate => certificate.node ∈ nonexceptionalTernaryCertificates)
  exact oddParentCertificates_valid.imp (fun _ hvalid => hvalid.1)

theorem oddParentTernaryCertificates_universal :
    oddParentTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm) := by
  rw [oddParentTernaryCertificates, List.forall_map_iff]
  change oddParentCertificates.Forall
    (fun certificate => IsUniversal certificate.node.quaternaryForm)
  exact oddParentCertificates_valid.imp
    (fun certificate hvalid => certificate.universal hvalid)

end Submission.Escalator
