import Submission.Escalator.Core

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

def ternaryEscalatorForms : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [ !![1, 0, 0; 0, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 1, 0; 0, 0, 2],
    !![1, 0, 0; 0, 1, 0; 0, 0, 3],
    !![1, 0, 0; 0, 2, 0; 0, 0, 2],
    !![1, 0, 0; 0, 2, 0; 0, 0, 3],
    !![1, 0, 0; 0, 2, 1; 0, 1, 4],
    !![1, 0, 0; 0, 2, 0; 0, 0, 4],
    !![1, 0, 0; 0, 2, 1; 0, 1, 5],
    !![1, 0, 0; 0, 2, 0; 0, 0, 5] ]

theorem ternaryEscalatorForms_nodup : ternaryEscalatorForms.Nodup := by
  decide

def ternaryEscalatorFormSet : Finset (Matrix (Fin 3) (Fin 3) ℤ) :=
  ternaryEscalatorForms.toFinset

theorem ternaryEscalatorFormSet_card : ternaryEscalatorFormSet.card = 9 := by
  rw [ternaryEscalatorFormSet, List.toFinset_card_of_nodup ternaryEscalatorForms_nodup]
  rfl

structure TernaryEscalatorCertificate where
  determinant : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq, Repr

def TernaryEscalatorCertificate.form
    (certificate : TernaryEscalatorCertificate) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(certificate.a : ℤ), certificate.f / 2, certificate.e / 2;
     certificate.f / 2, certificate.b, certificate.d / 2;
     certificate.e / 2, certificate.d / 2, certificate.c]

def TernaryEscalatorCertificate.quaternaryForm
    (certificate : TernaryEscalatorCertificate) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, (certificate.a : ℤ), certificate.f / 2, certificate.e / 2;
     0, certificate.f / 2, certificate.b, certificate.d / 2;
     0, certificate.e / 2, certificate.d / 2, certificate.c]

def TernaryEscalatorCertificate.HasValidDeterminantData
    (certificate : TernaryEscalatorCertificate) : Prop :=
  certificate.d % 2 = 0 ∧ certificate.e % 2 = 0 ∧ certificate.f % 2 = 0 ∧
    certificate.form.det = certificate.determinant

instance instDecidableTernaryEscalatorCertificateIsPositiveDefinite
    (certificate : TernaryEscalatorCertificate) :
    Decidable certificate.HasValidDeterminantData := by
  unfold TernaryEscalatorCertificate.HasValidDeterminantData
  infer_instance

def ternaryEscalatorCertificates : List TernaryEscalatorCertificate :=
[
  ⟨1, 1, 1, 1, 0, 0, 0⟩,
  ⟨16, 2, 3, 3, 2, 0, 0⟩,
  ⟨30, 2, 4, 4, 2, 0, 0⟩,
  ⟨49, 2, 3, 9, 2, 2, 0⟩,
  ⟨72, 2, 5, 8, 4, 0, 0⟩,
  ⟨2, 1, 1, 2, 0, 0, 0⟩,
  ⟨17, 1, 2, 9, 2, 0, 0⟩,
  ⟨31, 2, 3, 6, 2, 2, 0⟩,
  ⟨49, 2, 4, 7, 0, 0, 2⟩,
  ⟨74, 2, 4, 10, 2, 2, 0⟩,
  ⟨3, 1, 1, 3, 0, 0, 0⟩,
  ⟨17, 1, 3, 6, 2, 0, 0⟩,
  ⟨31, 2, 4, 5, 0, 2, 2⟩,
  ⟨49, 2, 5, 6, 0, 2, 2⟩,
  ⟨76, 2, 4, 10, 0, 2, 0⟩,
  ⟨3, 1, 2, 2, 2, 0, 0⟩,
  ⟨17, 2, 3, 4, 0, 2, 2⟩,
  ⟨32, 2, 4, 4, 0, 0, 0⟩,
  ⟨50, 2, 4, 7, 2, 2, 0⟩,
  ⟨77, 2, 5, 9, 4, 2, 0⟩,
  ⟨4, 1, 1, 4, 0, 0, 0⟩,
  ⟨18, 1, 2, 9, 0, 0, 0⟩,
  ⟨32, 2, 4, 5, 4, 0, 0⟩,
  ⟨50, 2, 5, 5, 0, 0, 0⟩,
  ⟨78, 2, 4, 10, 2, 0, 0⟩,
  ⟨4, 1, 2, 2, 0, 0, 0⟩,
  ⟨18, 1, 3, 6, 0, 0, 0⟩,
  ⟨33, 2, 3, 6, 0, 2, 0⟩,
  ⟨51, 2, 3, 9, 0, 2, 0⟩,
  ⟨78, 2, 5, 8, 2, 0, 0⟩,
  ⟨4, 2, 2, 2, 2, 2, 0⟩,
  ⟨18, 2, 2, 5, 2, 0, 0⟩,
  ⟨33, 2, 4, 5, 2, 0, 2⟩,
  ⟨52, 2, 3, 9, 2, 0, 0⟩,
  ⟨80, 2, 4, 10, 0, 0, 0⟩,
  ⟨5, 1, 1, 5, 0, 0, 0⟩,
  ⟨18, 2, 3, 3, 0, 0, 0⟩,
  ⟨34, 2, 3, 6, 2, 0, 0⟩,
  ⟨52, 2, 5, 6, 2, 0, 2⟩,
  ⟨80, 2, 4, 11, 4, 0, 0⟩,
  ⟨5, 1, 2, 3, 2, 0, 0⟩,
  ⟨18, 2, 3, 4, 2, 0, 2⟩,
  ⟨34, 2, 4, 5, 2, 2, 0⟩,
  ⟨52, 2, 5, 6, 4, 0, 0⟩,
  ⟨80, 2, 5, 8, 0, 0, 0⟩,
  ⟨6, 1, 1, 6, 0, 0, 0⟩,
  ⟨19, 1, 2, 10, 2, 0, 0⟩,
  ⟨34, 2, 4, 6, 4, 0, 2⟩,
  ⟨53, 2, 5, 6, 2, 2, 0⟩,
  ⟨82, 2, 4, 11, 2, 2, 0⟩,
  ⟨6, 1, 2, 3, 0, 0, 0⟩,
  ⟨19, 2, 3, 4, 2, 2, 0⟩,
  ⟨35, 2, 4, 5, 0, 0, 2⟩,
  ⟨54, 2, 3, 9, 0, 0, 0⟩,
  ⟨82, 2, 5, 9, 4, 0, 0⟩,
  ⟨6, 2, 2, 2, 2, 0, 0⟩,
  ⟨20, 1, 2, 10, 0, 0, 0⟩,
  ⟨36, 2, 3, 6, 0, 0, 0⟩,
  ⟨54, 2, 4, 7, 2, 0, 0⟩,
  ⟨83, 2, 5, 9, 2, 2, 0⟩,
  ⟨7, 1, 1, 7, 0, 0, 0⟩,
  ⟨20, 2, 2, 5, 0, 0, 0⟩,
  ⟨36, 2, 4, 5, 0, 2, 0⟩,
  ⟨54, 2, 5, 6, 0, 0, 2⟩,
  ⟨85, 2, 5, 9, 0, 2, 0⟩,
  ⟨7, 1, 2, 4, 2, 0, 0⟩,
  ⟨20, 2, 2, 6, 2, 2, 0⟩,
  ⟨36, 2, 4, 6, 4, 2, 0⟩,
  ⟨54, 2, 5, 7, 4, 2, 2⟩,
  ⟨86, 2, 4, 11, 2, 0, 0⟩,
  ⟨7, 2, 2, 3, 2, 0, 2⟩,
  ⟨20, 2, 4, 4, 4, 2, 0⟩,
  ⟨36, 2, 5, 5, 4, 2, 2⟩,
  ⟨55, 2, 3, 10, 2, 2, 0⟩,
  ⟨87, 2, 5, 10, 4, 2, 0⟩,
  ⟨8, 1, 2, 4, 0, 0, 0⟩,
  ⟨21, 2, 3, 4, 0, 2, 0⟩,
  ⟨37, 2, 5, 5, 4, 2, 0⟩,
  ⟨55, 2, 5, 6, 0, 2, 0⟩,
  ⟨88, 2, 4, 11, 0, 0, 0⟩,
  ⟨8, 1, 3, 3, 2, 0, 0⟩,
  ⟨22, 1, 2, 11, 0, 0, 0⟩,
  ⟨38, 2, 4, 5, 2, 0, 0⟩,
  ⟨55, 2, 5, 7, 4, 0, 2⟩,
  ⟨88, 2, 4, 12, 4, 0, 0⟩,
  ⟨8, 2, 2, 2, 0, 0, 0⟩,
  ⟨22, 2, 2, 6, 2, 0, 0⟩,
  ⟨38, 2, 4, 6, 0, 2, 2⟩,
  ⟨56, 2, 4, 7, 0, 0, 0⟩,
  ⟨88, 2, 5, 9, 2, 0, 0⟩,
  ⟨8, 2, 2, 3, 2, 2, 0⟩,
  ⟨22, 2, 3, 4, 2, 0, 0⟩,
  ⟨39, 2, 3, 7, 0, 2, 0⟩,
  ⟨56, 2, 4, 8, 4, 0, 0⟩,
  ⟨90, 2, 4, 12, 2, 2, 0⟩,
  ⟨9, 1, 2, 5, 2, 0, 0⟩,
  ⟨22, 2, 3, 5, 0, 2, 2⟩,
  ⟨40, 2, 3, 7, 2, 0, 0⟩,
  ⟨57, 2, 3, 10, 0, 2, 0⟩,
  ⟨90, 2, 5, 9, 0, 0, 0⟩,
  ⟨9, 1, 3, 3, 0, 0, 0⟩,
  ⟨23, 1, 2, 12, 2, 0, 0⟩,
  ⟨40, 2, 4, 5, 0, 0, 0⟩,
  ⟨58, 2, 3, 10, 2, 0, 0⟩,
  ⟨92, 2, 4, 13, 4, 2, 0⟩,
  ⟨9, 2, 2, 3, 0, 0, 2⟩,
  ⟨23, 2, 3, 5, 2, 0, 2⟩,
  ⟨40, 2, 4, 6, 2, 0, 2⟩,
  ⟨58, 2, 4, 8, 2, 2, 0⟩,
  ⟨92, 2, 5, 10, 4, 0, 0⟩,
  ⟨10, 1, 2, 5, 0, 0, 0⟩,
  ⟨24, 1, 2, 12, 0, 0, 0⟩,
  ⟨40, 2, 4, 6, 4, 0, 0⟩,
  ⟨58, 2, 5, 6, 2, 0, 0⟩,
  ⟨93, 2, 5, 10, 2, 2, 0⟩,
  ⟨10, 2, 2, 3, 2, 0, 0⟩,
  ⟨24, 2, 2, 6, 0, 0, 0⟩,
  ⟨41, 2, 4, 7, 4, 0, 2⟩,
  ⟨58, 2, 5, 7, 0, 2, 2⟩,
  ⟨94, 2, 4, 12, 2, 0, 0⟩,
  ⟨10, 2, 2, 4, 2, 0, 2⟩,
  ⟨24, 2, 2, 7, 2, 2, 0⟩,
  ⟨42, 2, 3, 7, 0, 0, 0⟩,
  ⟨60, 2, 3, 10, 0, 0, 0⟩,
  ⟨95, 2, 5, 10, 0, 2, 0⟩,
  ⟨11, 1, 2, 6, 2, 0, 0⟩,
  ⟨24, 2, 3, 4, 0, 0, 0⟩,
  ⟨42, 2, 4, 6, 0, 0, 2⟩,
  ⟨60, 2, 4, 9, 4, 2, 0⟩,
  ⟨96, 2, 4, 12, 0, 0, 0⟩,
  ⟨11, 1, 3, 4, 2, 0, 0⟩,
  ⟨24, 2, 4, 4, 0, 2, 2⟩,
  ⟨42, 2, 4, 6, 2, 2, 0⟩,
  ⟨60, 2, 5, 6, 0, 0, 0⟩,
  ⟨96, 2, 4, 13, 4, 0, 0⟩,
  ⟨12, 1, 2, 6, 0, 0, 0⟩,
  ⟨24, 2, 4, 4, 4, 0, 0⟩,
  ⟨42, 2, 5, 5, 4, 0, 0⟩,
  ⟨61, 2, 5, 7, 2, 0, 2⟩,
  ⟨98, 2, 4, 13, 2, 2, 0⟩,
  ⟨12, 1, 3, 4, 0, 0, 0⟩,
  ⟨25, 1, 2, 13, 2, 0, 0⟩,
  ⟨43, 2, 3, 8, 2, 2, 0⟩,
  ⟨62, 2, 4, 8, 2, 0, 0⟩,
  ⟨98, 2, 5, 10, 2, 0, 0⟩,
  ⟨12, 2, 2, 3, 0, 0, 0⟩,
  ⟨25, 2, 3, 5, 2, 2, 0⟩,
  ⟨43, 2, 5, 5, 2, 0, 2⟩,
  ⟨62, 2, 5, 7, 4, 0, 0⟩,
  ⟨100, 2, 4, 13, 0, 2, 0⟩,
  ⟨12, 2, 2, 4, 0, 0, 2⟩,
  ⟨26, 1, 2, 13, 0, 0, 0⟩,
  ⟨44, 2, 4, 6, 0, 2, 0⟩,
  ⟨63, 2, 5, 7, 0, 0, 2⟩,
  ⟨100, 2, 4, 14, 4, 2, 0⟩,
  ⟨13, 2, 2, 5, 2, 0, 2⟩,
  ⟨26, 2, 2, 7, 2, 0, 0⟩,
  ⟨45, 2, 4, 7, 0, 2, 2⟩,
  ⟨63, 2, 5, 7, 2, 2, 0⟩,
  ⟨100, 2, 5, 10, 0, 0, 0⟩,
  ⟨13, 2, 3, 3, 2, 2, 0⟩,
  ⟨26, 2, 4, 4, 2, 2, 0⟩,
  ⟨45, 2, 5, 5, 0, 2, 0⟩,
  ⟨64, 2, 4, 8, 0, 0, 0⟩,
  ⟨102, 2, 4, 13, 2, 0, 0⟩,
  ⟨14, 1, 2, 7, 0, 0, 0⟩,
  ⟨27, 1, 2, 14, 2, 0, 0⟩,
  ⟨45, 2, 5, 6, 4, 2, 2⟩,
  ⟨66, 2, 4, 9, 2, 2, 0⟩,
  ⟨104, 2, 4, 13, 0, 0, 0⟩,
  ⟨14, 1, 3, 5, 2, 0, 0⟩,
  ⟨27, 2, 3, 5, 0, 2, 0⟩,
  ⟨46, 2, 3, 8, 2, 0, 0⟩,
  ⟨67, 2, 5, 8, 4, 2, 0⟩,
  ⟨104, 2, 4, 14, 4, 0, 0⟩,
  ⟨14, 2, 2, 4, 2, 0, 0⟩,
  ⟨27, 2, 4, 5, 4, 0, 2⟩,
  ⟨46, 2, 4, 6, 2, 0, 0⟩,
  ⟨68, 2, 4, 9, 0, 2, 0⟩,
  ⟨106, 2, 4, 14, 2, 2, 0⟩,
  ⟨15, 1, 2, 8, 2, 0, 0⟩,
  ⟨28, 1, 2, 14, 0, 0, 0⟩,
  ⟨46, 2, 5, 6, 4, 0, 2⟩,
  ⟨68, 2, 4, 10, 4, 2, 0⟩,
  ⟨108, 2, 4, 14, 0, 2, 0⟩,
  ⟨15, 1, 3, 5, 0, 0, 0⟩,
  ⟨28, 2, 2, 7, 0, 0, 0⟩,
  ⟨47, 2, 4, 7, 2, 0, 2⟩,
  ⟨68, 2, 5, 7, 2, 0, 0⟩,
  ⟨110, 2, 4, 14, 2, 0, 0⟩,
  ⟨15, 2, 2, 5, 0, 0, 2⟩,
  ⟨28, 2, 3, 5, 2, 0, 0⟩,
  ⟨47, 2, 5, 6, 4, 2, 0⟩,
  ⟨70, 2, 4, 9, 2, 0, 0⟩,
  ⟨112, 2, 4, 14, 0, 0, 0⟩,
  ⟨15, 2, 3, 3, 0, 2, 0⟩,
  ⟨28, 2, 4, 4, 0, 2, 0⟩,
  ⟨48, 2, 3, 8, 0, 0, 0⟩,
  ⟨70, 2, 5, 7, 0, 0, 0⟩,
  ⟨16, 1, 2, 8, 0, 0, 0⟩,
  ⟨28, 2, 4, 5, 4, 2, 0⟩,
  ⟨48, 2, 4, 6, 0, 0, 0⟩,
  ⟨72, 2, 4, 9, 0, 0, 0⟩,
  ⟨16, 2, 2, 4, 0, 0, 0⟩,
  ⟨30, 2, 3, 5, 0, 0, 0⟩,
  ⟨48, 2, 5, 5, 2, 0, 0⟩,
  ⟨72, 2, 4, 10, 4, 0, 0⟩
]

theorem ternaryEscalatorCertificates_nodup : ternaryEscalatorCertificates.Nodup := by
  set_option maxRecDepth 10000 in
    decide

theorem ternaryEscalatorCertificates_length : ternaryEscalatorCertificates.length = 207 := by
  rfl

theorem ternaryEscalatorCertificates_validDeterminantData :
    ternaryEscalatorCertificates.Forall (·.HasValidDeterminantData) := by
  set_option maxRecDepth 10000 in
    decide

def ternaryEscalatorForm (index : Fin 9) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![ !![1, 0, 0; 0, 1, 0; 0, 0, 1],
     !![1, 0, 0; 0, 1, 0; 0, 0, 2],
     !![1, 0, 0; 0, 1, 0; 0, 0, 3],
     !![1, 0, 0; 0, 2, 0; 0, 0, 2],
     !![1, 0, 0; 0, 2, 0; 0, 0, 3],
     !![1, 0, 0; 0, 2, 1; 0, 1, 4],
     !![1, 0, 0; 0, 2, 0; 0, 0, 4],
     !![1, 0, 0; 0, 2, 1; 0, 1, 5],
     !![1, 0, 0; 0, 2, 0; 0, 0, 5] ] index

theorem ternaryEscalatorForms_eq_ofFn :
    List.ofFn ternaryEscalatorForm = ternaryEscalatorForms := by
  decide

def ternaryEscalatorTruant (index : Fin 9) : ℕ :=
  ![7, 14, 6, 7, 10, 7, 14, 7, 10] index

theorem ternaryEscalatorTruant_critical (index : Fin 9) :
    (ternaryEscalatorTruant index : ℤ) ∈ Submission.Helpers.criticalValues := by
  fin_cases index <;> norm_num [ternaryEscalatorTruant, Submission.Helpers.criticalValues]

def ternaryEscalatorRepresentationVector (code : ℕ) : Fin 3 → ℤ :=
  fun i => (code / 7 ^ i.val % 7 : ℤ) - 3

def TernaryEscalatorHasInitialRepresentations (index : Fin 9) (codes : List ℕ) : Prop :=
  List.Forall₂
    (fun m code => evalQ (ternaryEscalatorForm index)
      (ternaryEscalatorRepresentationVector code) = (m + 1 : ℕ))
    (List.range (ternaryEscalatorTruant index - 1)) codes

instance instDecidableAllRankFourCodesRepresented
    (index : Fin 9) (codes : List ℕ) :
    Decidable (TernaryEscalatorHasInitialRepresentations index codes) := by
  unfold TernaryEscalatorHasInitialRepresentations
  infer_instance

def ternaryEscalatorInitialRepresentationCodes : List (List ℕ) :=
  [ [170, 163, 114, 169, 162, 113],
    [170, 163, 121, 169, 162, 120, 113, 155, 168, 161, 119, 112, 154],
    [170, 163, 122, 169, 162],
    [170, 164, 163, 169, 114, 162],
    [170, 164, 163, 169, 115, 162, 120, 157, 168],
    [170, 164, 163, 169, 212, 162],
    [170, 164, 163, 169, 121, 162, 114, 120, 168, 113, 161, 155, 119],
    [170, 164, 163, 169, 213, 162],
    [170, 164, 163, 169, 122, 162, 115, 114, 168] ]

theorem ternaryEscalatorInitialRepresentationCodes_valid :
    List.Forall₂ TernaryEscalatorHasInitialRepresentations
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9))
      ternaryEscalatorInitialRepresentationCodes := by
  decide

theorem ternaryEscalator_represents_of_lt_truant
    (index : Fin 9) {codes : List ℕ}
    (hvalid : TernaryEscalatorHasInitialRepresentations index codes) {m : ℕ}
    (hmpos : 0 < m) (hm : m < ternaryEscalatorTruant index) :
    Represents (ternaryEscalatorForm index) (m : ℤ) := by
  have hindex : m - 1 < (List.range (ternaryEscalatorTruant index - 1)).length := by
    simp only [List.length_range]
    omega
  have hcode : m - 1 < codes.length := by
    rw [← hvalid.length_eq]
    exact hindex
  have heval := hvalid.get hindex hcode
  refine ⟨ternaryEscalatorRepresentationVector (codes.get ⟨m - 1, hcode⟩), ?_⟩
  simpa [Nat.sub_add_cancel hmpos] using heval

structure RankFourParentCertificate where
  parentIndex : Fin 9
  code : ℕ
  deriving DecidableEq, Repr

def RankFourParentCertificate.coordinate
    (certificate : RankFourParentCertificate) (index : Fin 16) : ℤ :=
  (certificate.code / 5 ^ index.val % 5 : ℤ) - 2

def RankFourParentCertificate.basis
    (certificate : RankFourParentCertificate) : Matrix (Fin 4) (Fin 3) ℤ :=
  fun i j => certificate.coordinate ⟨j.val * 4 + i.val, by omega⟩

def RankFourParentCertificate.truantVector
    (certificate : RankFourParentCertificate) : Fin 4 → ℤ :=
  fun i => certificate.coordinate ⟨12 + i.val, by omega⟩

def RankFourParentCertificate.basisWithTruant
    (certificate : RankFourParentCertificate) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if h : j.val < 3 then certificate.basis i ⟨j.val, h⟩
    else certificate.truantVector i

def RankFourParentCertificate.IsValid
    (node : TernaryEscalatorCertificate) (certificate : RankFourParentCertificate) : Prop :=
  gram node.quaternaryForm certificate.basis =
      ternaryEscalatorForm certificate.parentIndex ∧
    evalQ node.quaternaryForm certificate.truantVector =
      (ternaryEscalatorTruant certificate.parentIndex : ℤ) ∧
    certificate.basisWithTruant.det = 1

instance instDecidableRankFourParentCertificateIsValid
    (node : TernaryEscalatorCertificate)
    (certificate : RankFourParentCertificate) : Decidable (certificate.IsValid node) := by
  unfold RankFourParentCertificate.IsValid
  infer_instance

def rankFourParentCertificates : List RankFourParentCertificate :=
[
  ⟨0, 37954098436⟩, ⟨4, 53579098436⟩, ⟨6, 39174801561⟩, ⟨4, 47231442186⟩, ⟨8, 52114254686⟩, ⟨0, 44057614061⟩,
  ⟨1, 53579098436⟩, ⟨4, 47475582811⟩, ⟨5, 106819332811⟩, ⟨6, 47475582811⟩, ⟨0, 45278317186⟩, ⟨2, 45766598436⟩,
  ⟨5, 111702145311⟩, ⟨7, 105354489061⟩, ⟨6, 47475582811⟩, ⟨1, 60903317186⟩, ⟨5, 71946285936⟩, ⟨6, 37954098436⟩,
  ⟨6, 54555660936⟩, ⟨8, 47231442186⟩, ⟨0, 38198239061⟩, ⟨1, 44057614061⟩, ⟨6, 54555660936⟩, ⟨8, 39663082811⟩,
  ⟨6, 45278317186⟩, ⟨1, 33071285936⟩, ⟨2, 45766598436⟩, ⟨4, 47475582811⟩, ⟨4, 47231442186⟩, ⟨8, 44545895311⟩,
  ⟨3, 97973692186⟩, ⟨3, 53090817186⟩, ⟨5, 108040035936⟩, ⟨4, 45522457811⟩, ⟨6, 45278317186⟩, ⟨0, 44301754686⟩,
  ⟨4, 39174801561⟩, ⟨4, 45278317186⟩, ⟨7, 107063473436⟩, ⟨6, 53334957811⟩, ⟨2, 69741207811⟩, ⟨6, 110180660936⟩,
  ⟨7, 68772457811⟩, ⟨8, 45278317186⟩, ⟨8, 44545895311⟩, ⟨0, 45522457811⟩, ⟨1, 52358395311⟩, ⟨5, 102180660936⟩,
  ⟨8, 47475582811⟩, ⟨6, 53334957811⟩, ⟨2, 82836910936⟩, ⟨4, 54555660936⟩, ⟨5, 108040035936⟩, ⟨4, 45522457811⟩,
  ⟨8, 45522457811⟩, ⟨3, 58217770311⟩, ⟨1, 45278317186⟩, ⟨4, 45278317186⟩, ⟨6, 39418942186⟩, ⟨8, 47231442186⟩,
  ⟨0, 45766598436⟩, ⟨3, 44545895311⟩, ⟨6, 54555660936⟩, ⟨7, 107063473436⟩, ⟨8, 47231442186⟩, ⟨5, 84145492186⟩,
  ⟨3, 53334957811⟩, ⟨6, 54799801561⟩, ⟨7, 105598629686⟩, ⟨6, 44301754686⟩, ⟨4, 79418942186⟩, ⟨5, 68762692186⟩,
  ⟨7, 100510739061⟩, ⟨4, 46987301561⟩, ⟨8, 46987301561⟩, ⟨1, 36733395311⟩, ⟨5, 69749020311⟩, ⟨7, 99290035936⟩,
  ⟨8, 47475582811⟩, ⟨6, 44301754686⟩, ⟨2, 53334957811⟩, ⟨1, 39418942186⟩, ⟨6, 43081051561⟩, ⟨7, 106819332811⟩,
  ⟨6, 53090817186⟩, ⟨3, 38198239061⟩, ⟨3, 52114254686⟩, ⟨5, 105354489061⟩, ⟨6, 38198239061⟩, ⟨8, 45522457811⟩,
  ⟨3, 53579098436⟩, ⟨4, 44057614061⟩, ⟨4, 53090817186⟩, ⟨6, 53579098436⟩, ⟨6, 53090817186⟩, ⟨1, 59682614061⟩,
  ⟨7, 71946285936⟩, ⟨4, 44301754686⟩, ⟨4, 46987301561⟩, ⟨8, 45522457811⟩, ⟨2, 39663082811⟩, ⟨1, 53334957811⟩,
  ⟨6, 43081051561⟩, ⟨4, 45766598436⟩, ⟨6, 53334957811⟩, ⟨4, 79418942186⟩, ⟨8, 50122067186⟩, ⟨5, 107063473436⟩,
  ⟨6, 53579098436⟩, ⟨8, 45766598436⟩, ⟨1, 33315426561⟩, ⟨1, 44301754686⟩, ⟨6, 54311520311⟩, ⟨8, 45278317186⟩,
  ⟨8, 46987301561⟩, ⟨3, 52358395311⟩, ⟨3, 45522457811⟩, ⟨5, 101936520311⟩, ⟨7, 105598629686⟩, ⟨6, 44545895311⟩,
  ⟨5, 79670895311⟩, ⟨3, 53090817186⟩, ⟨4, 44301754686⟩, ⟨4, 45766598436⟩, ⟨8, 46987301561⟩, ⟨1, 54799801561⟩,
  ⟨4, 44057614061⟩, ⟨5, 107063473436⟩, ⟨6, 54555660936⟩, ⟨6, 44545895311⟩, ⟨2, 44301754686⟩, ⟨5, 41184567186⟩,
  ⟨6, 48696285936⟩, ⟨8, 45278317186⟩, ⟨6, 52114254686⟩, ⟨1, 42836910936⟩, ⟨6, 59194332811⟩, ⟨8, 52358395311⟩,
  ⟨7, 106819332811⟩, ⟨6, 47231442186⟩, ⟨2, 44301754686⟩, ⟨1, 52114254686⟩, ⟨4, 53334957811⟩, ⟨6, 44057614061⟩,
  ⟨8, 45766598436⟩, ⟨3, 45278317186⟩, ⟨4, 53579098436⟩, ⟨7, 108040035936⟩, ⟨8, 44301754686⟩, ⟨6, 47231442186⟩,
  ⟨6, 48901364061⟩, ⟨1, 45522457811⟩, ⟨6, 48696285936⟩, ⟨7, 106819332811⟩, ⟨6, 53090817186⟩, ⟨7, 79670895311⟩,
  ⟨3, 51870114061⟩, ⟨5, 105598629686⟩, ⟨8, 53090817186⟩, ⟨8, 45766598436⟩, ⟨5, 47522457811⟩, ⟨5, 68772457811⟩,
  ⟨7, 69016598436⟩, ⟨6, 44057614061⟩, ⟨6, 45522457811⟩, ⟨1, 37954098436⟩, ⟨1, 51870114061⟩, ⟨7, 105354489061⟩,
  ⟨6, 48452145311⟩, ⟨6, 45522457811⟩, ⟨2, 45522457811⟩, ⟨4, 48452145311⟩, ⟨4, 52114254686⟩, ⟨8, 53334957811⟩,
  ⟨6, 51870114061⟩, ⟨3, 53334957811⟩, ⟨5, 108040035936⟩, ⟨6, 53579098436⟩, ⟨6, 48452145311⟩, ⟨6, 46987301561⟩,
  ⟨1, 59438473436⟩, ⟨1, 45766598436⟩, ⟨7, 107063473436⟩, ⟨6, 53579098436⟩, ⟨6, 46987301561⟩, ⟨2, 45522457811⟩,
  ⟨3, 45766598436⟩, ⟨5, 106819332811⟩, ⟨8, 44301754686⟩, ⟨6, 45766598436⟩, ⟨8, 79418942186⟩, ⟨4, 52358395311⟩,
  ⟨8, 47475582811⟩, ⟨6, 53334957811⟩, ⟨6, 45766598436⟩, ⟨4, 53579098436⟩, ⟨5, 68772457811⟩, ⟨4, 44545895311⟩,
  ⟨8, 44301754686⟩, ⟨1, 39174801561⟩, ⟨6, 59438473436⟩, ⟨6, 39174801561⟩, ⟨6, 39418942186⟩, ⟨3, 44301754686⟩,
  ⟨4, 38442379686⟩, ⟨8, 53090817186⟩, ⟨6, 52358395311⟩
]

theorem rankFourParentCertificates_length : rankFourParentCertificates.length = 207 := by
  rfl

theorem rankFourParentCertificates_valid :
    List.Forall₂ (fun node certificate => certificate.IsValid node)
      ternaryEscalatorCertificates rankFourParentCertificates := by
  set_option maxRecDepth 10000 in
    decide

theorem RankFourParentCertificate.represents_parent
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) {m : ℤ}
    (hrep : Represents (ternaryEscalatorForm certificate.parentIndex) m) :
    Represents node.quaternaryForm m := by
  apply represents_of_gram
  rw [hvalid.1]
  exact hrep

theorem RankFourParentCertificate.represents_truant
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) :
    Represents node.quaternaryForm (ternaryEscalatorTruant certificate.parentIndex : ℤ) :=
  ⟨certificate.truantVector, hvalid.2.1⟩

theorem RankFourParentCertificate.basisWithTruant_isUnit
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) : IsUnit certificate.basisWithTruant := by
  rw [Matrix.isUnit_iff_isUnit_det, hvalid.2.2]
  exact isUnit_one

theorem RankFourParentCertificate.basisWithTruant_surjective
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) :
    Function.Surjective certificate.basisWithTruant.mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (certificate.basisWithTruant_isUnit hvalid)

structure ExceptionalQuaternaryCertificate where
  form : Matrix (Fin 4) (Fin 4) ℤ
  exception : ℕ
  deriving DecidableEq

def exceptionalQuaternaryCertificates : List ExceptionalQuaternaryCertificate :=
  [ ⟨!![1, 0, 0, 0; 0, 2, 0, 1; 0, 0, 3, 0; 0, 1, 0, 4], 10⟩,
    ⟨!![1, 0, 0, 0; 0, 2, 1, 0; 0, 1, 4, 1; 0, 0, 1, 5], 10⟩,
    ⟨!![1, 0, 0, 0; 0, 2, 1, 0; 0, 1, 5, 1; 0, 0, 1, 5], 15⟩,
    ⟨!![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 5, 0; 0, 0, 0, 5], 15⟩,
    ⟨!![1, 0, 0, 0; 0, 2, 0, 1; 0, 0, 5, 2; 0, 1, 2, 8], 15⟩,
    ⟨!![1, 0, 0, 0; 0, 2, 0, 1; 0, 0, 5, 1; 0, 1, 1, 9], 15⟩ ]

def exceptionalRepresentationVector (code : ℕ) : Fin 4 → ℤ :=
  fun i => (code / 7 ^ i.val % 7 : ℤ) - 3

def ExceptionalQuaternaryCertificate.HasInitialRepresentations
    (certificate : ExceptionalQuaternaryCertificate) (codes : List ℕ) : Prop :=
  List.Forall₂
    (fun m code => evalQ certificate.form (exceptionalRepresentationVector code) = (m + 1 : ℕ))
    (List.range (certificate.exception - 1)) codes

instance instDecidableExceptionalQuaternaryCertificateCodesRepresent
    (certificate : ExceptionalQuaternaryCertificate) (codes : List ℕ) :
    Decidable (certificate.HasInitialRepresentations codes) := by
  unfold ExceptionalQuaternaryCertificate.HasInitialRepresentations
  infer_instance

def exceptionalInitialRepresentationCodes : List (List ℕ) :=
  [ [1199, 1193, 1192, 1198, 1535, 1191, 1149, 1534, 1197],
    [1199, 1193, 1192, 1198, 1241, 1191, 850, 1240, 1197],
    [1199, 1193, 1192, 1198, 1242, 1191, 850, 849, 1197, 1234, 1190, 1184, 1233, 1239],
    [1199, 1193, 1192, 1198, 1151, 1191, 1144, 1143, 1197, 808, 1190, 1184, 800, 1148],
    [1199, 1193, 1192, 1198, 1151, 1191, 1144, 1143, 1197, 1486, 1190, 1184, 1485, 1148],
    [1199, 1193, 1192, 1198, 1151, 1191, 1144, 1143, 1197, 1535, 1190, 1184, 1534, 1148] ]

theorem exceptionalInitialRepresentationCodes_valid :
    List.Forall₂ (fun certificate codes => certificate.HasInitialRepresentations codes)
      exceptionalQuaternaryCertificates exceptionalInitialRepresentationCodes := by
  decide

theorem ExceptionalQuaternaryCertificate.represents_of_lt_exception
    {certificate : ExceptionalQuaternaryCertificate} {codes : List ℕ}
    (hvalid : certificate.HasInitialRepresentations codes) {m : ℕ}
    (hmpos : 0 < m) (hm : m < certificate.exception) :
    Represents certificate.form (m : ℤ) := by
  have hindex : m - 1 < (List.range (certificate.exception - 1)).length := by
    simp only [List.length_range]
    omega
  have hcode : m - 1 < codes.length := by
    rw [← hvalid.length_eq]
    exact hindex
  have heval := hvalid.get hindex hcode
  refine ⟨exceptionalRepresentationVector (codes.get ⟨m - 1, hcode⟩), ?_⟩
  simpa [Nat.sub_add_cancel hmpos] using heval

theorem exceptionalQuaternaryCertificates_nodup :
    exceptionalQuaternaryCertificates.Nodup := by
  decide

theorem exceptionalQuaternaryCertificates_length :
    exceptionalQuaternaryCertificates.length = 6 := by
  rfl

theorem exceptionalQuaternaryCertificates_exceptions :
    exceptionalQuaternaryCertificates.map (·.exception) = [10, 10, 15, 15, 15, 15] := by
  rfl

def exceptionalTernaryCertificates : List TernaryEscalatorCertificate :=
  [ ⟨21, 2, 3, 4, 0, 2, 0⟩,
    ⟨33, 2, 4, 5, 2, 0, 2⟩,
    ⟨43, 2, 5, 5, 2, 0, 2⟩,
    ⟨50, 2, 5, 5, 0, 0, 0⟩,
    ⟨67, 2, 5, 8, 4, 2, 0⟩,
    ⟨83, 2, 5, 9, 2, 2, 0⟩ ]

theorem exceptionalTernaryCertificates_nodup : exceptionalTernaryCertificates.Nodup := by
  decide

theorem exceptionalTernaryCertificates_length : exceptionalTernaryCertificates.length = 6 := by
  rfl

theorem exceptionalTernaryCertificates_mem :
    exceptionalTernaryCertificates.Forall (· ∈ ternaryEscalatorCertificates) := by
  set_option maxRecDepth 10000 in
    decide

theorem exceptionalTernaryCertificates_forms :
    exceptionalTernaryCertificates.map (·.quaternaryForm) =
      exceptionalQuaternaryCertificates.map (·.form) := by
  decide

def nonexceptionalTernaryCertificates : List TernaryEscalatorCertificate :=
  ternaryEscalatorCertificates.filter (· ∉ exceptionalTernaryCertificates)

theorem nonexceptionalTernaryCertificates_length :
    nonexceptionalTernaryCertificates.length = 201 := by
  set_option maxRecDepth 10000 in
    decide

end Submission.Escalator
