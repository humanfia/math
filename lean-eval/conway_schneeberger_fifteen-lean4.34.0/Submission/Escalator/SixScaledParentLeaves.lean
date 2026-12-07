import Submission.Escalator.OddParentLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers
open GeometryOfNumbers

theorem squarefree_six_mul_three_square_exception_mod_sixteen {m : ℕ}
    (hsquarefree : Squarefree m) (hexception : is_three_square_exception (6 * m)) :
    m % 16 = 10 := by
  obtain ⟨a, k, heq⟩ := hexception
  cases a with
  | zero => omega
  | succ a =>
      cases a with
      | zero =>
          norm_num [pow_succ] at heq
          have hmod := Nat.mod_add_div m 16
          omega
      | succ a =>
          exfalso
          rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
          apply hsquarefree 2 Nat.prime_two
          have heq' : 6 * m = 16 * 4 ^ a * (8 * k + 7) := by
            calc
              6 * m = 4 ^ (Nat.succ (Nat.succ a)) * (8 * k + 7) := heq
              _ = 16 * 4 ^ a * (8 * k + 7) := by
                simp [pow_succ]
                ring
          have hcancel : 3 * m = 8 * (4 ^ a * (8 * k + 7)) := by
            apply Nat.mul_left_cancel (by norm_num : 0 < 2)
            calc
              2 * (3 * m) = 6 * m := by ring
              _ = 16 * 4 ^ a * (8 * k + 7) := heq'
              _ = 2 * (8 * (4 ^ a * (8 * k + 7))) := by ring
          have hdiv : 8 ∣ 3 * m := by
            refine ⟨4 ^ a * (8 * k + 7), ?_⟩
            exact hcancel
          obtain ⟨q, hq⟩ :=
            (show Nat.Coprime 8 3 by norm_num).dvd_of_dvd_mul_left hdiv
          exact ⟨2 * q, by omega⟩

theorem not_six_mul_three_square_exception_of_mod_sixteen {m : ℕ}
    (hzero : m % 16 ≠ 0) (height : m % 16 ≠ 8) (hten : m % 16 ≠ 10) :
    ¬ is_three_square_exception (6 * m) := by
  rintro ⟨a, k, heq⟩
  cases a with
  | zero => omega
  | succ a =>
      cases a with
      | zero =>
          apply hten
          norm_num [pow_succ] at heq
          have hmod := Nat.mod_add_div m 16
          omega
      | succ a =>
          cases a with
          | zero =>
              apply height
              norm_num [pow_succ] at heq
              have hmod := Nat.mod_add_div m 16
              omega
          | succ a =>
              apply hzero
              have heq' : 6 * m = 64 * 4 ^ a * (8 * k + 7) := by
                calc
                  6 * m = 4 ^ (Nat.succ (Nat.succ (Nat.succ a))) *
                      (8 * k + 7) := heq
                  _ = 64 * 4 ^ a * (8 * k + 7) := by
                    simp [pow_succ]
                    ring
              have hcancel : 3 * m = 32 * (4 ^ a * (8 * k + 7)) := by
                apply Nat.mul_left_cancel (by norm_num : 0 < 2)
                calc
                  2 * (3 * m) = 6 * m := by ring
                  _ = 64 * 4 ^ a * (8 * k + 7) := heq'
                  _ = 2 * (32 * (4 ^ a * (8 * k + 7))) := by ring
              have hdiv : 32 ∣ 3 * m := by
                refine ⟨4 ^ a * (8 * k + 7), ?_⟩
                exact hcancel
              have hmdiv : 32 ∣ m :=
                (show Nat.Coprime 32 3 by norm_num).dvd_of_dvd_mul_left hdiv
              exact Nat.dvd_iff_mod_eq_zero.mp
                (dvd_trans (by norm_num : 16 ∣ 32) hmdiv)

structure SixScaledCertificate where
  node : TernaryEscalatorCertificate
  basisCode : ℕ
  orthogonalCode : ℕ
  complement : ℕ
  subtractor : ℕ
  smallCodes : List ℕ
  deriving Repr

def SixScaledCertificate.bound (certificate : SixScaledCertificate) : ℕ :=
  certificate.complement * certificate.subtractor ^ 2

def SixScaledCertificate.smallValues (certificate : SixScaledCertificate) : List ℕ :=
  (List.range (certificate.bound + 1)).filter (fun m => m % 16 = 10)

def SixScaledCertificate.AvoidsExceptions (certificate : SixScaledCertificate) : Prop :=
  let residue := (10 + 16 - certificate.bound % 16) % 16
  residue ≠ 0 ∧ residue ≠ 8 ∧ residue ≠ 10

instance instDecidableSixScaledCertificateAvoidsExceptions
    (certificate : SixScaledCertificate) : Decidable certificate.AvoidsExceptions := by
  unfold SixScaledCertificate.AvoidsExceptions
  infer_instance

def SixScaledCertificate.IsValid (certificate : SixScaledCertificate) : Prop :=
  certificate.node ∈ nonexceptionalTernaryCertificates ∧
    gram certificate.node.quaternaryForm
      (easyCombinedBasis certificate.basisCode certificate.orthogonalCode) =
        oddParentExtendedForm certificate.complement ∧
    List.Forall₂
      (fun (m : ℕ) code =>
        evalQ certificate.node.quaternaryForm (easyRepresentationVector code) = (m : ℤ))
      certificate.smallValues certificate.smallCodes ∧
    certificate.AvoidsExceptions

instance instDecidableSixScaledCertificateIsValid
    (certificate : SixScaledCertificate) : Decidable certificate.IsValid := by
  unfold SixScaledCertificate.IsValid
  infer_instance

theorem SixScaledCertificate.represents_parent
    (certificate : SixScaledCertificate) (hvalid : certificate.IsValid) {m : ℕ}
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

theorem SixScaledCertificate.represents_of_subtract
    (certificate : SixScaledCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hlt : certificate.bound < m)
    (hrep : Represents oneTwoThreeTernaryForm (m - certificate.bound : ℕ)) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have heta : ![x 0, x 1, x 2] = x := by
    funext i
    fin_cases i <;> rfl
  have hextended : Represents (oddParentExtendedForm certificate.complement) (m : ℤ) := by
    refine ⟨![x 0, x 1, x 2, certificate.subtractor], ?_⟩
    rw [evalQ_oddParentExtendedForm]
    simp
    rw [heta, hx]
    exact_mod_cast Nat.sub_add_cancel hlt.le
  rw [← hvalid.2.1] at hextended
  exact represents_of_gram hextended

theorem SixScaledCertificate.represents_small
    (certificate : SixScaledCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hmle : m ≤ certificate.bound) (hbad : m % 16 = 10) :
    Represents certificate.node.quaternaryForm (m : ℤ) := by
  have hmem : m ∈ certificate.smallValues := by
    unfold SixScaledCertificate.smallValues
    simp only [List.mem_filter, List.mem_range]
    exact ⟨by omega, decide_eq_true hbad⟩
  obtain ⟨code, hcode⟩ := exists_right_of_forall₂ hvalid.2.2.1 hmem
  exact ⟨easyRepresentationVector code, hcode⟩

theorem SixScaledCertificate.not_exception_subtract
    (certificate : SixScaledCertificate) (havoid : certificate.AvoidsExceptions)
    (m : ℕ) (hbad : m % 16 = 10) (hlt : certificate.bound < m) :
    ¬ is_three_square_exception (6 * (m - certificate.bound)) := by
  apply not_six_mul_three_square_exception_of_mod_sixteen <;>
    simp only [SixScaledCertificate.AvoidsExceptions] at havoid
  all_goals omega

theorem SixScaledCertificate.universal
    (certificate : SixScaledCertificate) (hvalid : certificate.IsValid) :
    IsUniversal certificate.node.quaternaryForm := by
  by_contra hU
  have hsquarefree := truant_squarefree hU
  have hnotParent :
      ¬ Represents oneTwoThreeTernaryForm
        (truant certificate.node.quaternaryForm hU : ℤ) := by
    intro hrep
    exact truant_not_represents hU (certificate.represents_parent hvalid hrep)
  have hexception :
      is_three_square_exception (6 * truant certificate.node.quaternaryForm hU) := by
    by_contra hnot
    exact hnotParent (oneTwoThreeTernaryForm_represents_of_not_exception _ hnot)
  have hbad : truant certificate.node.quaternaryForm hU % 16 = 10 :=
    squarefree_six_mul_three_square_exception_mod_sixteen hsquarefree hexception
  by_cases hle : truant certificate.node.quaternaryForm hU ≤ certificate.bound
  · exact truant_not_represents hU (certificate.represents_small hvalid _ hle hbad)
  · have hlt : certificate.bound < truant certificate.node.quaternaryForm hU :=
      Nat.lt_of_not_ge hle
    exact truant_not_represents hU
      (certificate.represents_of_subtract hvalid _ hlt
        (oneTwoThreeTernaryForm_represents_of_not_exception _
          (certificate.not_exception_subtract hvalid.2.2.2 _ hbad hlt)))

def sixScaledCertificates : List SixScaledCertificate :=
[
  ⟨⟨49, 2, 3, 9, 2, 2, 0⟩, 112301561, 806305, 294, 1,
    [140591359, 140591363, 136297856, 140608007, 140591367, 140608009,
     134167941, 136331144, 140574729, 140591371, 136297864, 140574731,
     142738061, 136331148, 140608015, 140641297, 140591375, 136297868]⟩,
  ⟨⟨31, 2, 3, 6, 2, 2, 0⟩, 112301561, 806305, 186, 2,
    [136314622, 136314626, 140608006, 142754695, 136314630, 136347783,
     140608010, 142754699, 134134401, 136314634, 136347787, 142787983,
     140608014, 142754703, 132020998, 144867852, 136314638, 136347791,
     142787987, 134200973, 140608018, 142754707, 136347664, 144867856,
     140541067, 136314642, 136347795, 142787991, 134200977, 134134413,
     140608022, 142754711, 136347668, 144867860, 140541071, 131987984,
     136314646, 136347799, 142787995, 134200981, 134134417, 132021010,
     140608026, 142754715, 136347672, 144867864]⟩,
  ⟨⟨33, 2, 3, 6, 0, 2, 0⟩, 112301561, 664801, 22, 1, [140591360]⟩,
  ⟨⟨51, 2, 3, 9, 0, 2, 0⟩, 112301561, 664801, 34, 2,
    [140608001, 140574590, 136281214, 140608007, 140574596, 140608009,
     140574598, 131987836]⟩,
  ⟨⟨52, 2, 3, 9, 2, 0, 0⟩, 112301561, 699682, 78, 1,
    [140591488, 140591492, 136281214, 136314758, 140591496]⟩,
  ⟨⟨36, 2, 3, 6, 0, 0, 0⟩, 112301561, 628897, 6, 1, []⟩,
  ⟨⟨7, 2, 2, 3, 2, 0, 2⟩, 73239061, 658399, 42, 2,
    [138444672, 142737921, 138444676, 142737925, 134184582, 142787979,
     138444680, 142737929, 138427781, 134184586]⟩,
  ⟨⟨55, 2, 3, 10, 2, 2, 0⟩, 112301561, 806305, 330, 2,
    [140608000, 140608004, 136281213, 140574595, 140608008, 140641290,
     142721415, 140574599, 136281221, 140608012, 140641294, 142721419,
     142787983, 140574603, 136281225, 131987714, 140608016, 140641298,
     142721423, 142787987, 134200973, 140574607, 136281229, 131987978,
     134167693, 140608020, 140641302, 142721427, 142787991, 131987722,
     134134413, 140574611, 136281233, 129807749, 134167697, 144867989,
     140608024, 140641306, 142721431, 142787995, 134200981, 134134417,
     136247695, 140574615, 136281237, 147047833, 134167701, 144867993,
     129874321, 140608028, 140641310, 142721435, 142787999, 134200985,
     134134421, 136247699, 131987990, 140574619, 136281241, 131987603,
     134167705, 144867997, 131954321, 147114401, 140608032, 140641314,
     142721439, 142788003, 134200989, 134134425, 136247703, 131987994,
     127727896, 140574623, 136281245, 140541341, 134167709, 144868001,
     134234273, 129808023, 131987867, 140608036]⟩,
  ⟨⟨39, 2, 3, 7, 0, 2, 0⟩, 112301561, 664801, 26, 2,
    [140591359, 140591363, 142721409, 136297858, 140591367, 142754697]⟩,
  ⟨⟨40, 2, 3, 7, 2, 0, 0⟩, 112301561, 699682, 60, 1,
    [140591359, 140591363, 140574723, 136314629]⟩,
  ⟨⟨57, 2, 3, 10, 0, 2, 0⟩, 112301561, 664801, 38, 1,
    [140608000, 136297984]⟩,
  ⟨⟨60, 2, 3, 10, 0, 0, 0⟩, 112301561, 628897, 10, 2,
    [136314751, 136314755]⟩,
  ⟨⟨43, 2, 3, 8, 2, 2, 0⟩, 112301561, 806305, 258, 2,
    [140591360, 136297984, 136297986, 140591366, 136297859, 140591368,
     136297861, 134134659, 136297992, 131971064, 132037765, 136297994,
     134134663, 131971201, 140591374, 136297867, 140557834, 144951185,
     140591376, 136297869, 140557836, 147081105, 134167951, 136298000,
     132037644, 136330895, 136264460, 134201235, 136298002, 136331026,
     136330897, 136264462, 134167955, 140591382, 136297875, 140557842,
     129940881, 147014549, 134201239, 140591384, 136297877, 140557844,
     131971086, 147047833, 134167959, 132037652, 136298008, 136331032,
     131971088, 136264468, 144851224, 134201243, 134134679, 136298010,
     136331034, 136330905, 136264470, 144851226, 134167963, 144951201,
     140591390, 136297883, 140557850, 147014557]⟩,
  ⟨⟨13, 2, 3, 3, 2, 2, 0⟩, 112301561, 806305, 78, 1,
    [142738049, 134151293, 134134653, 142738055, 134134657]⟩,
  ⟨⟨28, 2, 3, 5, 2, 0, 0⟩, 112301561, 699682, 42, 2,
    [136298110, 136298114, 140591494, 134134655, 136298118, 142721415,
     140591498, 134167943, 134167685, 136298122]⟩,
  ⟨⟨15, 2, 3, 3, 0, 2, 0⟩, 112301561, 664801, 10, 2,
    [136297981, 136297985]⟩,
  ⟨⟨48, 2, 3, 8, 0, 0, 0⟩, 112301561, 628897, 8, 1, []⟩
]

theorem sixScaledCertificates_valid : sixScaledCertificates.Forall (·.IsValid) := by
  set_option maxRecDepth 10000 in
    decide

def sixScaledTernaryCertificates : List TernaryEscalatorCertificate :=
  sixScaledCertificates.map (·.node)

theorem sixScaledTernaryCertificates_nodup : sixScaledTernaryCertificates.Nodup := by
  decide

theorem sixScaledTernaryCertificates_nonexceptional :
    sixScaledTernaryCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  rw [sixScaledTernaryCertificates, List.forall_map_iff]
  change sixScaledCertificates.Forall
    (fun certificate => certificate.node ∈ nonexceptionalTernaryCertificates)
  exact sixScaledCertificates_valid.imp (fun _ hvalid => hvalid.1)

theorem sixScaledTernaryCertificates_universal :
    sixScaledTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm) := by
  rw [sixScaledTernaryCertificates, List.forall_map_iff]
  change sixScaledCertificates.Forall
    (fun certificate => IsUniversal certificate.node.quaternaryForm)
  exact sixScaledCertificates_valid.imp
    (fun certificate hvalid => certificate.universal hvalid)

end Submission.Escalator
