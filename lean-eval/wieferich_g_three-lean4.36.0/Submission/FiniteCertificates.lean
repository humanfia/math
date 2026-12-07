import Submission.CertificateFramework
import Submission.CertificateChunks0
import Submission.CertificateChunks1
import Submission.CertificateChunks2
import Submission.CertificateChunks3
import Submission.CertificateChunks4
import Submission.CertificateChunks5
import Submission.CertificateChunks6
import Submission.CertificateChunks7

namespace Submission.FiniteCertificates

open Submission.ExpandedWitnessData
open Submission.OffsetReduction

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem lowEightCertificate4447 :
    LowEightRootCertificate 4447 lowEightRootsGet := by
  unfold LowEightRootCertificate
  intro c
  fin_cases c
  · exact lowCubeChunk0
  · exact lowCubeChunk1
  · exact lowCubeChunk2
  · exact lowCubeChunk3
  · exact lowCubeChunk4
  · exact lowCubeChunk5
  · exact lowCubeChunk6
  · exact lowCubeChunk7
  · exact lowCubeChunk8

private def lowExceptionalValue (e : Fin 2) : ℕ :=
  if e.val = 0 then 23 else 239

private def LowExceptionalCertificate : Prop :=
  ∀ a : Fin 39, ∀ e : Fin 2,
    nineRootsCubeSum (lowExceptionalRootsGet a.val e.val) =
      a.val ^ 3 + lowExceptionalValue e

private theorem lowExceptionalCertificate : LowExceptionalCertificate := by
  unfold LowExceptionalCertificate
  decide

theorem nineCubesBelow55569 (n : ℕ) (hn : n < 55569) :
    LeanEval.NumberTheory.IsSumOfCubes 9 n := by
  let a := Nat.findGreatest (fun c ↦ c ^ 3 ≤ n) 38
  have ha38 : a ≤ 38 := Nat.findGreatest_le 38
  have hacube : a ^ 3 ≤ n := by
    exact Nat.findGreatest_spec (P := fun c ↦ c ^ 3 ≤ n)
      (m := 0) (by omega) (by simp)
  have hnext : n < (a + 1) ^ 3 := by
    by_cases ha : a = 38
    · calc
        n < 55569 := hn
        _ < (a + 1) ^ 3 := by rw [ha]; norm_num
    · have hnot := Nat.findGreatest_is_greatest
        (P := fun c ↦ c ^ 3 ≤ n) (n := 38) (k := a + 1)
        (by omega) (by omega)
      omega
  let r := n - a ^ 3
  have hnr : a ^ 3 + r = n := by
    exact Nat.add_sub_of_le hacube
  have hrlt : r < 4447 := by
    have hexpand : (a + 1) ^ 3 = a ^ 3 + (3 * a ^ 2 + 3 * a + 1) := by
      ring
    rw [hexpand] at hnext
    have hgap : 3 * a ^ 2 + 3 * a + 1 ≤ 4447 := by
      have hasquare := Nat.pow_le_pow_left ha38 2
      norm_num at hasquare
      omega
    omega
  by_cases hr23 : r = 23
  · have ha39 : a < 39 := by omega
    have htarget : n = a ^ 3 + 23 := by omega
    have heq := lowExceptionalCertificate ⟨a, ha39⟩ (0 : Fin 2)
    dsimp [lowExceptionalValue] at heq
    let w := lowExceptionalRootsGet a 0
    change nineRootsCubeSum w = a ^ 3 + 23 at heq
    rw [htarget]
    exact ⟨nineRootsGet w, heq⟩
  by_cases hr239 : r = 239
  · have ha39 : a < 39 := by omega
    have htarget : n = a ^ 3 + 239 := by omega
    have heq := lowExceptionalCertificate ⟨a, ha39⟩ (1 : Fin 2)
    dsimp [lowExceptionalValue] at heq
    let w := lowExceptionalRootsGet a 1
    change nineRootsCubeSum w = a ^ 3 + 239 at heq
    rw [htarget]
    exact ⟨nineRootsGet w, heq⟩
  · have h8 := eightCubesBelow_of_root_certificate
      4447 lowEightRootsGet lowEightCertificate4447
      r hrlt hr23 hr239
    have h9 := Submission.Helpers.cons_cube a h8
    simpa only [hnr] using h9

private theorem halfCubeCertificate18 :
    HalfRootCertificate 18 halfRoots18Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk18_0

theorem halfCubeCover18 : HasHalfCubeCover 18 := by
  exact hasHalfCubeCover_of_root_certificate 18 halfRoots18Get halfCubeCertificate18

private theorem halfCubeCertificate20 :
    HalfRootCertificate 20 halfRoots20Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk20_0

theorem halfCubeCover20 : HasHalfCubeCover 20 := by
  exact hasHalfCubeCover_of_root_certificate 20 halfRoots20Get halfCubeCertificate20

private theorem halfCubeCertificate21 :
    HalfRootCertificate 21 halfRoots21Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk21_0

theorem halfCubeCover21 : HasHalfCubeCover 21 := by
  exact hasHalfCubeCover_of_root_certificate 21 halfRoots21Get halfCubeCertificate21

private theorem halfCubeCertificate23 :
    HalfRootCertificate 23 halfRoots23Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk23_0

theorem halfCubeCover23 : HasHalfCubeCover 23 := by
  exact hasHalfCubeCover_of_root_certificate 23 halfRoots23Get halfCubeCertificate23

private theorem halfCubeCertificate24 :
    HalfRootCertificate 24 halfRoots24Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk24_0

theorem halfCubeCover24 : HasHalfCubeCover 24 := by
  exact hasHalfCubeCover_of_root_certificate 24 halfRoots24Get halfCubeCertificate24

private theorem halfCubeCertificate26 :
    HalfRootCertificate 26 halfRoots26Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk26_0

theorem halfCubeCover26 : HasHalfCubeCover 26 := by
  exact hasHalfCubeCover_of_root_certificate 26 halfRoots26Get halfCubeCertificate26

private theorem halfCubeCertificate27 :
    HalfRootCertificate 27 halfRoots27Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk27_0

theorem halfCubeCover27 : HasHalfCubeCover 27 := by
  exact hasHalfCubeCover_of_root_certificate 27 halfRoots27Get halfCubeCertificate27

private theorem halfCubeCertificate29 :
    HalfRootCertificate 29 halfRoots29Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk29_0

theorem halfCubeCover29 : HasHalfCubeCover 29 := by
  exact hasHalfCubeCover_of_root_certificate 29 halfRoots29Get halfCubeCertificate29

private theorem halfCubeCertificate32 :
    HalfRootCertificate 32 halfRoots32Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk32_0

theorem halfCubeCover32 : HasHalfCubeCover 32 := by
  exact hasHalfCubeCover_of_root_certificate 32 halfRoots32Get halfCubeCertificate32

private theorem halfCubeCertificate35 :
    HalfRootCertificate 35 halfRoots35Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk35_0

theorem halfCubeCover35 : HasHalfCubeCover 35 := by
  exact hasHalfCubeCover_of_root_certificate 35 halfRoots35Get halfCubeCertificate35

private theorem halfCubeCertificate38 :
    HalfRootCertificate 38 halfRoots38Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk38_0

theorem halfCubeCover38 : HasHalfCubeCover 38 := by
  exact hasHalfCubeCover_of_root_certificate 38 halfRoots38Get halfCubeCertificate38

private theorem halfCubeCertificate42 :
    HalfRootCertificate 42 halfRoots42Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk42_0

theorem halfCubeCover42 : HasHalfCubeCover 42 := by
  exact hasHalfCubeCover_of_root_certificate 42 halfRoots42Get halfCubeCertificate42

private theorem halfCubeCertificate45 :
    HalfRootCertificate 45 halfRoots45Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk45_0
  · exact halfCubeChunk45_1

theorem halfCubeCover45 : HasHalfCubeCover 45 := by
  exact hasHalfCubeCover_of_root_certificate 45 halfRoots45Get halfCubeCertificate45

private theorem halfCubeCertificate48 :
    HalfRootCertificate 48 halfRoots48Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk48_0
  · exact halfCubeChunk48_1

theorem halfCubeCover48 : HasHalfCubeCover 48 := by
  exact hasHalfCubeCover_of_root_certificate 48 halfRoots48Get halfCubeCertificate48

private theorem halfCubeCertificate53 :
    HalfRootCertificate 53 halfRoots53Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk53_0
  · exact halfCubeChunk53_1

theorem halfCubeCover53 : HasHalfCubeCover 53 := by
  exact hasHalfCubeCover_of_root_certificate 53 halfRoots53Get halfCubeCertificate53

private theorem halfCubeCertificate57 :
    HalfRootCertificate 57 halfRoots57Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk57_0
  · exact halfCubeChunk57_1

theorem halfCubeCover57 : HasHalfCubeCover 57 := by
  exact hasHalfCubeCover_of_root_certificate 57 halfRoots57Get halfCubeCertificate57

private theorem halfCubeCertificate62 :
    HalfRootCertificate 62 halfRoots62Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk62_0
  · exact halfCubeChunk62_1

theorem halfCubeCover62 : HasHalfCubeCover 62 := by
  exact hasHalfCubeCover_of_root_certificate 62 halfRoots62Get halfCubeCertificate62

private theorem halfCubeCertificate68 :
    HalfRootCertificate 68 halfRoots68Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk68_0
  · exact halfCubeChunk68_1

theorem halfCubeCover68 : HasHalfCubeCover 68 := by
  exact hasHalfCubeCover_of_root_certificate 68 halfRoots68Get halfCubeCertificate68

private theorem halfCubeCertificate75 :
    HalfRootCertificate 75 halfRoots75Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk75_0
  · exact halfCubeChunk75_1

theorem halfCubeCover75 : HasHalfCubeCover 75 := by
  exact hasHalfCubeCover_of_root_certificate 75 halfRoots75Get halfCubeCertificate75

private theorem halfCubeCertificate81 :
    HalfRootCertificate 81 halfRoots81Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk81_0
  · exact halfCubeChunk81_1

theorem halfCubeCover81 : HasHalfCubeCover 81 := by
  exact hasHalfCubeCover_of_root_certificate 81 halfRoots81Get halfCubeCertificate81

private theorem halfCubeCertificate89 :
    HalfRootCertificate 89 halfRoots89Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk89_0
  · exact halfCubeChunk89_1
  · exact halfCubeChunk89_2

theorem halfCubeCover89 : HasHalfCubeCover 89 := by
  exact hasHalfCubeCover_of_root_certificate 89 halfRoots89Get halfCubeCertificate89

private theorem halfCubeCertificate98 :
    HalfRootCertificate 98 halfRoots98Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk98_0
  · exact halfCubeChunk98_1
  · exact halfCubeChunk98_2

theorem halfCubeCover98 : HasHalfCubeCover 98 := by
  exact hasHalfCubeCover_of_root_certificate 98 halfRoots98Get halfCubeCertificate98

private theorem halfCubeCertificate108 :
    HalfRootCertificate 108 halfRoots108Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk108_0
  · exact halfCubeChunk108_1
  · exact halfCubeChunk108_2

theorem halfCubeCover108 : HasHalfCubeCover 108 := by
  exact hasHalfCubeCover_of_root_certificate 108 halfRoots108Get halfCubeCertificate108

private theorem halfCubeCertificate119 :
    HalfRootCertificate 119 halfRoots119Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk119_0
  · exact halfCubeChunk119_1
  · exact halfCubeChunk119_2

theorem halfCubeCover119 : HasHalfCubeCover 119 := by
  exact hasHalfCubeCover_of_root_certificate 119 halfRoots119Get halfCubeCertificate119

private theorem halfCubeCertificate131 :
    HalfRootCertificate 131 halfRoots131Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk131_0
  · exact halfCubeChunk131_1
  · exact halfCubeChunk131_2
  · exact halfCubeChunk131_3

theorem halfCubeCover131 : HasHalfCubeCover 131 := by
  exact hasHalfCubeCover_of_root_certificate 131 halfRoots131Get halfCubeCertificate131

private theorem halfCubeCertificate144 :
    HalfRootCertificate 144 halfRoots144Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk144_0
  · exact halfCubeChunk144_1
  · exact halfCubeChunk144_2
  · exact halfCubeChunk144_3

theorem halfCubeCover144 : HasHalfCubeCover 144 := by
  exact hasHalfCubeCover_of_root_certificate 144 halfRoots144Get halfCubeCertificate144

private theorem halfCubeCertificate158 :
    HalfRootCertificate 158 halfRoots158Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk158_0
  · exact halfCubeChunk158_1
  · exact halfCubeChunk158_2
  · exact halfCubeChunk158_3

theorem halfCubeCover158 : HasHalfCubeCover 158 := by
  exact hasHalfCubeCover_of_root_certificate 158 halfRoots158Get halfCubeCertificate158

private theorem halfCubeCertificate174 :
    HalfRootCertificate 174 halfRoots174Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk174_0
  · exact halfCubeChunk174_1
  · exact halfCubeChunk174_2
  · exact halfCubeChunk174_3
  · exact halfCubeChunk174_4

theorem halfCubeCover174 : HasHalfCubeCover 174 := by
  exact hasHalfCubeCover_of_root_certificate 174 halfRoots174Get halfCubeCertificate174

private theorem halfCubeCertificate191 :
    HalfRootCertificate 191 halfRoots191Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk191_0
  · exact halfCubeChunk191_1
  · exact halfCubeChunk191_2
  · exact halfCubeChunk191_3
  · exact halfCubeChunk191_4

theorem halfCubeCover191 : HasHalfCubeCover 191 := by
  exact hasHalfCubeCover_of_root_certificate 191 halfRoots191Get halfCubeCertificate191

private theorem halfCubeCertificate210 :
    HalfRootCertificate 210 halfRoots210Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk210_0
  · exact halfCubeChunk210_1
  · exact halfCubeChunk210_2
  · exact halfCubeChunk210_3
  · exact halfCubeChunk210_4

theorem halfCubeCover210 : HasHalfCubeCover 210 := by
  exact hasHalfCubeCover_of_root_certificate 210 halfRoots210Get halfCubeCertificate210

private theorem halfCubeCertificate231 :
    HalfRootCertificate 231 halfRoots231Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk231_0
  · exact halfCubeChunk231_1
  · exact halfCubeChunk231_2
  · exact halfCubeChunk231_3
  · exact halfCubeChunk231_4
  · exact halfCubeChunk231_5

theorem halfCubeCover231 : HasHalfCubeCover 231 := by
  exact hasHalfCubeCover_of_root_certificate 231 halfRoots231Get halfCubeCertificate231

private theorem halfCubeCertificate254 :
    HalfRootCertificate 254 halfRoots254Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk254_0
  · exact halfCubeChunk254_1
  · exact halfCubeChunk254_2
  · exact halfCubeChunk254_3
  · exact halfCubeChunk254_4
  · exact halfCubeChunk254_5

theorem halfCubeCover254 : HasHalfCubeCover 254 := by
  exact hasHalfCubeCover_of_root_certificate 254 halfRoots254Get halfCubeCertificate254

private theorem halfCubeCertificate279 :
    HalfRootCertificate 279 halfRoots279Get := by
  dsimp only [HalfRootCertificate]
  intro c
  fin_cases c
  · exact halfCubeChunk279_0
  · exact halfCubeChunk279_1
  · exact halfCubeChunk279_2
  · exact halfCubeChunk279_3
  · exact halfCubeChunk279_4
  · exact halfCubeChunk279_5
  · exact halfCubeChunk279_6

theorem halfCubeCover279 : HasHalfCubeCover 279 := by
  exact hasHalfCubeCover_of_root_certificate 279 halfRoots279Get halfCubeCertificate279

end Submission.FiniteCertificates
