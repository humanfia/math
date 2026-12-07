import Submission.Degree41State

set_option warningAsError false

noncomputable section

open Complex Function MatrixGroups UpperHalfPlane

namespace Degree41Analytic

def finScaleEven (m : Fin 24) : Fin 24 :=
  ⟨(17 * m) % 24, Nat.mod_lt _ (by norm_num)⟩

def finScaleOdd (m : Fin 24) : Fin 24 :=
  ⟨(17 * m + 20) % 24, Nat.mod_lt _ (by norm_num)⟩

def scaledState : WeberState → WeberState
  | (.f, m) => (.f, finScaleEven m)
  | (.f1, m) => (.f1, finScaleOdd m)
  | (.f2, m) => (.f2, finScaleOdd m)

theorem scaledState_tNext (s : WeberState) :
    scaledState (tNext s) = (tNext^[41]) (scaledState s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel

theorem scaledState_sNext (s : WeberState) :
    scaledState (sNext s) = sNext (scaledState s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> rfl

abbrev RootRep := Option (Fin 41)

def repArg : RootRep → ℍ → ℂ
  | some nu, z => ((z : ℂ) + 48 * (nu : Nat)) / 41
  | none, z => 41 * (z : ℂ)

lemma repArg_mem (r : RootRep) (z : ℍ) : repArg r z ∈ upperHalfPlaneSet := by
  cases r with
  | none =>
      simp [repArg]
      positivity
  | some nu =>
      simp [repArg]
      positivity

def repPoint (r : RootRep) (z : ℍ) : ℍ := ⟨repArg r z, repArg_mem r z⟩

@[simp] lemma coe_repPoint (r : RootRep) (z : ℍ) :
    (repPoint r z : ℂ) = repArg r z := rfl

def repT : RootRep → RootRep
  | some nu => some ⟨(nu + 6) % 41, Nat.mod_lt _ (by norm_num)⟩
  | none => none

def tCorrection (nu : Fin 41) : Nat := if (nu : Nat) < 35 then 48 else 0

theorem tCorrection_iterate (nu : Fin 41) (s : WeberState) :
    (tNext^[tCorrection nu]) s = s := by
  fin_cases nu <;> simp [tCorrection, tNext_iterate_48]

lemma coe_T_pow_smul (n : Nat) (z : ℍ) :
    (((ModularGroup.T ^ n) • z : ℍ) : ℂ) = (z : ℂ) + n := by
  simpa [zpow_natCast] using
    (ModularGroup.coe_T_zpow_smul_eq z (n := (n : Int)))

theorem repPoint_T_corrected (nu : Fin 41) (z : ℍ) :
    (ModularGroup.T ^ tCorrection nu) •
        repPoint (some nu) (ModularGroup.T • z) =
      (ModularGroup.T ^ 41) • repPoint (repT (some nu)) z := by
  apply UpperHalfPlane.ext
  rw [coe_T_pow_smul, coe_T_pow_smul]
  simp only [coe_repPoint, repArg, repT, UpperHalfPlane.modular_T_smul,
    UpperHalfPlane.coe_vadd]
  fin_cases nu <;> norm_num [tCorrection] <;> ring

theorem repPoint_T_infinity (z : ℍ) :
    repPoint none (ModularGroup.T • z) =
      (ModularGroup.T ^ 41) • repPoint none z := by
  apply UpperHalfPlane.ext
  rw [coe_T_pow_smul]
  simp only [coe_repPoint, repArg, UpperHalfPlane.modular_T_smul,
    UpperHalfPlane.coe_vadd]
  norm_num
  ring

def rootValue (s : WeberState) (r : RootRep) (z : ℍ) : ℂ :=
  stateValue (scaledState s) (repPoint r z)

theorem rootValue_T (s : WeberState) (r : RootRep) (z : ℍ) :
    rootValue s r (ModularGroup.T • z) = rootValue (tNext s) (repT r) z := by
  cases r with
  | none =>
      simp only [rootValue, repT]
      rw [repPoint_T_infinity, stateValue_T_iter, ← scaledState_tNext]
  | some nu =>
      simp only [rootValue]
      have hperiod := stateValue_T_iter (tCorrection nu) (scaledState s)
        (repPoint (some nu) (ModularGroup.T • z))
      rw [tCorrection_iterate] at hperiod
      calc
        stateValue (scaledState s) (repPoint (some nu) (ModularGroup.T • z)) =
            stateValue (scaledState s)
              ((ModularGroup.T ^ tCorrection nu) •
                repPoint (some nu) (ModularGroup.T • z)) := hperiod.symm
        _ = stateValue (scaledState s)
              ((ModularGroup.T ^ 41) • repPoint (repT (some nu)) z) := by
                rw [repPoint_T_corrected]
        _ = stateValue ((tNext^[41]) (scaledState s))
              (repPoint (repT (some nu)) z) := stateValue_T_iter 41 _ _
        _ = stateValue (scaledState (tNext s))
              (repPoint (repT (some nu)) z) := by rw [scaledState_tNext]

theorem rootRep_card : Fintype.card RootRep = 42 := by
  decide +kernel

def sPartnerData : Array Nat := #[0,5,23,29,32,1,35,30,16,37,21,34,38,13,15,14,8,22,39,24,31,10,17,2,19,33,27,26,28,3,7,20,4,25,11,6,40,9,12,18,36]

def sPartnerIndex (nu : Fin 41) : Fin 41 :=
  ⟨sPartnerData.getD nu 0 % 41, Nat.mod_lt _ (by norm_num)⟩

def repS : RootRep → RootRep
  | none => some 0
  | some nu => if nu = 0 then none else some (sPartnerIndex nu)

def sWordData : Array STWord := #[
  [.s],
  [.t (1), .s, .t (-6), .s, .t (-7), .s, .t (-6)],
  [.t (2), .s, .t (-3), .s, .t (-14), .s, .t (-27)],
  [.t (3), .s, .t (-2), .s, .t (-21), .s, .t (-34)],
  [.t (4), .s, .t (-2), .s, .t (-2), .s, .t (-8), .s, .t (-2), .s, .t (-38)],
  [.t (5), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2)],
  [.t (7), .s, .t (-41), .s, .t (-41), .s, .s],
  [.t (8), .s, .t (-6), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-36)],
  [.t (9), .s, .t (-3), .s, .t (-4), .s, .t (-4), .s, .t (-19), .s, .s],
  [.t (10), .s, .t (-2), .s, .t (-8), .s, .t (-2), .s, .t (-2), .s, .t (-44)],
  [.t (11), .s, .t (-2), .s, .t (-2), .s, .t (-4), .s, .t (-2), .s, .t (-3), .s, .t (-25), .s, .s],
  [.t (12), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-6), .s, .t (-40)],
  [.t (14), .s, .t (-21), .s, .t (-2), .s, .t (-45)],
  [.t (15), .s, .t (-5), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-16), .s, .s],
  [.t (16), .s, .t (-3), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-18), .s, .s],
  [.t (17), .s, .t (-2), .s, .t (-5), .s, .t (-3), .s, .t (-2), .s, .t (-17)],
  [.t (18), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-10)],
  [.t (19), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-5), .s, .t (-26)],
  [.t (21), .s, .t (-14), .s, .t (-3), .s, .t (-46)],
  [.t (22), .s, .t (-5), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-29)],
  [.t (23), .s, .t (-3), .s, .t (-2), .s, .t (-4), .s, .t (-2), .s, .t (-2), .s, .t (-37), .s, .s],
  [.t (24), .s, .t (-2), .s, .t (-4), .s, .t (-2), .s, .t (-4), .s, .t (-12)],
  [.t (25), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-11), .s, .t (-20)],
  [.t (26), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-3)],
  [.t (28), .s, .t (-11), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-23)],
  [.t (29), .s, .t (-4), .s, .t (-4), .s, .t (-3), .s, .t (-39), .s, .s],
  [.t (30), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-3), .s, .t (-32), .s, .s],
  [.t (31), .s, .t (-2), .s, .t (-3), .s, .t (-5), .s, .t (-2), .s, .t (-31)],
  [.t (32), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-5), .s, .t (-33), .s, .s],
  [.t (33), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-4)],
  [.t (35), .s, .t (-9), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-9), .s, .s],
  [.t (36), .s, .t (-4), .s, .t (-2), .s, .t (-4), .s, .t (-2), .s, .t (-24)],
  [.t (37), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-4), .s, .t (-5), .s, .s],
  [.t (38), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-30)],
  [.t (39), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-9), .s, .t (-13), .s, .s],
  [.t (40), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-8)],
  [.t (42), .s, .t (-7), .s, .t (-6), .s, .t (-47)],
  [.t (43), .s, .t (-4), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-11), .s, .s],
  [.t (44), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-15)],
  [.t (45), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-22)],
  [.t (46), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-3), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-2), .s, .t (-43)]
]

def sWord (nu : Fin 41) : STWord := sWordData.getD nu []

def repSWord : RootRep → STWord
  | none => [.s]
  | some nu => sWord nu

theorem repS_bijective : Function.Bijective repS := by
  decide +kernel

theorem sWord_state_00 (s : WeberState) :
    wordState (sWord 0) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_01 (s : WeberState) :
    wordState (sWord 1) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_02 (s : WeberState) :
    wordState (sWord 2) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_03 (s : WeberState) :
    wordState (sWord 3) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_04 (s : WeberState) :
    wordState (sWord 4) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_05 (s : WeberState) :
    wordState (sWord 5) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_06 (s : WeberState) :
    wordState (sWord 6) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_07 (s : WeberState) :
    wordState (sWord 7) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_08 (s : WeberState) :
    wordState (sWord 8) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_09 (s : WeberState) :
    wordState (sWord 9) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_10 (s : WeberState) :
    wordState (sWord 10) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_11 (s : WeberState) :
    wordState (sWord 11) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_12 (s : WeberState) :
    wordState (sWord 12) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_13 (s : WeberState) :
    wordState (sWord 13) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_14 (s : WeberState) :
    wordState (sWord 14) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_15 (s : WeberState) :
    wordState (sWord 15) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_16 (s : WeberState) :
    wordState (sWord 16) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_17 (s : WeberState) :
    wordState (sWord 17) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_18 (s : WeberState) :
    wordState (sWord 18) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_19 (s : WeberState) :
    wordState (sWord 19) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_20 (s : WeberState) :
    wordState (sWord 20) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_21 (s : WeberState) :
    wordState (sWord 21) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_22 (s : WeberState) :
    wordState (sWord 22) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_23 (s : WeberState) :
    wordState (sWord 23) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_24 (s : WeberState) :
    wordState (sWord 24) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_25 (s : WeberState) :
    wordState (sWord 25) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_26 (s : WeberState) :
    wordState (sWord 26) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_27 (s : WeberState) :
    wordState (sWord 27) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_28 (s : WeberState) :
    wordState (sWord 28) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_29 (s : WeberState) :
    wordState (sWord 29) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_30 (s : WeberState) :
    wordState (sWord 30) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_31 (s : WeberState) :
    wordState (sWord 31) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_32 (s : WeberState) :
    wordState (sWord 32) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_33 (s : WeberState) :
    wordState (sWord 33) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_34 (s : WeberState) :
    wordState (sWord 34) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_35 (s : WeberState) :
    wordState (sWord 35) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_36 (s : WeberState) :
    wordState (sWord 36) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_37 (s : WeberState) :
    wordState (sWord 37) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_38 (s : WeberState) :
    wordState (sWord 38) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_39 (s : WeberState) :
    wordState (sWord 39) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel
theorem sWord_state_40 (s : WeberState) :
    wordState (sWord 40) (scaledState s) = scaledState (sNext s) := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel

theorem sWord_state (nu : Fin 41) (s : WeberState) :
    wordState (sWord nu) (scaledState s) = scaledState (sNext s) := by
  fin_cases nu

  · exact sWord_state_00 s
  · exact sWord_state_01 s
  · exact sWord_state_02 s
  · exact sWord_state_03 s
  · exact sWord_state_04 s
  · exact sWord_state_05 s
  · exact sWord_state_06 s
  · exact sWord_state_07 s
  · exact sWord_state_08 s
  · exact sWord_state_09 s
  · exact sWord_state_10 s
  · exact sWord_state_11 s
  · exact sWord_state_12 s
  · exact sWord_state_13 s
  · exact sWord_state_14 s
  · exact sWord_state_15 s
  · exact sWord_state_16 s
  · exact sWord_state_17 s
  · exact sWord_state_18 s
  · exact sWord_state_19 s
  · exact sWord_state_20 s
  · exact sWord_state_21 s
  · exact sWord_state_22 s
  · exact sWord_state_23 s
  · exact sWord_state_24 s
  · exact sWord_state_25 s
  · exact sWord_state_26 s
  · exact sWord_state_27 s
  · exact sWord_state_28 s
  · exact sWord_state_29 s
  · exact sWord_state_30 s
  · exact sWord_state_31 s
  · exact sWord_state_32 s
  · exact sWord_state_33 s
  · exact sWord_state_34 s
  · exact sWord_state_35 s
  · exact sWord_state_36 s
  · exact sWord_state_37 s
  · exact sWord_state_38 s
  · exact sWord_state_39 s
  · exact sWord_state_40 s
theorem sWord_entries_01 :
    wordMatrix (sWord 1) 0 0 = 48 ∧
    wordMatrix (sWord 1) 0 1 = -281 ∧
    wordMatrix (sWord 1) 1 0 = 41 ∧
    wordMatrix (sWord 1) 1 1 = -240 := by
  decide +kernel
theorem sWord_entries_02 :
    wordMatrix (sWord 2) 0 0 = 96 ∧
    wordMatrix (sWord 2) 0 1 = -2585 ∧
    wordMatrix (sWord 2) 1 0 = 41 ∧
    wordMatrix (sWord 2) 1 1 = -1104 := by
  decide +kernel
theorem sWord_entries_03 :
    wordMatrix (sWord 3) 0 0 = 144 ∧
    wordMatrix (sWord 3) 0 1 = -4889 ∧
    wordMatrix (sWord 3) 1 0 = 41 ∧
    wordMatrix (sWord 3) 1 1 = -1392 := by
  decide +kernel
theorem sWord_entries_04 :
    wordMatrix (sWord 4) 0 0 = 192 ∧
    wordMatrix (sWord 4) 0 1 = -7193 ∧
    wordMatrix (sWord 4) 1 0 = 41 ∧
    wordMatrix (sWord 4) 1 1 = -1536 := by
  decide +kernel
theorem sWord_entries_05 :
    wordMatrix (sWord 5) 0 0 = 240 ∧
    wordMatrix (sWord 5) 0 1 = -281 ∧
    wordMatrix (sWord 5) 1 0 = 41 ∧
    wordMatrix (sWord 5) 1 1 = -48 := by
  decide +kernel
theorem sWord_entries_06 :
    wordMatrix (sWord 6) 0 0 = 288 ∧
    wordMatrix (sWord 6) 0 1 = -11801 ∧
    wordMatrix (sWord 6) 1 0 = 41 ∧
    wordMatrix (sWord 6) 1 1 = -1680 := by
  decide +kernel
theorem sWord_entries_07 :
    wordMatrix (sWord 7) 0 0 = 336 ∧
    wordMatrix (sWord 7) 0 1 = -11801 ∧
    wordMatrix (sWord 7) 1 0 = 41 ∧
    wordMatrix (sWord 7) 1 1 = -1440 := by
  decide +kernel
theorem sWord_entries_08 :
    wordMatrix (sWord 8) 0 0 = 384 ∧
    wordMatrix (sWord 8) 0 1 = -7193 ∧
    wordMatrix (sWord 8) 1 0 = 41 ∧
    wordMatrix (sWord 8) 1 1 = -768 := by
  decide +kernel
theorem sWord_entries_09 :
    wordMatrix (sWord 9) 0 0 = 432 ∧
    wordMatrix (sWord 9) 0 1 = -18713 ∧
    wordMatrix (sWord 9) 1 0 = 41 ∧
    wordMatrix (sWord 9) 1 1 = -1776 := by
  decide +kernel
theorem sWord_entries_10 :
    wordMatrix (sWord 10) 0 0 = 480 ∧
    wordMatrix (sWord 10) 0 1 = -11801 ∧
    wordMatrix (sWord 10) 1 0 = 41 ∧
    wordMatrix (sWord 10) 1 1 = -1008 := by
  decide +kernel
theorem sWord_entries_11 :
    wordMatrix (sWord 11) 0 0 = 528 ∧
    wordMatrix (sWord 11) 0 1 = -21017 ∧
    wordMatrix (sWord 11) 1 0 = 41 ∧
    wordMatrix (sWord 11) 1 1 = -1632 := by
  decide +kernel
theorem sWord_entries_12 :
    wordMatrix (sWord 12) 0 0 = 576 ∧
    wordMatrix (sWord 12) 0 1 = -25625 ∧
    wordMatrix (sWord 12) 1 0 = 41 ∧
    wordMatrix (sWord 12) 1 1 = -1824 := by
  decide +kernel
theorem sWord_entries_13 :
    wordMatrix (sWord 13) 0 0 = 624 ∧
    wordMatrix (sWord 13) 0 1 = -9497 ∧
    wordMatrix (sWord 13) 1 0 = 41 ∧
    wordMatrix (sWord 13) 1 1 = -624 := by
  decide +kernel
theorem sWord_entries_14 :
    wordMatrix (sWord 14) 0 0 = 672 ∧
    wordMatrix (sWord 14) 0 1 = -11801 ∧
    wordMatrix (sWord 14) 1 0 = 41 ∧
    wordMatrix (sWord 14) 1 1 = -720 := by
  decide +kernel
theorem sWord_entries_15 :
    wordMatrix (sWord 15) 0 0 = 720 ∧
    wordMatrix (sWord 15) 0 1 = -11801 ∧
    wordMatrix (sWord 15) 1 0 = 41 ∧
    wordMatrix (sWord 15) 1 1 = -672 := by
  decide +kernel
theorem sWord_entries_16 :
    wordMatrix (sWord 16) 0 0 = 768 ∧
    wordMatrix (sWord 16) 0 1 = -7193 ∧
    wordMatrix (sWord 16) 1 0 = 41 ∧
    wordMatrix (sWord 16) 1 1 = -384 := by
  decide +kernel
theorem sWord_entries_17 :
    wordMatrix (sWord 17) 0 0 = 816 ∧
    wordMatrix (sWord 17) 0 1 = -21017 ∧
    wordMatrix (sWord 17) 1 0 = 41 ∧
    wordMatrix (sWord 17) 1 1 = -1056 := by
  decide +kernel
theorem sWord_entries_18 :
    wordMatrix (sWord 18) 0 0 = 864 ∧
    wordMatrix (sWord 18) 0 1 = -39449 ∧
    wordMatrix (sWord 18) 1 0 = 41 ∧
    wordMatrix (sWord 18) 1 1 = -1872 := by
  decide +kernel
theorem sWord_entries_19 :
    wordMatrix (sWord 19) 0 0 = 912 ∧
    wordMatrix (sWord 19) 0 1 = -25625 ∧
    wordMatrix (sWord 19) 1 0 = 41 ∧
    wordMatrix (sWord 19) 1 1 = -1152 := by
  decide +kernel
theorem sWord_entries_20 :
    wordMatrix (sWord 20) 0 0 = 960 ∧
    wordMatrix (sWord 20) 0 1 = -34841 ∧
    wordMatrix (sWord 20) 1 0 = 41 ∧
    wordMatrix (sWord 20) 1 1 = -1488 := by
  decide +kernel
theorem sWord_entries_21 :
    wordMatrix (sWord 21) 0 0 = 1008 ∧
    wordMatrix (sWord 21) 0 1 = -11801 ∧
    wordMatrix (sWord 21) 1 0 = 41 ∧
    wordMatrix (sWord 21) 1 1 = -480 := by
  decide +kernel
theorem sWord_entries_22 :
    wordMatrix (sWord 22) 0 0 = 1056 ∧
    wordMatrix (sWord 22) 0 1 = -21017 ∧
    wordMatrix (sWord 22) 1 0 = 41 ∧
    wordMatrix (sWord 22) 1 1 = -816 := by
  decide +kernel
theorem sWord_entries_23 :
    wordMatrix (sWord 23) 0 0 = 1104 ∧
    wordMatrix (sWord 23) 0 1 = -2585 ∧
    wordMatrix (sWord 23) 1 0 = 41 ∧
    wordMatrix (sWord 23) 1 1 = -96 := by
  decide +kernel
theorem sWord_entries_24 :
    wordMatrix (sWord 24) 0 0 = 1152 ∧
    wordMatrix (sWord 24) 0 1 = -25625 ∧
    wordMatrix (sWord 24) 1 0 = 41 ∧
    wordMatrix (sWord 24) 1 1 = -912 := by
  decide +kernel
theorem sWord_entries_25 :
    wordMatrix (sWord 25) 0 0 = 1200 ∧
    wordMatrix (sWord 25) 0 1 = -46361 ∧
    wordMatrix (sWord 25) 1 0 = 41 ∧
    wordMatrix (sWord 25) 1 1 = -1584 := by
  decide +kernel
theorem sWord_entries_26 :
    wordMatrix (sWord 26) 0 0 = 1248 ∧
    wordMatrix (sWord 26) 0 1 = -39449 ∧
    wordMatrix (sWord 26) 1 0 = 41 ∧
    wordMatrix (sWord 26) 1 1 = -1296 := by
  decide +kernel
theorem sWord_entries_27 :
    wordMatrix (sWord 27) 0 0 = 1296 ∧
    wordMatrix (sWord 27) 0 1 = -39449 ∧
    wordMatrix (sWord 27) 1 0 = 41 ∧
    wordMatrix (sWord 27) 1 1 = -1248 := by
  decide +kernel
theorem sWord_entries_28 :
    wordMatrix (sWord 28) 0 0 = 1344 ∧
    wordMatrix (sWord 28) 0 1 = -44057 ∧
    wordMatrix (sWord 28) 1 0 = 41 ∧
    wordMatrix (sWord 28) 1 1 = -1344 := by
  decide +kernel
theorem sWord_entries_29 :
    wordMatrix (sWord 29) 0 0 = 1392 ∧
    wordMatrix (sWord 29) 0 1 = -4889 ∧
    wordMatrix (sWord 29) 1 0 = 41 ∧
    wordMatrix (sWord 29) 1 1 = -144 := by
  decide +kernel
theorem sWord_entries_30 :
    wordMatrix (sWord 30) 0 0 = 1440 ∧
    wordMatrix (sWord 30) 0 1 = -11801 ∧
    wordMatrix (sWord 30) 1 0 = 41 ∧
    wordMatrix (sWord 30) 1 1 = -336 := by
  decide +kernel
theorem sWord_entries_31 :
    wordMatrix (sWord 31) 0 0 = 1488 ∧
    wordMatrix (sWord 31) 0 1 = -34841 ∧
    wordMatrix (sWord 31) 1 0 = 41 ∧
    wordMatrix (sWord 31) 1 1 = -960 := by
  decide +kernel
theorem sWord_entries_32 :
    wordMatrix (sWord 32) 0 0 = 1536 ∧
    wordMatrix (sWord 32) 0 1 = -7193 ∧
    wordMatrix (sWord 32) 1 0 = 41 ∧
    wordMatrix (sWord 32) 1 1 = -192 := by
  decide +kernel
theorem sWord_entries_33 :
    wordMatrix (sWord 33) 0 0 = 1584 ∧
    wordMatrix (sWord 33) 0 1 = -46361 ∧
    wordMatrix (sWord 33) 1 0 = 41 ∧
    wordMatrix (sWord 33) 1 1 = -1200 := by
  decide +kernel
theorem sWord_entries_34 :
    wordMatrix (sWord 34) 0 0 = 1632 ∧
    wordMatrix (sWord 34) 0 1 = -21017 ∧
    wordMatrix (sWord 34) 1 0 = 41 ∧
    wordMatrix (sWord 34) 1 1 = -528 := by
  decide +kernel
theorem sWord_entries_35 :
    wordMatrix (sWord 35) 0 0 = 1680 ∧
    wordMatrix (sWord 35) 0 1 = -11801 ∧
    wordMatrix (sWord 35) 1 0 = 41 ∧
    wordMatrix (sWord 35) 1 1 = -288 := by
  decide +kernel
theorem sWord_entries_36 :
    wordMatrix (sWord 36) 0 0 = 1728 ∧
    wordMatrix (sWord 36) 0 1 = -80921 ∧
    wordMatrix (sWord 36) 1 0 = 41 ∧
    wordMatrix (sWord 36) 1 1 = -1920 := by
  decide +kernel
theorem sWord_entries_37 :
    wordMatrix (sWord 37) 0 0 = 1776 ∧
    wordMatrix (sWord 37) 0 1 = -18713 ∧
    wordMatrix (sWord 37) 1 0 = 41 ∧
    wordMatrix (sWord 37) 1 1 = -432 := by
  decide +kernel
theorem sWord_entries_38 :
    wordMatrix (sWord 38) 0 0 = 1824 ∧
    wordMatrix (sWord 38) 0 1 = -25625 ∧
    wordMatrix (sWord 38) 1 0 = 41 ∧
    wordMatrix (sWord 38) 1 1 = -576 := by
  decide +kernel
theorem sWord_entries_39 :
    wordMatrix (sWord 39) 0 0 = 1872 ∧
    wordMatrix (sWord 39) 0 1 = -39449 ∧
    wordMatrix (sWord 39) 1 0 = 41 ∧
    wordMatrix (sWord 39) 1 1 = -864 := by
  decide +kernel
theorem sWord_entries_40 :
    wordMatrix (sWord 40) 0 0 = 1920 ∧
    wordMatrix (sWord 40) 0 1 = -80921 ∧
    wordMatrix (sWord 40) 1 0 = 41 ∧
    wordMatrix (sWord 40) 1 1 = -1728 := by
  decide +kernel

theorem sWord_entries (nu : Fin 41) (hnu : nu ≠ 0) :
    wordMatrix (sWord nu) 0 0 = 48 * (nu : Int) ∧
    wordMatrix (sWord nu) 0 1 =
      -((2304 * (nu : Int) * (sPartnerIndex nu : Int) + 1) / 41) ∧
    wordMatrix (sWord nu) 1 0 = 41 ∧
    wordMatrix (sWord nu) 1 1 = -48 * (sPartnerIndex nu : Int) := by
  fin_cases nu

  · simp at hnu
  · exact sWord_entries_01
  · exact sWord_entries_02
  · exact sWord_entries_03
  · exact sWord_entries_04
  · exact sWord_entries_05
  · exact sWord_entries_06
  · exact sWord_entries_07
  · exact sWord_entries_08
  · exact sWord_entries_09
  · exact sWord_entries_10
  · exact sWord_entries_11
  · exact sWord_entries_12
  · exact sWord_entries_13
  · exact sWord_entries_14
  · exact sWord_entries_15
  · exact sWord_entries_16
  · exact sWord_entries_17
  · exact sWord_entries_18
  · exact sWord_entries_19
  · exact sWord_entries_20
  · exact sWord_entries_21
  · exact sWord_entries_22
  · exact sWord_entries_23
  · exact sWord_entries_24
  · exact sWord_entries_25
  · exact sWord_entries_26
  · exact sWord_entries_27
  · exact sWord_entries_28
  · exact sWord_entries_29
  · exact sWord_entries_30
  · exact sWord_entries_31
  · exact sWord_entries_32
  · exact sWord_entries_33
  · exact sWord_entries_34
  · exact sWord_entries_35
  · exact sWord_entries_36
  · exact sWord_entries_37
  · exact sWord_entries_38
  · exact sWord_entries_39
  · exact sWord_entries_40

theorem repSWord_state (r : RootRep) (s : WeberState) :
    wordState (repSWord r) (scaledState s) = scaledState (sNext s) := by
  cases r with
  | none => simpa [repSWord, wordState, tokenState] using (scaledState_sNext s).symm
  | some nu => exact sWord_state nu s

theorem repPoint_S (r : RootRep) (z : ℍ) :
    repPoint r (ModularGroup.S • z) =
      wordMatrix (repSWord r) • repPoint (repS r) z := by
  cases r with
  | none =>
      change repPoint none (ModularGroup.S • z) =
        ModularGroup.S • repPoint (some 0) z
      apply UpperHalfPlane.ext
      simp only [repArg, WeberSystemCertificate.coe_S_smul, coe_repPoint]
      field_simp [z.ne_zero]
      norm_num
  | some nu =>
      by_cases hnu : nu = 0
      · subst nu
        change repPoint (some 0) (ModularGroup.S • z) =
          ModularGroup.S • repPoint none z
        apply UpperHalfPlane.ext
        simp only [repArg, WeberSystemCertificate.coe_S_smul, coe_repPoint]
        field_simp [z.ne_zero]
        norm_num
      · have hentries := sWord_entries nu hnu
        apply UpperHalfPlane.ext
        simp only [coe_repPoint, repArg, repS, hnu, ↓reduceIte, repSWord,
          WeberSystemCertificate.coe_S_smul]
        rw [UpperHalfPlane.coe_specialLinearGroup_apply,
          hentries.1, hentries.2.1, hentries.2.2.1, hentries.2.2.2]
        fin_cases nu
        · exact (hnu rfl).elim
        all_goals
          norm_num [repArg, sPartnerIndex, sPartnerData]
          field_simp [z.ne_zero]
          ring

theorem rootValue_S (s : WeberState) (r : RootRep) (z : ℍ) :
    rootValue s r (ModularGroup.S • z) = rootValue (sNext s) (repS r) z := by
  rw [rootValue, repPoint_S, stateValue_word, repSWord_state]
  rfl

end Degree41Analytic
