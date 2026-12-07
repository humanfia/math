import Submission.Round9
import Submission.Degree41Integration

set_option warningAsError false

noncomputable section

open Complex Function MatrixGroups UpperHalfPlane

namespace Degree41Analytic

open WeberSystemCertificate

inductive WeberKind
  | f
  | f1
  | f2
  deriving DecidableEq, Repr

instance : Fintype WeberKind where
  elems := {.f, .f1, .f2}
  complete kind := by cases kind <;> simp

abbrev WeberState := WeberKind × Fin 24

def phaseExponent : WeberState → Nat
  | (.f, m) => 2 * m
  | (.f1, m) => 2 * m + 1
  | (.f2, m) => 2 * m + 1

def kindValue : WeberKind → ℍ → ℂ
  | .f => weberF
  | .f1 => weberF1
  | .f2 => weberF2

def stateValue (s : WeberState) (z : ℍ) : ℂ :=
  weberPhase ^ phaseExponent s * kindValue s.1 z

def finNext (m : Fin 24) : Fin 24 :=
  ⟨(m + 1) % 24, Nat.mod_lt _ (by norm_num)⟩

def finPrev (m : Fin 24) : Fin 24 :=
  ⟨(m + 23) % 24, Nat.mod_lt _ (by norm_num)⟩

def tNext : WeberState → WeberState
  | (.f, m) => (.f1, m)
  | (.f1, m) => (.f, finNext m)
  | (.f2, m) => (.f2, finPrev m)

def sNext : WeberState → WeberState
  | (.f, m) => (.f, m)
  | (.f1, m) => (.f2, m)
  | (.f2, m) => (.f1, m)

lemma weberPhase_pow_48 : weberPhase ^ 48 = 1 := by
  rw [show 48 = 24 * 2 by norm_num, pow_mul, weberPhase_pow_24]
  norm_num

lemma etaTPhase_eq_weberPhase_pow_46 :
    etaTPhase = weberPhase ^ 46 := by
  have hprod : weberPhase ^ 2 * weberPhase ^ 46 = 1 := by
    rw [← pow_add, show 2 + 46 = 48 by norm_num, weberPhase_pow_48]
  calc
    etaTPhase = etaTPhase * 1 := by ring
    _ = etaTPhase * (weberPhase ^ 2 * weberPhase ^ 46) := by rw [hprod]
    _ = (etaTPhase * weberPhase ^ 2) * weberPhase ^ 46 := by ring
    _ = weberPhase ^ 46 := by rw [etaTPhase_mul_weberPhase_sq, one_mul]

lemma weberPhase_pow_reduce (n : Nat) :
    weberPhase ^ n = weberPhase ^ (n % 48) :=
  pow_eq_pow_mod n weberPhase_pow_48

lemma phase_next (m : Fin 24) :
    weberPhase ^ (2 * (m : Nat) + 1) * weberPhase =
      weberPhase ^ (2 * (finNext m : Nat)) := by
  rw [← pow_succ]
  have hmod : (2 * (m : Nat) + 1 + 1) % 48 = 2 * (finNext m : Nat) := by
    fin_cases m <;> decide
  rw [weberPhase_pow_reduce, hmod]

lemma phase_prev (m : Fin 24) :
    weberPhase ^ (2 * (m : Nat) + 1) * etaTPhase =
      weberPhase ^ (2 * (finPrev m : Nat) + 1) := by
  rw [etaTPhase_eq_weberPhase_pow_46, ← pow_add]
  have hmod : (2 * (m : Nat) + 1 + 46) % 48 =
      2 * (finPrev m : Nat) + 1 := by
    fin_cases m <;> decide
  rw [weberPhase_pow_reduce, hmod]

theorem stateValue_T (s : WeberState) (z : ℍ) :
    stateValue s (ModularGroup.T • z) = stateValue (tNext s) z := by
  rcases s with ⟨kind, m⟩
  cases kind with
  | f =>
      simp only [stateValue, phaseExponent, kindValue, tNext, weberF_T]
      rw [← mul_assoc, ← pow_succ]
  | f1 =>
      simp only [stateValue, phaseExponent, kindValue, tNext, weberF1_T]
      rw [← mul_assoc, phase_next]
  | f2 =>
      simp only [stateValue, phaseExponent, kindValue, tNext, weberF2_T]
      rw [← mul_assoc, phase_prev]

theorem stateValue_S (s : WeberState) (z : ℍ) :
    stateValue s (ModularGroup.S • z) = stateValue (sNext s) z := by
  rcases s with ⟨kind, m⟩
  cases kind with
  | f =>
      simp only [stateValue, phaseExponent, kindValue, sNext]
      rw [weberF_S]
  | f1 =>
      simp only [stateValue, phaseExponent, kindValue, sNext]
      rw [weberF1_S]
  | f2 =>
      simp only [stateValue, phaseExponent, kindValue, sNext]
      rw [weberF2_S]

theorem tNext_bijective : Function.Bijective tNext := by
  decide +kernel

theorem sNext_bijective : Function.Bijective sNext := by
  decide +kernel

def tEquiv : WeberState ≃ WeberState := Equiv.ofBijective tNext tNext_bijective

def sEquiv : WeberState ≃ WeberState := Equiv.ofBijective sNext sNext_bijective

@[simp] lemma tEquiv_apply (s : WeberState) : tEquiv s = tNext s := rfl

@[simp] lemma sEquiv_apply (s : WeberState) : sEquiv s = sNext s := rfl

def tPrev : WeberState → WeberState
  | (.f, m) => (.f1, finPrev m)
  | (.f1, m) => (.f, m)
  | (.f2, m) => (.f2, finNext m)

@[simp] lemma tNext_tPrev (s : WeberState) : tNext (tPrev s) = s :=
  by rcases s with ⟨kind, m⟩; cases kind <;> fin_cases m <;> decide +kernel

@[simp] lemma tPrev_tNext (s : WeberState) : tPrev (tNext s) = s :=
  by rcases s with ⟨kind, m⟩; cases kind <;> fin_cases m <;> decide +kernel

def baseState : WeberState := (.f, 0)

def reachSteps : WeberState → Nat
  | (.f, m) => 2 * m
  | (.f1, m) => 2 * m + 1
  | (.f2, m) => 2 * m + 1

def reachedState (s : WeberState) : WeberState :=
  match s.1 with
  | .f | .f1 => (tNext^[reachSteps s]) baseState
  | .f2 => sNext ((tNext^[reachSteps s]) baseState)

theorem reachedState_eq (s : WeberState) : reachedState s = s := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel

theorem tNext_iterate_48 (s : WeberState) : (tNext^[48]) s = s := by
  rcases s with ⟨kind, m⟩
  cases kind <;> fin_cases m <;> decide +kernel

theorem stateValue_T_iter (n : Nat) (s : WeberState) (z : ℍ) :
    stateValue s ((ModularGroup.T ^ n) • z) =
      stateValue ((tNext^[n]) s) z := by
  induction n generalizing s z with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_smul, ih, stateValue_T]
      rw [Function.iterate_succ_apply']

theorem stateValue_T_48 (s : WeberState) (z : ℍ) :
    stateValue s ((ModularGroup.T ^ 48) • z) = stateValue s z := by
  rw [stateValue_T_iter, tNext_iterate_48]

theorem stateValue_T_inv (s : WeberState) (z : ℍ) :
    stateValue s (ModularGroup.T⁻¹ • z) = stateValue (tPrev s) z := by
  have h := stateValue_T (tPrev s) (ModularGroup.T⁻¹ • z)
  simpa [← mul_smul] using h.symm

theorem stateValue_T_inv_iter (n : Nat) (s : WeberState) (z : ℍ) :
    stateValue s ((ModularGroup.T⁻¹ ^ n) • z) =
      stateValue ((tPrev^[n]) s) z := by
  induction n generalizing s z with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_smul, ih, stateValue_T_inv]
      rw [Function.iterate_succ_apply']

def tZNext : Int → WeberState → WeberState
  | .ofNat n, s => (tNext^[n]) s
  | .negSucc n, s => (tPrev^[n + 1]) s

theorem stateValue_T_zpow (n : Int) (s : WeberState) (z : ℍ) :
    stateValue s ((ModularGroup.T ^ n) • z) = stateValue (tZNext n s) z := by
  cases n with
  | ofNat n => simpa [tZNext, zpow_ofNat] using stateValue_T_iter n s z
  | negSucc n =>
      simpa [tZNext, zpow_negSucc, ← inv_pow] using stateValue_T_inv_iter (n + 1) s z

inductive STToken
  | s
  | t (n : Int)
  deriving DecidableEq, Repr

abbrev STWord := List STToken

def tokenMatrix : STToken → SL(2, ℤ)
  | .s => ModularGroup.S
  | .t n => ModularGroup.T ^ n

def tokenState : STToken → WeberState → WeberState
  | .s => sNext
  | .t n => tZNext n

def wordMatrix : STWord → SL(2, ℤ)
  | [] => 1
  | a :: w => tokenMatrix a * wordMatrix w

def wordState : STWord → WeberState → WeberState
  | [], s => s
  | a :: w, s => wordState w (tokenState a s)

theorem stateValue_token (a : STToken) (s : WeberState) (z : ℍ) :
    stateValue s (tokenMatrix a • z) = stateValue (tokenState a s) z := by
  cases a with
  | s => exact stateValue_S s z
  | t n => exact stateValue_T_zpow n s z

theorem stateValue_word (w : STWord) (s : WeberState) (z : ℍ) :
    stateValue s (wordMatrix w • z) = stateValue (wordState w s) z := by
  induction w generalizing s z with
  | nil => simp [wordMatrix, wordState]
  | cons a w ih =>
      rw [wordMatrix, mul_smul, stateValue_token, ih]
      rfl

theorem baseState_value (z : ℍ) : stateValue baseState z = weberF z := by
  simp [stateValue, baseState, phaseExponent, kindValue]

theorem stateValue_reachable (s : WeberState) (z : ℍ) :
    ∃ g : SL(2, ℤ), weberF (g • z) = stateValue s z := by
  rcases s with ⟨kind, m⟩
  cases kind with
  | f =>
      refine ⟨ModularGroup.T ^ (2 * (m : Nat)), ?_⟩
      rw [← baseState_value, stateValue_T_iter]
      have h := reachedState_eq (.f, m)
      simpa [reachedState, reachSteps] using congrArg (fun s ↦ stateValue s z) h
  | f1 =>
      refine ⟨ModularGroup.T ^ (2 * (m : Nat) + 1), ?_⟩
      rw [← baseState_value, stateValue_T_iter]
      have h := reachedState_eq (.f1, m)
      simpa [reachedState, reachSteps] using congrArg (fun s ↦ stateValue s z) h
  | f2 =>
      refine ⟨ModularGroup.T ^ (2 * (m : Nat) + 1) * ModularGroup.S, ?_⟩
      rw [mul_smul, ← baseState_value, stateValue_T_iter, stateValue_S]
      have h := reachedState_eq (.f2, m)
      simpa [reachedState, reachSteps] using congrArg (fun s ↦ stateValue s z) h

theorem weberState_card : Fintype.card WeberState = 72 := by
  decide +kernel

end Degree41Analytic
