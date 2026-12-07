import Submission.QFinalCode41
import Submission.QDataBound41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma ofDigitsModBlock_finish (base modulus : Nat) (digits : List Nat)
    (state : Nat × Nat) :
    let blocked := ofDigitsModBlock base modulus (state, digits)
    blocked.2.foldl (ofDigitsModStep base modulus) blocked.1 =
      digits.foldl (ofDigitsModStep base modulus) state := by
  simp only [ofDigitsModBlock]
  rw [← List.foldl_append, List.take_append_drop]

lemma ofDigitsModBlocks_finish (base modulus blockCount : Nat)
    (digits : List Nat) (state : Nat × Nat) :
    let blocked :=
      ofDigitsModBlocks base modulus blockCount (state, digits)
    blocked.2.foldl (ofDigitsModStep base modulus) blocked.1 =
      digits.foldl (ofDigitsModStep base modulus) state := by
  induction blockCount generalizing digits state with
  | zero => rfl
  | succ blockCount ih =>
      let firstBlock := ofDigitsModBlock base modulus (state, digits)
      exact (ih firstBlock.2 firstBlock.1).trans
        (ofDigitsModBlock_finish base modulus digits state)

lemma ofDigitsMod_foldl_modEq (base modulus : Nat) (digits : List Nat)
    (value power : Nat) :
    (digits.foldl (ofDigitsModStep base modulus) (value, power)).1 ≡
      value + power * Nat.ofDigits base digits [MOD modulus] := by
  induction digits generalizing value power with
  | nil =>
      simpa using Nat.ModEq.refl value
  | cons digit digits ih =>
      refine (ih
        ((value + power * digit) % modulus)
        (power * base % modulus)).trans ?_
      calc
        (value + power * digit) % modulus +
              (power * base % modulus) * Nat.ofDigits base digits ≡
            (value + power * digit) +
              (power * base) * Nat.ofDigits base digits [MOD modulus] :=
          (Nat.mod_modEq _ _).add
            ((Nat.mod_modEq _ _).mul (Nat.ModEq.refl _))
        _ = value + power * Nat.ofDigits base (digit :: digits) := by
          rw [Nat.ofDigits_cons]
          ring

lemma ofDigitsMod_eq (base modulus : Nat) (digits : List Nat) :
    ofDigitsMod base modulus digits =
      Nat.ofDigits base digits % modulus := by
  rw [ofDigitsMod, ofDigitsModBlocks_finish]
  have hmod := ofDigitsMod_foldl_modEq base modulus digits 0 1
  have hremainders :
      (digits.foldl (ofDigitsModStep base modulus) (0, 1)).1 % modulus =
        (0 + 1 * Nat.ofDigits base digits) % modulus :=
    hmod
  simpa using hremainders

lemma List.foldl_chunks_eq_flatten {α β : Type*} (step : α → β → α)
    (chunks : List (List β)) (state : α) :
    chunks.foldl (fun state chunk => chunk.foldl step state) state =
      chunks.flatten.foldl step state := by
  induction chunks generalizing state with
  | nil => rfl
  | cons chunk chunks ih =>
      rw [List.foldl_cons, ih, List.flatten_cons, List.foldl_append]

lemma listChunks128Aux_flatten {α : Type*} (chunkCount : Nat)
    (values : List α) :
    let chunks := listChunks128Aux chunkCount values
    chunks.1.flatten ++ chunks.2 = values := by
  induction chunkCount generalizing values with
  | zero => rfl
  | succ chunkCount ih =>
      simp only [listChunks128Aux, List.flatten_cons]
      rw [List.append_assoc, ih, List.splitAt_eq,
        List.take_append_drop]

lemma listChunks128Aux_length {α : Type*} (chunkCount : Nat)
    (values : List α) :
    (listChunks128Aux chunkCount values).1.length = chunkCount := by
  induction chunkCount generalizing values with
  | zero => rfl
  | succ chunkCount ih =>
      simp [listChunks128Aux, ih]

lemma listChunks128_length {α : Type*} (values : List α) :
    (listChunks128 values).length = 14 := by
  simp [listChunks128, listChunks128Aux_length]

lemma listChunks128_flatten {α : Type*} (values : List α) :
    (listChunks128 values).flatten = values := by
  simpa [listChunks128, List.flatten_append] using
    listChunks128Aux_flatten 13 values

lemma phi41PowerFoldState_eq (modulus n : Nat) (hn : n ≤ 14) :
    phi41PowerFoldState modulus n =
      (phi41PowerChunks.take n).foldl
        (fun state chunk =>
          chunk.foldl
            (ofDigitsModStep phi41CertificateBase modulus) state)
        (0, 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnlt : n < phi41PowerChunks.length := by
        rw [phi41PowerChunks, listChunks128_length]
        omega
      rw [phi41PowerFoldState, ih (by omega),
        List.take_succ_eq_append_getElem hnlt, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [getElem!_pos phi41PowerChunks n hnlt]

lemma phi41PowerSeed_eq (modulus : Nat) :
    phi41PowerSeed modulus =
      ofDigitsMod phi41CertificateBase modulus powerDigits1 := by
  have hstate := phi41PowerFoldState_eq modulus 14 (by omega)
  rw [List.take_of_length_le (by
    rw [phi41PowerChunks, listChunks128_length])] at hstate
  rw [phi41PowerSeed, hstate]
  change ofDigitsModChunks phi41CertificateBase modulus phi41PowerChunks =
    ofDigitsMod phi41CertificateBase modulus powerDigits1
  rw [phi41PowerChunks, ofDigitsModChunks,
    List.foldl_chunks_eq_flatten, listChunks128_flatten,
    ofDigitsMod, ofDigitsModBlocks_finish]

lemma listChunks8Aux_flatten {α : Type*} (chunkCount : Nat)
    (values : List α) :
    let chunks := listChunks8Aux chunkCount values
    chunks.1.flatten ++ chunks.2 = values := by
  induction chunkCount generalizing values with
  | zero => rfl
  | succ chunkCount ih =>
      simp only [listChunks8Aux, List.flatten_cons]
      rw [List.append_assoc, ih, List.splitAt_eq,
        List.take_append_drop]

lemma listChunks8Aux_length {α : Type*} (chunkCount : Nat)
    (values : List α) :
    (listChunks8Aux chunkCount values).1.length = chunkCount := by
  induction chunkCount generalizing values with
  | zero => rfl
  | succ chunkCount ih =>
      simp [listChunks8Aux, ih]

lemma listChunks8_length {α : Type*} (values : List α) :
    (listChunks8 values).length = 6 := by
  simp [listChunks8, listChunks8Aux_length]

lemma listChunks8_flatten {α : Type*} (values : List α) :
    (listChunks8 values).flatten = values := by
  simpa [listChunks8, List.flatten_append] using
    listChunks8Aux_flatten 5 values

lemma phi41ExpandedPowerFoldState_eq (modulus n : Nat) (hn : n ≤ 6) :
    phi41ExpandedPowerFoldState modulus n =
      (phi41ExpandedPowerChunks.take n).foldl
        (fun state chunk =>
          chunk.foldl
            (ofDigitsModStep
              (powMod41 phi41CertificateBase modulus) modulus)
            state)
        (0, 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnlt : n < phi41ExpandedPowerChunks.length := by
        rw [phi41ExpandedPowerChunks, listChunks8_length]
        omega
      rw [phi41ExpandedPowerFoldState, ih (by omega),
        List.take_succ_eq_append_getElem hnlt, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [getElem!_pos phi41ExpandedPowerChunks n hnlt]

lemma phi41ExpandedPowerSeed_eq (modulus : Nat) :
    phi41ExpandedPowerSeed modulus =
      ofDigitsMod (powMod41 phi41CertificateBase modulus) modulus
        (powerDigits1.take 44) := by
  have hstate := phi41ExpandedPowerFoldState_eq modulus 6 (by omega)
  rw [List.take_of_length_le (by
    rw [phi41ExpandedPowerChunks, listChunks8_length])] at hstate
  rw [phi41ExpandedPowerSeed, hstate]
  change ofDigitsModChunks
      (powMod41 phi41CertificateBase modulus) modulus
        phi41ExpandedPowerChunks =
    ofDigitsMod (powMod41 phi41CertificateBase modulus) modulus
      (powerDigits1.take 44)
  rw [phi41ExpandedPowerChunks, ofDigitsModChunks,
    List.foldl_chunks_eq_flatten, listChunks8_flatten,
    ofDigitsMod, ofDigitsModBlocks_finish]

lemma powMod_eq (base modulus exponent : Nat) :
    powMod base modulus exponent = base ^ exponent % modulus := by
  induction exponent using Nat.strong_induction_on with
  | h exponent ih =>
      rw [powMod]
      split_ifs with hzero heven
      · subst exponent
        simp
      · have hhalf : exponent / 2 < exponent :=
          Nat.div_lt_self (Nat.zero_lt_of_ne_zero hzero) (by norm_num)
        rw [ih _ hhalf]
        have heven' : Even exponent := even_iff_two_dvd.mpr heven
        have hexponent : exponent / 2 + exponent / 2 = exponent := by
          have := Nat.two_mul_div_two_of_even heven'
          omega
        have hpower :
            base ^ (exponent / 2) * base ^ (exponent / 2) =
              base ^ exponent := by
          rw [← pow_add, hexponent]
        exact ((Nat.mod_modEq _ _).mul
          (Nat.mod_modEq _ _)).trans (by rw [hpower])
      · have hhalf : exponent / 2 < exponent :=
          Nat.div_lt_self (Nat.zero_lt_of_ne_zero hzero) (by norm_num)
        rw [ih _ hhalf]
        have hodd : Odd exponent := by
          rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
          exact heven
        have hexponent :
            exponent / 2 + exponent / 2 + 1 = exponent := by
          have := Nat.two_mul_div_two_add_one_of_odd hodd
          omega
        have hpower :
            base *
                (base ^ (exponent / 2) * base ^ (exponent / 2)) =
              base ^ exponent := by
          calc
            _ = base ^ (exponent / 2 + exponent / 2 + 1) := by
              rw [pow_add, pow_add, pow_one]
              ring
            _ = base ^ exponent := by rw [hexponent]
        exact ((Nat.ModEq.refl base).mul
          ((Nat.mod_modEq _ _).trans
            ((Nat.mod_modEq _ _).mul
              (Nat.mod_modEq _ _)))).trans (by rw [hpower])

lemma powModLinear_eq (base modulus exponent : Nat) :
    powModLinear base modulus exponent =
      base ^ exponent % modulus := by
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
      rw [powModLinear, ih, pow_succ]
      simp only [Nat.mul_mod, Nat.mod_mod]

lemma powMod41_modEq (base modulus : Nat) :
    powMod41 base modulus ≡ base ^ 41 [MOD modulus] := by
  let p1 := base % modulus
  let p2 := p1 * p1 % modulus
  let p4 := p2 * p2 % modulus
  let p8 := p4 * p4 % modulus
  let p16 := p8 * p8 % modulus
  let p32 := p16 * p16 % modulus
  let p40 := p32 * p8 % modulus
  have h1 : p1 ≡ base [MOD modulus] :=
    Nat.mod_modEq base modulus
  have h2 : p2 ≡ base ^ 2 [MOD modulus] := by
    calc
      p2 ≡ p1 * p1 [MOD modulus] := Nat.mod_modEq _ _
      _ ≡ base * base [MOD modulus] := h1.mul h1
      _ = base ^ 2 := by ring
  have h4 : p4 ≡ base ^ 4 [MOD modulus] := by
    calc
      p4 ≡ p2 * p2 [MOD modulus] := Nat.mod_modEq _ _
      _ ≡ base ^ 2 * base ^ 2 [MOD modulus] := h2.mul h2
      _ = base ^ 4 := by ring
  have h8 : p8 ≡ base ^ 8 [MOD modulus] := by
    calc
      p8 ≡ p4 * p4 [MOD modulus] := Nat.mod_modEq _ _
      _ ≡ base ^ 4 * base ^ 4 [MOD modulus] := h4.mul h4
      _ = base ^ 8 := by ring
  have h16 : p16 ≡ base ^ 16 [MOD modulus] := by
    calc
      p16 ≡ p8 * p8 [MOD modulus] := Nat.mod_modEq _ _
      _ ≡ base ^ 8 * base ^ 8 [MOD modulus] := h8.mul h8
      _ = base ^ 16 := by ring
  have h32 : p32 ≡ base ^ 32 [MOD modulus] := by
    calc
      p32 ≡ p16 * p16 [MOD modulus] := Nat.mod_modEq _ _
      _ ≡ base ^ 16 * base ^ 16 [MOD modulus] := h16.mul h16
      _ = base ^ 32 := by ring
  have h40 : p40 ≡ base ^ 40 [MOD modulus] := by
    calc
      p40 ≡ p32 * p8 [MOD modulus] := Nat.mod_modEq _ _
      _ ≡ base ^ 32 * base ^ 8 [MOD modulus] := h32.mul h8
      _ = base ^ 40 := by ring
  change p40 * p1 % modulus ≡ base ^ 41 [MOD modulus]
  calc
    p40 * p1 % modulus ≡ p40 * p1 [MOD modulus] :=
      Nat.mod_modEq _ _
    _ ≡ base ^ 40 * base [MOD modulus] := h40.mul h1
    _ = base ^ 41 := by ring

lemma powMod41_eq_powMod (base modulus : Nat) :
    powMod41 base modulus = powMod base modulus 41 := by
  rw [powMod_eq]
  have h := powMod41_modEq base modulus
  change powMod41 base modulus % modulus =
    base ^ 41 % modulus at h
  calc
    powMod41 base modulus =
        powMod41 base modulus % modulus := by
      simp [powMod41]
    _ = base ^ 41 % modulus := h

lemma phi41ExpandedPowerSeed_spec (modulus : Nat)
    (hdiv : modulus ∣ phi41CertificateBase ^ 1765) :
    Nat.ofDigits phi41CertificateBase
        (digitExpand 41 powerDigits1) % modulus =
      ofDigitsMod
        (powMod phi41CertificateBase modulus 41) modulus
          (powerDigits1.take 44) := by
  rw [ofDigits_digitExpand phi41CertificateBase 41 (by norm_num)]
  rw [ofDigits_mod_take
    (phi41CertificateBase ^ 41) modulus 44 powerDigits1]
  · rw [ofDigitsMod_eq, powMod_eq]
    exact Nat.ofDigits_mod _ _ _
  · rw [powerDigits1_length]
    norm_num
  · exact hdiv.trans (by
      rw [← pow_mul]
      exact pow_dvd_pow phi41CertificateBase (by norm_num))

lemma ofDigits_pad_mod (base modulus n : Nat) (digits : List Nat)
    (hdiv : modulus ∣ base ^ n) :
    Nat.ofDigits base (padDigits n digits) % modulus =
      Nat.ofDigits base digits % modulus := by
  rw [ofDigits_padDigits]
  by_cases hn : n ≤ digits.length
  · exact (ofDigits_mod_take base modulus n digits hn hdiv).symm
  · rw [List.take_of_length_le (Nat.le_of_not_ge hn)]

end Submission.Helpers
