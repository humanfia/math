import Submission.QFinalCRTCombine41

namespace Submission.Helpers

lemma padDigits_eq_of_ofDigits_mod_eq (n base : Nat) {xs ys : List Nat}
    (hbase : 1 < base)
    (hxs : ∀ z ∈ xs, z < base)
    (hys : ∀ z ∈ ys, z < base)
    (hmod : Nat.ofDigits base xs ≡ Nat.ofDigits base ys [MOD base ^ n]) :
    padDigits n xs = padDigits n ys := by
  have hmodRemainders :
      Nat.ofDigits base xs % base ^ n =
        Nat.ofDigits base ys % base ^ n :=
    hmod
  have hxsMod := Nat.ofDigits_mod_pow_eq_ofDigits_take n
    (Nat.zero_lt_of_lt hbase) xs hxs
  have hysMod := Nat.ofDigits_mod_pow_eq_ofDigits_take n
    (Nat.zero_lt_of_lt hbase) ys hys
  apply Nat.ofDigits_inj_of_len_eq hbase
  · rw [length_padDigits, length_padDigits]
  · exact fun z hz =>
      mem_padDigits_lt (Nat.zero_lt_of_lt hbase) hxs hz
  · exact fun z hz =>
      mem_padDigits_lt (Nat.zero_lt_of_lt hbase) hys hz
  · rw [ofDigits_padDigits, ofDigits_padDigits]
    rw [← hxsMod, ← hysMod]
    exact hmodRemainders

end Submission.Helpers
