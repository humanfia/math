import Submission.QFinalArithmeticSpecs41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma powerDigitsAt_mod_eq_pow (base modulus i : Nat) (hi : i < 43)
    (hdiv : modulus ∣ base ^ 1765) :
    Nat.ofDigits base (powerDigitsAt i) % modulus =
      Nat.ofDigits base powerDigits1 ^ i % modulus := by
  have hpow : ∀ k, k < 43 →
      Nat.ofDigits base (powerDigitsAt k) % modulus =
        Nat.ofDigits base powerDigits1 ^ k % modulus := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        cases k with
        | zero =>
            change Nat.ofDigits base (1 :: List.replicate 1764 0) % modulus =
              Nat.ofDigits base powerDigits1 ^ 0 % modulus
            simp [Nat.ofDigits_cons]
        | succ k =>
            by_cases hkzero : k = 0
            · subst k
              change Nat.ofDigits base powerDigits1 % modulus =
                Nat.ofDigits base powerDigits1 ^ 1 % modulus
              simp
            · have hk41 : k - 1 < 41 := by omega
              have hcertificate :
                  padDigits 1765
                      (digitMul (powerDigitsAt k) powerDigits1) =
                    powerDigitsAt (k + 1) := by
                have hkback : k - 1 + 1 = k := by omega
                have hkforward : k - 1 + 2 = k + 1 := by omega
                simpa only [hkback, hkforward] using
                  powerDigitsAt_succ_mul ⟨k - 1, hk41⟩
              have hencoded := congrArg
                (fun digits : List Nat ↦ Nat.ofDigits base digits % modulus)
                hcertificate
              rw [ofDigits_pad_mod base modulus 1765 _ hdiv,
                ofDigits_digitMul] at hencoded
              calc
                Nat.ofDigits base (powerDigitsAt (k + 1)) % modulus =
                    (Nat.ofDigits base (powerDigitsAt k) *
                      Nat.ofDigits base powerDigits1) % modulus :=
                  hencoded.symm
                _ = (Nat.ofDigits base powerDigits1 ^ k *
                      Nat.ofDigits base powerDigits1) % modulus := by
                  rw [Nat.mul_mod, ih k (by omega) (by omega),
                    ← Nat.mul_mod]
                _ = Nat.ofDigits base powerDigits1 ^ (k + 1) % modulus := by
                  rw [pow_succ]
  exact hpow i hi

lemma phi41PowerCodes_get (modulus i : Nat) (hi : i < 43)
    (hdiv : modulus ∣ phi41CertificateBase ^ 1765) :
    (phi41PowerCodes modulus)[i]! =
      Nat.ofDigits phi41CertificateBase (powerDigitsAt i) % modulus := by
  rw [show (phi41PowerCodes modulus)[i]! =
      powModLinear (phi41PowerSeed modulus) modulus i by
    simp [phi41PowerCodes, phi41PowerCodesFromSeed, hi]]
  rw [powModLinear_eq, phi41PowerSeed_eq, ofDigitsMod_eq]
  rw [powerDigitsAt_mod_eq_pow phi41CertificateBase modulus i hi hdiv]
  simp [Nat.pow_mod]

lemma phi41ExpandedPowerCodes_get (modulus i : Nat) (hi : i < 43)
    (hdiv : modulus ∣ phi41CertificateBase ^ 1765) :
    (phi41ExpandedPowerCodes modulus)[i]! =
      Nat.ofDigits phi41CertificateBase
        (digitExpand 41 (powerDigitsAt i)) % modulus := by
  have hdivExpanded :
      modulus ∣ (phi41CertificateBase ^ 41) ^ 1765 :=
    hdiv.trans (by
      rw [← pow_mul]
      exact pow_dvd_pow phi41CertificateBase (by norm_num))
  have hseed := phi41ExpandedPowerSeed_spec modulus hdiv
  rw [ofDigits_digitExpand phi41CertificateBase 41 (by norm_num)] at hseed
  rw [show (phi41ExpandedPowerCodes modulus)[i]! =
      powModLinear (phi41ExpandedPowerSeed modulus) modulus i by
    simp [phi41ExpandedPowerCodes, phi41ExpandedPowerCodesFromSeed, hi]]
  rw [powModLinear_eq, phi41ExpandedPowerSeed_eq,
    powMod41_eq_powMod, ← hseed]
  rw [ofDigits_digitExpand phi41CertificateBase 41 (by norm_num)]
  rw [powerDigitsAt_mod_eq_pow
    (phi41CertificateBase ^ 41) modulus i hi hdivExpanded]
  simp [Nat.pow_mod]

lemma phi41RowShiftCodes_get (modulus i : Nat) (hi : i < 43) :
    (phi41RowShiftCodes modulus)[i]! =
      phi41CertificateBase ^ (42 - i) % modulus := by
  simp [phi41RowShiftCodes, hi, powModLinear_eq]

lemma phi41PrincipalShiftCodes_get (modulus i : Nat) (hi : i < 43) :
    (phi41PrincipalShiftCodes modulus)[i]! =
      phi41CertificateBase ^ (1722 - 41 * i) % modulus := by
  rw [show (phi41PrincipalShiftCodes modulus)[i]! =
      powModLinear (powMod41 phi41CertificateBase modulus) modulus
        (42 - i) by
    simp [phi41PrincipalShiftCodes, hi]]
  rw [powModLinear_eq]
  have hpow :=
    (powMod41_modEq phi41CertificateBase modulus).pow (42 - i)
  change
    powMod41 phi41CertificateBase modulus ^ (42 - i) % modulus =
      (phi41CertificateBase ^ 41) ^ (42 - i) % modulus at hpow
  calc
    powMod41 phi41CertificateBase modulus ^ (42 - i) % modulus =
        (phi41CertificateBase ^ 41) ^ (42 - i) % modulus := hpow
    _ = phi41CertificateBase ^ (1722 - 41 * i) % modulus := by
      rw [← pow_mul]
      congr 2
      omega

end Submission.Helpers
