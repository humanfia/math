import Submission.QFinalRowSpec41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma phi41PrincipalCode_spec (modulus : Nat) (positive : Bool)
    (hdiv : modulus ∣ phi41CertificateBase ^ 1765) :
    Nat.ofDigits phi41CertificateBase
        (phi41PrincipalDigits positive) % modulus =
      phi41PrincipalCode modulus positive := by
  let powerCodes := phi41PowerCodes modulus
  let expandedPowerCodes := phi41ExpandedPowerCodes modulus
  let rowShiftCodes := phi41RowShiftCodes modulus
  let principalShiftCodes := phi41PrincipalShiftCodes modulus
  let arrayStep := fun (total : List Nat) (yDegree : Nat) ↦
    digitAdd total (digitShift (1722 - 41 * yDegree)
      (digitMul (phi41RowDigits positive yDegree)
        (digitExpand 41 (powerDigitsAt yDegree))))
  let codeStep := fun (total : Nat) (yDegree : Nat) ↦
    (total + mulMod modulus
      (mulMod modulus principalShiftCodes[yDegree]!
        (phi41RowCodeFrom modulus powerCodes rowShiftCodes positive yDegree))
      expandedPowerCodes[yDegree]!) % modulus
  have h := fold_range_relation 43 arrayStep codeStep
    (fun digits code ↦
      Nat.ofDigits phi41CertificateBase digits % modulus = code)
    [] 0 (by simp) (by
      intro i hi digits code htotal
      rw [ofDigits_digitAdd, ofDigits_digitShift, ofDigits_digitMul]
      change
        (Nat.ofDigits phi41CertificateBase digits +
            phi41CertificateBase ^ (1722 - 41 * i) *
              (Nat.ofDigits phi41CertificateBase
                  (phi41RowDigits positive i) *
                Nat.ofDigits phi41CertificateBase
                  (digitExpand 41 (powerDigitsAt i)))) % modulus =
          (code + mulMod modulus
            (mulMod modulus principalShiftCodes[i]!
              (phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i))
            expandedPowerCodes[i]!) % modulus
      have htotal' :
          Nat.ofDigits phi41CertificateBase digits ≡ code [MOD modulus] := by
        change Nat.ofDigits phi41CertificateBase digits % modulus =
          code % modulus
        rw [htotal, ← htotal, Nat.mod_mod]
      have hshift :
          phi41CertificateBase ^ (1722 - 41 * i) ≡
            principalShiftCodes[i]! [MOD modulus] := by
        change phi41CertificateBase ^ (1722 - 41 * i) % modulus =
          principalShiftCodes[i]! % modulus
        rw [phi41PrincipalShiftCodes_get modulus i hi, Nat.mod_mod]
      have hrow :
          Nat.ofDigits phi41CertificateBase
              (phi41RowDigits positive i) ≡
            phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i
              [MOD modulus] := by
        have hrowSpec := phi41RowCode_spec modulus positive i hdiv
        change Nat.ofDigits phi41CertificateBase
            (phi41RowDigits positive i) % modulus =
          (phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i) %
            modulus
        rw [show
          phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i =
            phi41RowCode modulus positive i by rfl]
        rw [← hrowSpec, Nat.mod_mod]
      have hexpanded :
          Nat.ofDigits phi41CertificateBase
              (digitExpand 41 (powerDigitsAt i)) ≡
            expandedPowerCodes[i]! [MOD modulus] := by
        change Nat.ofDigits phi41CertificateBase
            (digitExpand 41 (powerDigitsAt i)) % modulus =
          expandedPowerCodes[i]! % modulus
        rw [phi41ExpandedPowerCodes_get modulus i hi hdiv, Nat.mod_mod]
      change
        Nat.ofDigits phi41CertificateBase digits +
            phi41CertificateBase ^ (1722 - 41 * i) *
              (Nat.ofDigits phi41CertificateBase
                  (phi41RowDigits positive i) *
                Nat.ofDigits phi41CertificateBase
                  (digitExpand 41 (powerDigitsAt i))) ≡
          code + mulMod modulus
            (mulMod modulus principalShiftCodes[i]!
              (phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i))
            expandedPowerCodes[i]! [MOD modulus]
      have hraw :
          phi41CertificateBase ^ (1722 - 41 * i) *
                (Nat.ofDigits phi41CertificateBase
                    (phi41RowDigits positive i) *
                  Nat.ofDigits phi41CertificateBase
                    (digitExpand 41 (powerDigitsAt i))) ≡
            principalShiftCodes[i]! *
                phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i *
                  expandedPowerCodes[i]! [MOD modulus] := by
        simpa only [mul_assoc] using ((hshift.mul hrow).mul hexpanded)
      have hreduced :
          mulMod modulus
                (mulMod modulus principalShiftCodes[i]!
                  (phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i))
                expandedPowerCodes[i]! ≡
            principalShiftCodes[i]! *
                phi41RowCodeFrom modulus powerCodes rowShiftCodes positive i *
                  expandedPowerCodes[i]! [MOD modulus] := by
        exact (Nat.mod_modEq _ _).trans
          ((Nat.mod_modEq _ _).mul (Nat.ModEq.refl _))
      exact htotal'.add (hraw.trans hreduced.symm))
  rw [show phi41PrincipalCode modulus positive =
      phi41PrincipalCodeFrom modulus powerCodes expandedPowerCodes
        rowShiftCodes principalShiftCodes positive by rfl]
  change Nat.ofDigits phi41CertificateBase
      ((Array.range 43).foldl arrayStep []) % modulus =
    (Array.range 43).foldl codeStep 0
  exact h

end Submission.Helpers
