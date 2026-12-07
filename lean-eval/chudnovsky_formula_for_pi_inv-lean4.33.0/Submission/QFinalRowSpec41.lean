import Submission.QFinalFoldRelation41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma phi41RowCode_spec (modulus : Nat) (positive : Bool)
    (yDegree : Nat) (hdiv : modulus ∣ phi41CertificateBase ^ 1765) :
    Nat.ofDigits phi41CertificateBase
        (phi41RowDigits positive yDegree) % modulus =
      phi41RowCode modulus positive yDegree := by
  let powerCodes := phi41PowerCodes modulus
  let rowShiftCodes := phi41RowShiftCodes modulus
  let arrayStep := fun (row : List Nat) (xDegree : Nat) ↦
    digitAdd row (digitShift (42 - xDegree)
      (digitScale (phi41CoeffPart positive xDegree yDegree)
        (powerDigitsAt xDegree)))
  let codeStep := fun (row : Nat) (xDegree : Nat) ↦
    (row + mulMod modulus
      (mulMod modulus rowShiftCodes[xDegree]!
        (phi41CoeffPart positive xDegree yDegree))
      powerCodes[xDegree]!) % modulus
  have h := fold_range_relation 43 arrayStep codeStep
    (fun row code ↦
      Nat.ofDigits phi41CertificateBase row % modulus = code)
    [] 0 (by simp) (by
      intro i hi row code hrow
      rw [ofDigits_digitAdd, ofDigits_digitShift, ofDigits_digitScale]
      change
        (Nat.ofDigits phi41CertificateBase row +
            phi41CertificateBase ^ (42 - i) *
              (phi41CoeffPart positive i yDegree *
                Nat.ofDigits phi41CertificateBase
                  (powerDigitsAt i))) % modulus =
          (code + mulMod modulus
            (mulMod modulus rowShiftCodes[i]!
              (phi41CoeffPart positive i yDegree))
            powerCodes[i]!) % modulus
      have hrow' :
          Nat.ofDigits phi41CertificateBase row ≡ code [MOD modulus] := by
        change Nat.ofDigits phi41CertificateBase row % modulus =
          code % modulus
        rw [hrow, ← hrow, Nat.mod_mod]
      have hshift :
          phi41CertificateBase ^ (42 - i) ≡
            rowShiftCodes[i]! [MOD modulus] := by
        change phi41CertificateBase ^ (42 - i) % modulus =
          rowShiftCodes[i]! % modulus
        rw [phi41RowShiftCodes_get modulus i hi, Nat.mod_mod]
      have hpower :
          Nat.ofDigits phi41CertificateBase (powerDigitsAt i) ≡
            powerCodes[i]! [MOD modulus] := by
        change Nat.ofDigits phi41CertificateBase (powerDigitsAt i) % modulus =
          powerCodes[i]! % modulus
        rw [phi41PowerCodes_get modulus i hi hdiv, Nat.mod_mod]
      change
        Nat.ofDigits phi41CertificateBase row +
            phi41CertificateBase ^ (42 - i) *
              (phi41CoeffPart positive i yDegree *
                Nat.ofDigits phi41CertificateBase (powerDigitsAt i)) ≡
          code + mulMod modulus
            (mulMod modulus rowShiftCodes[i]!
              (phi41CoeffPart positive i yDegree))
            powerCodes[i]! [MOD modulus]
      have hraw :
          phi41CertificateBase ^ (42 - i) *
                (phi41CoeffPart positive i yDegree *
                  Nat.ofDigits phi41CertificateBase (powerDigitsAt i)) ≡
            rowShiftCodes[i]! *
                phi41CoeffPart positive i yDegree *
                  powerCodes[i]! [MOD modulus] := by
        simpa only [mul_assoc] using
          ((hshift.mul (Nat.ModEq.refl
            (phi41CoeffPart positive i yDegree))).mul hpower)
      have hreduced :
          mulMod modulus
                (mulMod modulus rowShiftCodes[i]!
                  (phi41CoeffPart positive i yDegree))
                powerCodes[i]! ≡
            rowShiftCodes[i]! *
                phi41CoeffPart positive i yDegree *
                  powerCodes[i]! [MOD modulus] := by
        exact (Nat.mod_modEq _ _).trans
          ((Nat.mod_modEq _ _).mul (Nat.ModEq.refl _))
      exact hrow'.add (hraw.trans hreduced.symm))
  change Nat.ofDigits phi41CertificateBase
      ((Array.range 43).foldl arrayStep []) % modulus =
    (Array.range 43).foldl codeStep 0
  exact h

end Submission.Helpers
