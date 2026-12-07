import Submission.QFinalCertificate41

namespace Submission.Helpers

lemma tsOfNatDigits_eq_of_padDigits_eq (n : Nat) {xs ys : List Nat}
    (h : padDigits n xs = padDigits n ys) :
    tsOfNatDigits n xs = tsOfNatDigits n ys := by
  apply Array.ext
  · simp [tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by
      simpa [tsOfNatDigits] using hi₁
    have hdigits := congrArg (fun ds : List Nat ↦ ds.getD i 0) h
    rw [getD_padDigits _ hi, getD_padDigits _ hi] at hdigits
    have hget :
        tsGet (tsOfNatDigits n xs) i =
          tsGet (tsOfNatDigits n ys) i := by
      rw [tsGet_tsOfNatDigits _ hi,
        tsGet_tsOfNatDigits _ hi]
      exact congrArg Int.ofNat hdigits
    simpa [tsGet, hi₁, hi₂] using hget

lemma tsAdd_neg_eq_zero (n : Nat) (a : TruncatedSeries) :
    tsAdd n a (tsScale n (-1) a) = tsZero n := by
  apply Array.ext
  · simp [tsAdd, tsScale, tsZero]
  · intro i hi₁ hi₂
    have hi : i < n := by
      simpa [tsAdd] using hi₁
    have hget :
        tsGet (tsAdd n a (tsScale n (-1) a)) i =
          tsGet (tsZero n) i := by
      rw [tsGet_add _ _ hi, tsGet_scale _ _ hi,
        tsGet_zero hi]
      ring
    simpa [tsGet, hi₁, hi₂] using hget

theorem phi41PrincipalSeries_zero :
    phi41PrincipalSeries 1765 = tsZero 1765 := by
  have hseries :
      tsOfNatDigits 1765 (phi41PrincipalDigits true) =
        tsOfNatDigits 1765 (phi41PrincipalDigits false) :=
    tsOfNatDigits_eq_of_padDigits_eq 1765
      phi41PrincipalDigits_pad_eq
  change
    tsAdd 1765
        (tsOfNatDigits 1765 (phi41PrincipalDigits true))
        (tsScale 1765 (-1)
          (tsOfNatDigits 1765 (phi41PrincipalDigits false))) =
      tsZero 1765
  exact
    (congrArg
      (fun series =>
        tsAdd 1765 series
          (tsScale 1765 (-1)
            (tsOfNatDigits 1765 (phi41PrincipalDigits false))))
      hseries).trans
        (tsAdd_neg_eq_zero 1765
          (tsOfNatDigits 1765 (phi41PrincipalDigits false)))

end Submission.Helpers
