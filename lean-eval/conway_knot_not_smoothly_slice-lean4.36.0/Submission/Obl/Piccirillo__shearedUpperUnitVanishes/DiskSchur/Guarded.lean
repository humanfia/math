-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Guarded.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Sites
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Incidence

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Guarded.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

theorem Stage.sign_ne_zero (S : Stage) {F : Type*} [Field F] (j : ℕ) : ((S.pivot j).sign : F) ≠ 0 := by
  intro h
  have u : ((S.pivot j).sign : F) * ((S.pivot j).sign : F) = 1 := S.pivot_unit j
  simp [h] at u

theorem Stage.sign_inv (S : Stage) {F : Type*} [Field F] (j : ℕ) :
    ((S.pivot j).sign : F)⁻¹ = ((S.pivot j).sign : F) := by
  apply inv_eq_of_mul_eq_one_right
  exact S.pivot_unit j

theorem Stage.zero_column {F : Type*} [CommRing F] (S : Stage) (D : ℕ → ℕ → F)
    (i : ℕ) (hi : ∀ z, D z i = 0) (j z : ℕ) : S.eliminate D j z i = 0 := by
  induction j generalizing z with
  | zero => exact hi z
  | succ j ih => simp [eliminate,ih]

theorem evalDots_zero {F : Type*} [CommRing F] (φ : ℕ → F) (h : ∀ k, φ k = 0)
    (xs : List (ℕ × ℤ)) : evalDots φ xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [evalDots,h,ih]

theorem Stage.rowEntry_zero_col {T : ProductTable} {F : Type*} [CommRing F]
    (S : Stage) (A : Interpretation T F) (inc : ℕ → Row) (i : ℕ)
    (missing : ∀ z d, A.value (S.matching i) (S.matching z) d = 0) (z : ℕ) :
    S.rowEntry A inc z i = 0 := evalDots_zero _ (missing z) _

/-- In an absent color fiber the entire original lower column vanishes and
stays zero. In a present fiber the scalar is exactly the inverse pivot. -/
theorem Stage.eliminate_guarded {F : Type*} [Field F] (S : Stage) (D : ℕ → ℕ → F)
    (j z i : ℕ) (valid : Prop) [Decidable valid]
    (missing : ¬valid → ∀ t, D t (S.pivot j).lower = 0) :
    S.eliminate D (j+1) z i = S.eliminate D j z i -
      (if valid then S.eliminate D j z (S.pivot j).lower * ((S.pivot j).sign : F)⁻¹ *
        S.eliminate D j (S.pivot j).upper i else 0) := by
  by_cases h : valid
  · simp [eliminate,h,S.sign_inv]
  · simp [eliminate,h,S.zero_column D _ (missing h)]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
