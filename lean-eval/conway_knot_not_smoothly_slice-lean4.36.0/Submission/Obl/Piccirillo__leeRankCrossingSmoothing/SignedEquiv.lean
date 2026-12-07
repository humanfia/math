import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.RankMaps

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.LeeMovieRank
open scoped Classical

noncomputable section

def signedMatrix {I J : Type} (e : I ≃ J) (sign : I → ℚ) : Matrix J I ℚ :=
  fun z a => if z = e a then sign a else 0

theorem mul_signedMatrix {I J K : Type} [Fintype J] (M : Matrix K J ℚ) (e : I ≃ J)
    (sign : I → ℚ) (z : K) (a : I) :
    (M * signedMatrix e sign) z a = M z (e a) * sign a := by
  simp [Matrix.mul_apply, signedMatrix, mul_ite]

theorem signedMatrix_mul {I J K : Type} [Fintype I] (M : Matrix I K ℚ) (e : I ≃ J)
    (sign : I → ℚ) (z : J) (a : K) :
    (signedMatrix e sign * M) z a = sign (e.symm z) * M (e.symm z) a := by
  have he (i : I) : z = e i ↔ i = e.symm z := by rw [eq_comm, ← e.eq_symm_apply]
  simp [Matrix.mul_apply, signedMatrix, he, ite_mul]

private theorem swap_signs {s t x y : ℚ} (hs : s^2 = 1) (ht : t^2 = 1)
    (h : s*x = y*t) : s*y = x*t := calc
  s*y = s*(y*t)*t := by linear_combination -(s*y)*ht
  _ = x*t := by rw [← h]; linear_combination (x*t)*hs

/-- A basis equivalence compatible with the two gradings. The coefficients can
be conjugated by signs at the generators, including a common sign on each row. -/
structure SignedRankEquiv {I J : Type} (A : RankModel I) (B : RankModel J) where
  e : I ≃ J
  sign : I → ℚ
  sq : ∀ i, sign i ^ 2 = 1
  hom : ∀ i, B.hom (e i) = A.hom i
  quant : ∀ i, B.quant (e i) = A.quant i
  coeff : ∀ z a, sign z * A.D z a = B.D (e z) (e a) * sign a
  rowSign : Bool → ℚ
  rowSq : ∀ o, rowSign o ^ 2 = 1
  rows : ∀ o a, B.rows o (e a) * sign a = rowSign o * A.rows o a

def SignedRankEquiv.symm {I J : Type} {A : RankModel I} {B : RankModel J}
    (E : SignedRankEquiv A B) : SignedRankEquiv B A where
  e := E.e.symm
  sign i := E.sign (E.e.symm i)
  sq _ := E.sq _
  hom j := (E.hom _).symm.trans (congrArg B.hom (E.e.apply_symm_apply j))
  quant j := (E.quant _).symm.trans (congrArg B.quant (E.e.apply_symm_apply j))
  coeff z a := by
    obtain ⟨z, rfl⟩ := E.e.surjective z
    obtain ⟨a, rfl⟩ := E.e.surjective a
    simpa only [E.e.symm_apply_apply] using swap_signs (E.sq z) (E.sq a) (E.coeff z a)
  rowSign := E.rowSign
  rowSq := E.rowSq
  rows o j := by
    obtain ⟨a,rfl⟩ := E.e.surjective j
    simp only [E.e.symm_apply_apply]
    have hh : E.sign a * B.rows o (E.e a) = A.rows o a * E.rowSign o := by
      simpa only [mul_comm] using E.rows o a
    simpa only [mul_comm] using swap_signs (E.sq a) (E.rowSq o) hh

def SignedRankEquiv.toRankMap {I J : Type} [Fintype I] [Fintype J] {A : RankModel I} {B : RankModel J}
    (E : SignedRankEquiv A B) (dual : Bool) : RankMap A B dual 0 where
  T := signedMatrix E.e E.sign
  commutes := by
    ext j a
    obtain ⟨z,rfl⟩ := E.e.surjective j
    rw [mul_signedMatrix, signedMatrix_mul, E.e.symm_apply_apply]
    cases dual with
    | false => exact (E.coeff z a).symm
    | true =>
      change B.D (E.e a) (E.e z) * E.sign a = E.sign z * A.D a z
      simpa only [mul_comm] using swap_signs (E.sq a) (E.sq z) (E.coeff a z)
  graded j i h := by
    by_cases he : j = E.e i
    · exact he ▸ E.hom i
    · exact (h (by simp [signedMatrix, he])).elim
  filtered j i h := by
    by_cases he : j = E.e i
    · simp only [he, E.quant, add_zero, le_refl]
    · exact (h (by simp [signedMatrix, he])).elim
  scale := E.rowSign
  scale_ne o h := by simpa [h] using E.rowSq o
  onRows := by
    ext o a
    rw [mul_signedMatrix, Matrix.diagonal_mul, E.rows]

theorem SignedRankEquiv.rank_eq {I J : Type} [Fintype I] [Fintype J] {A : RankModel I} {B : RankModel J}
    (E : SignedRankEquiv A B) (dual : Bool) (k : ℤ) : A.rank dual k = B.rank dual k :=
  le_antisymm (by simpa only [add_zero] using (E.toRankMap dual).rank_le k)
    (by simpa only [add_zero] using (E.symm.toRankMap dual).rank_le k)

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
