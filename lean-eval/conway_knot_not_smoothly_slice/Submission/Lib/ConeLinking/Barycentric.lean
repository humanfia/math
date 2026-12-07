-- Adapted from: here:o104
import Submission.Lib.KirbyMovieChecks.Cells

/-! Three barycentric coefficients for a closed rational triangle. -/

namespace Submission.Lib.ConeLinking

open Set KirbyBands

def disk (a b c : Point) := convexHull ℚ ({a,b,c} : Set Point)

def bary (a b c : Point) (u v w : ℚ) := u • a + v • b + w • c

theorem disk_weights {x a b c : Point} :
    x ∈ disk a b c ↔ ∃ u v w : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ x=bary a b c u v w := by
  have pts : range ![a,b,c] = {a,b,c} := by ext; simp [or_comm,or_left_comm]
  rw [disk,← pts,KirbyMovieChecks.Cell.hull_weights]
  constructor
  · rintro ⟨v,hv,hs,hx⟩
    exact ⟨v 0,v 1,v 2,hv _,hv _,hv _,by simpa [Fin.sum_univ_three] using hs,
      by simpa [Fin.sum_univ_three,bary] using hx.symm⟩
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx⟩
    refine ⟨![u,v,w],?_,?_,?_⟩
    · intro i; fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three] using hs
    · simpa [Fin.sum_univ_three,bary] using hx.symm

end Submission.Lib.ConeLinking
