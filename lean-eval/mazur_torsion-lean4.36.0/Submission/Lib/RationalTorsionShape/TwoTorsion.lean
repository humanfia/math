import Mathlib
namespace Submission.Lib.RationalTorsionShape
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {E : WeierstrassCurve ℚ}
/-- Rational two-torsion injects into the roots of the two-torsion cubic
together with the point at infinity. -/
theorem card_two_torsion_le_four (E : WeierstrassCurve ℚ) :
    Nat.card {P : E.toAffine.Point // 2 • P = 0} ≤ 4 := by
  classical
  let f := E.twoTorsionPolynomial.toPoly
  have hdeg : f.natDegree = 3 := Cubic.natDegree_of_a_ne_zero (by norm_num [twoTorsionPolynomial])
  have hf : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  let xs := f.roots.toFinset
  let coord : {P : E.toAffine.Point // 2 • P = 0} → Option xs :=
    fun ⟨P, hP⟩ => match P with
    | .zero => none
    | .some _ _ h => Option.some ⟨_, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr
        (isRoot_twoTorsionPolynomial_of_add_self h (by simpa [two_nsmul] using hP)))⟩
  have hcoord : Function.Injective coord := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ heq
    apply Subtype.ext
    cases P <;> cases Q
    · rfl
    · cases heq
    · cases heq
    · rename_i x y h u v h'
      have heq' : x = u := congrArg Subtype.val (Option.some.inj heq)
      rcases (X_eq_iff (h₁ := h) (h₂ := h')).mp heq' with eq | eq
      · exact eq
      · exact eq.trans (neg_eq_of_add_eq_zero_right (by simpa [two_nsmul] using hQ))
  have hcard := Nat.card_le_card_of_injective coord hcoord
  rw [Nat.card_eq_fintype_card (α := Option xs), Fintype.card_option, Fintype.card_coe] at hcard
  have hxs : xs.card ≤ f.natDegree := Polynomial.card_le_degree_of_subset_roots
    (by intro z hz; exact Multiset.mem_toFinset.mp hz)
  omega
end Submission.Lib.RationalTorsionShape
