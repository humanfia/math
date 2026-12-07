import Mathlib
namespace Submission.Lib.RationalTorsionShape
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {E : WeierstrassCurve ℚ}
private theorem xRep_one_of_ne_zero {P : E.toAffine.Point} (h : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact (h rfl).elim
  | some => rfl
private theorem eq_or_neg_of_x_eq {P Q : E.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  apply eq_or_eq_neg_of_xRep_eq_xRep
  ext i
  fin_cases i
  · exact hx
  · exact (xRep_one_of_ne_zero hP).trans (xRep_one_of_ne_zero hQ).symm
/-- If both neighbors of an affine point in the progression of step A have
smaller or equal x-coordinate, then x(A) ≤ x(2P). -/
theorem x_step_le_double_of_max {P A : E.toAffine.Point}
    (hP : P ≠ 0) (hA : A ≠ 0) (h₁ : P ≠ A) (h₂ : P ≠ -A) (hdbl : P + P ≠ 0)
    (hp : (P + A).xRep 0 ≤ P.xRep 0) (hm : (P - A).xRep 0 ≤ P.xRep 0) :
    A.xRep 0 ≤ (P + P).xRep 0 := by
  have hn₁ : P + A ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h₂
  have hn₂ : P - A ≠ 0 := sub_ne_zero.mpr h₁
  obtain ⟨t, -, ht⟩ := sym2x_add_sub_eq_addSubMap_sym2x P A
  rcases P with _ | ⟨x, y, h⟩
  · exact (hP rfl).elim
  rcases A with _ | ⟨a, b, h'⟩
  · exact (hA rfl).elim
  rw [addSubMap_sym2x_some_some] at ht
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  have h2 := congrFun ht 2
  simp only [Pi.smul_apply, smul_eq_mul, sym2x_eq, xRep_one_of_ne_zero hn₁,
    xRep_one_of_ne_zero hn₂, mul_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have hne : y ≠ E.toAffine.negY x y := fun heq => hdbl (add_self_of_Y_eq heq)
  have hden := den_duplication_eq h.1
  have hpos : 0 < 4*x^3 + E.b₂*x^2 + 2*E.b₄*x + E.b₆ := by
    have hn := (den_duplication_eq_zero_iff h.1).not.mpr hne
    rw [hden] at hn ⊢
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
  have hdup := congrFun (xRep_add_self_of_Y_ne h hne) 0
  rw [hdup]
  change a ≤ _ / _
  apply (le_div_iff₀ hpos).mpr
  set u := (some x y h + some a b h').xRep 0
  set v := (some x y h - some a b h').xRep 0
  change u ≤ x at hp
  change v ≤ x at hm
  have htpos : 0 ≤ t := h2 ▸ sq_nonneg _
  have hprod := mul_nonneg htpos (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm))
  linear_combination (norm := (ring_nf; norm_num)) hprod + h0 - x * h1 + x ^ 2 * h2
/-- In a finite subgroup, all doubles lie in one cyclic subgroup. Choose a
nonzero point A of largest x-coordinate. If some 2P lies outside ⟨A⟩, maximize
x(P) among such points. Both neighbors P ± A remain in this set, so the
addition law gives x(A) ≤ x(2P). Equality forces 2P = ±A. -/
theorem exists_zmultiples_contains_doubles (G : AddSubgroup E.toAffine.Point) [Finite G] :
    ∃ A : G, ∀ P : G, 2 • P ∈ AddSubgroup.zmultiples A := by
  classical
  let x (P : G) := P.val.xRep 0
  by_cases ht : ∃ P : G, P ≠ 0
  swap
  · refine ⟨0, fun P => ?_⟩
    have hP : P = 0 := by by_contra h; exact ht ⟨P, h⟩
    simp [hP]
  obtain ⟨A, hA, hmax⟩ := Set.exists_max_image {P : G | P ≠ 0} x (Set.toFinite _) ht
  refine ⟨A, fun Q => ?_⟩
  by_contra hQ
  let H := AddSubgroup.zmultiples A
  let s := {P : G | 2 • P ∉ H}
  obtain ⟨P, hP, hpeak⟩ := Set.exists_max_image s x (Set.toFinite _) ⟨Q, hQ⟩
  have hnot : 2 • P ∉ H := hP
  have h2A : 2 • A ∈ H := H.nsmul_mem (AddSubgroup.mem_zmultiples A) 2
  have h0 : 2 • P ≠ 0 := fun h => hnot (h ▸ H.zero_mem)
  have hPH : P ∉ H := fun h => hnot (H.nsmul_mem h 2)
  have hn : P ≠ 0 := fun h => hPH (h ▸ H.zero_mem)
  have hne : P ≠ A := fun h => hPH (h ▸ AddSubgroup.mem_zmultiples A)
  have hne' : P ≠ -A := fun h => hPH (h ▸ H.neg_mem (AddSubgroup.mem_zmultiples A))
  have hplus : P + A ∈ s := by
    change 2 • (P + A) ∉ H
    simpa only [nsmul_add, AddSubgroup.add_mem_cancel_right _ h2A] using hnot
  have hminus : P - A ∈ s := by
    change 2 • (P - A) ∉ H
    rw [nsmul_sub, sub_eq_add_neg, H.add_mem_cancel_right (H.neg_mem h2A)]
    exact hnot
  have hle : x A ≤ x (2 • P) := by
    rw [two_nsmul]
    exact x_step_le_double_of_max (P := P.val) (A := A.val)
      (fun hh => hn (Subtype.ext hh)) (fun hh => hA (Subtype.ext hh))
      (fun hh => hne (Subtype.ext hh)) (fun hh => hne' (Subtype.ext hh))
      (fun hh => h0 (Subtype.ext (by simpa only [two_nsmul, AddSubgroup.coe_add,
        AddSubgroup.coe_zero] using hh)))
      (hpeak _ hplus) (hpeak _ hminus)
  have heq := hle.antisymm (hmax _ h0)
  rcases eq_or_neg_of_x_eq (P := A.val) (Q := (2 • P : G).val) (fun hh => hA (Subtype.ext hh)) (fun hh => h0 (Subtype.ext hh)) heq with he | he
  · have hh : A = 2 • P := Subtype.ext he
    exact hnot (hh ▸ AddSubgroup.mem_zmultiples A)
  · have hh : A = -(2 • P) := Subtype.ext he
    exact hnot (H.neg_mem_iff.mp (hh ▸ AddSubgroup.mem_zmultiples A))
end Submission.Lib.RationalTorsionShape
